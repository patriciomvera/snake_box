import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s29479 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 9371765730346996776988) (lf 1171593) (lf 1171593)) (node (lf 846773498580074636) (lf 882794047717539862) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 43435743043599) (lf 9002893891570336563214) (lf 43435743043599) (lf 43435743043599)) (node (lf 8054022228) (lf 909834884116725828) (lf 8054022228) (lf 8054022228))) (node (node (lf 82209907429036952849072136) (lf 8043618180232095678508) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772796951) (lf 945849391041364010) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771141) (lf 9002812831175090257942) (lf 134704738771141) (lf 134704738771141)) (lf 68727329235005)) (node (node (lf 49480036745243) (lf 9298239987019668127816) (lf 49480036745243) (lf 49480036745243)) (node (lf 102816351084699) (lf 17249026170) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003676356819) (lf 97867541135396) (lf 138003676356819) (lf 138003676356819)) (lf 3473729)) (node (node (lf 327717) (lf 765700456734605324) (lf 327717) (lf 327717)) (node (lf 1613893) (lf 9224011624975863758860) (lf 1613893) (lf 1613893)) (node (lf 1826977) (lf 9002893906963499352106) (lf 1826977) (lf 1826977)) (lf 6420241635954756255760))) (node (node (node (lf 13490135177) (lf 9298140883638609985564) (lf 13490135177) (lf 13490135177)) (node (lf 3288702993) (lf 1157522971104264218) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 137448483930126) (lf 5436448785) (lf 5436448785)) (node (lf 8523800631) (lf 14093533254) (lf 8523800631) (lf 8523800631))) (node (node (lf 46181367611413) (lf 9372026947921477763116) (lf 46181367611413) (lf 46181367611413)) (node (lf 135801968418967) (lf 17248436274) (lf 135801968418967) (lf 135801968418967)) (node (lf 47834326425623) (lf 135249997512726) (lf 47834326425623) (lf 47834326425623)) (lf 2105473)) (node (node (lf 51129237069837) (lf 9372081009808703979598) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548475) (lf 81372987424776) (lf 1548475) (lf 1548475)) (node (lf 6241869901) (lf 7231889380094826070054) (lf 6241869901) (lf 6241869901)) (lf 3440993)) (node (node (lf 26940786647049) (lf 1157506477624295438) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453701) (lf 801717706734059532) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876165) (lf 945849387484594218) (lf 1876165) (lf 1876165)) (lf 7896134284241535614992))) (node (node (node (lf 112710479126669) (lf 7822257243650597011486) (lf 112710479126669) (lf 112710479126669)) (node (lf 3892756531) (lf 747687708901818404) (lf 3892756531) (lf 3892756531)) (node (lf 49483795300435) (lf 9932685332) (lf 49483795300435) (lf 49483795300435)) (node (lf 2039929) (lf 13556875338) (lf 2039929) (lf 2039929))) (node (node (lf 47282624118807) (lf 9371846809433940754486) (lf 47282624118807) (lf 47282624118807)) (node (lf 12416639129) (lf 1318982) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 801725400765317146) (lf 5973401625) (lf 5973401625)) (lf 3440913)) (node (node (lf 34636696870935) (lf 725157614459142152) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228243487) (lf 93467615510536) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 11140644902) (lf 14832738461) (lf 14832738461)) (lf 3506553)) (node (node (lf 1400875) (lf 17248141326) (lf 1400875) (lf 1400875)) (node (lf 6040436811) (lf 135249326424076) (lf 6040436811) (lf 6040436811)) (node (lf 136354744303784) (lf 7748515314347014651954) (lf 136354744303784) (lf 136354744303784)) (lf 8043618169236979400728))) (node (node (node (lf 10671497359) (lf 8855419026968287068190) (lf 10671497359) (lf 10671497359)) (node (lf 16443138213) (lf 141298384814118) (lf 16443138213) (lf 16443138213)) (node (lf 64327135158293) (lf 747680008763654166) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204713140459) (lf 16778215532) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 84122774184073) (lf 8855355991966666555450) (lf 84122774184073) (lf 84122774184073)) (node (lf 67623924949019) (lf 115459526328402) (lf 67623924949019) (lf 67623924949019)) (node (lf 9150562459341049888920) (lf 115459056353306) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3424553)) (node (node (lf 122608365592719) (lf 1098953084527083528) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564861) (lf 9076707886164538376200) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 9076897053841562697766) (lf 17114587351) (lf 17114587351)) (lf 7600743184681767469072)) (node (node (lf 59926403964941) (lf 88520618721300) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 6567806580245934718990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577380161132188794928) (lf 945853785531105330) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 9150296715071022415900)))) (node (node (node (node (lf 1368207) (lf 7896044218846057807900) (lf 1368207) (lf 1368207)) (node (lf 11142112670088899674150) (lf 141297311383574) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 122609439694991) (lf 78072573902862) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980582645) (lf 13154222148) (lf 16980582645) (lf 16980582645))) (node (node (lf 114908697059469) (lf 9371783753541599313964) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633258023) (lf 11409825834) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 9002893895968383074326) (lf 121510330671253) (lf 121510330671253)) (lf 1153060609606975708)) (node (node (lf 120409073885339) (lf 9371909871923351961676) (lf 120409073885339) (lf 120409073885339)) (node (lf 7010609527555859234970) (lf 630578719320277000) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003676356763) (lf 90167201808420) (lf 138003676356763) (lf 138003676356763)) (lf 3424585)) (node (node (lf 15369347237) (lf 909815644810723340) (lf 15369347237) (lf 15369347237)) (node (lf 5637767237) (lf 738667309400621068) (lf 5637767237) (lf 5637767237)) (node (lf 1810593) (lf 945849385739665450) (lf 1810593) (lf 1810593)) (lf 7895981161854204739600))) (node (node (node (lf 110512261177481) (lf 8043537107742221467678) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703057) (lf 1157536165243994138) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 9076545763175022510100) (lf 14027448525) (lf 14027448525)) (node (lf 136905775538359) (lf 884806) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 117108525703317) (lf 9298077843139431333934) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968320663) (lf 1157562555134066738) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 9076536759274302636058) (lf 119311441748119) (lf 119311441748119)) (lf 1056881)) (node (node (lf 86322065875085) (lf 9372081014206750490710) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548461) (lf 9076473698983914684424) (lf 1548461) (lf 1548461)) (node (lf 6241820701) (lf 765703203366191142) (lf 6241820701) (lf 6241820701)) (lf 3539297)) (node (node (lf 101716168335525) (lf 747686058359308302) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399365) (lf 945832893065248780) (lf 14027399365) (lf 14027399365)) (node (lf 15369543845) (lf 9224317886243199926314) (lf 15369543845) (lf 15369543845)) (lf 9372080975723843518480))) (node (node (node (lf 112160656195725) (lf 9150422816960100646942) (lf 112160656195725) (lf 112160656195725)) (node (lf 12550856883) (lf 945846092506480676) (lf 12550856883) (lf 12550856883)) (node (lf 120410953392339) (lf 111060607123476) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130805) (lf 135253487173706) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429659287) (lf 9371873831031705026614) (lf 14429659287) (lf 14429659287)) (node (lf 2039993) (lf 137449758998598) (lf 2039993) (lf 2039993)) (node (lf 5973286937) (lf 9076599809669085937690) (lf 5973286937) (lf 5973286937)) (lf 3408153)) (node (node (lf 52231030431771) (lf 1157516372826439688) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325087) (lf 801715505160667144) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 9076707902657212792870) (lf 8523604059) (lf 8523604059)) (lf 3416479)) (node (node (lf 3892690987) (lf 1125988427059118094) (lf 3892690987) (lf 3892690987)) (node (lf 129207314800843) (lf 81373390077966) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 909824986230341682) (lf 16846250155) (lf 16846250155)) (lf 8043744270026546003992))) (node (node (node (lf 11745353871) (lf 9372026940224896368670) (lf 11745353871) (lf 11745353871)) (node (lf 16443187349) (lf 11141390374) (lf 16443187349) (lf 16443187349)) (node (lf 64327135043605) (lf 7231889371298733047830) (lf 64327135043605) (lf 64327135043605)) (node (lf 138005018534075) (lf 137455463252086) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 119307280490633) (lf 9298086856935755857978) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124558541550600218) (lf 1098993768604794962) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 50033349713947) (lf 137449289236506) (lf 50033349713947) (lf 50033349713947)) (lf 3375405)) (node (node (lf 8191210140627843072142) (lf 1125988426656464904) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105535) (lf 1125974681821478920) (lf 2105535) (lf 2105535)) (node (lf 17114587295) (lf 7453286339975785627690) (lf 17114587295) (lf 17114587295)) (lf 6862891436130552741904)) (node (node (lf 90673421238059478307602444) (lf 88520619032596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849541) (lf 765690009226657806) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443662547) (lf 11946262578) (lf 16443662547) (lf 16443662547)) (lf 8043537106642709839900)))) (node (node (node (node (lf 22541666230281) (lf 9297996768450533867548) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015105904783) (lf 1157559254720086038) (lf 105015105904783) (lf 105015105904783)) (node (lf 999913480378728590) (lf 1125977980356050958) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16980549845) (lf 135253084520516) (lf 16980549845) (lf 16980549845))) (node (node (lf 6493974569610265067656) (lf 9150503889449974857772) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 93696104730989123407757334) (lf 1107978977626996778) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 1098960780235685910) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 115457138711704186634616894)) (node (node (lf 981886983952629915) (lf 8043744299713359953998) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224218816401005428890) (lf 7231763262812585050120) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003407790235) (lf 115459727441956) (lf 138003407790235) (lf 138003407790235)) (lf 3490125)) (node (node (lf 3691372583) (lf 141296640294924) (lf 3691372583) (lf 3691372583)) (node (lf 125358017413317) (lf 747674511205515276) (lf 125358017413317) (lf 125358017413317)) (node (lf 2105553) (lf 1107978974740922410) (lf 2105553) (lf 2105553)) (lf 8043564121643404345360))) (node (node (node (lf 24740957921293) (lf 7895981169550786134046) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686383) (lf 141297579819034) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 765693307761541140) (lf 14027432137) (lf 14027432137)) (node (lf 140204310421719) (lf 16375513158) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237015) (lf 9298140893534214635566) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 13154656324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068439) (lf 7748380193164053757978) (lf 135804653068439) (lf 135804653068439)) (lf 2105585)) (node (node (lf 121506572230797) (lf 9372081028500401651824) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091053) (lf 9002749773083725561864) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 7231925408891845099558) (lf 14832853205) (lf 14832853205)) (lf 3457393)) (node (node (lf 12416524455) (lf 882794047180668942) (lf 12416524455) (lf 12416524455)) (node (lf 13490495625) (lf 1107962482066505740) (lf 13490495625) (lf 13490495625)) (node (lf 15369576617) (lf 1125993373519151146) (lf 15369576617) (lf 15369576617)) (lf 7526974227183351070744))) (node (node (node (lf 1171471) (lf 7600977379558972555294) (lf 1171471) (lf 1171471)) (node (lf 133053390700723) (lf 17248321572) (lf 133053390700723) (lf 133053390700723)) (node (lf 133055269994707) (lf 1098959680724369428) (lf 133055269994707) (lf 133055269994707)) (node (lf 16712114393) (lf 9224480033421971603530) (lf 16712114393) (lf 16712114393))) (node (node (lf 14429905047) (lf 9298122883533751631926) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 13556596769) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 909811792090808346) (lf 16711885015) (lf 16711885015)) (lf 3522841)) (node (node (lf 86441664234464075638292494) (lf 74775448305672) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 17114325175) (lf 909801896486158344) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 9076743931454231822374) (lf 6375989279) (lf 6375989279)) (lf 3539325)) (node (node (lf 102266259734699) (lf 1157509776561881108) (lf 102266259734699) (lf 102266259734699)) (node (lf 128657491853515) (lf 6567734522651896659982) (lf 128657491853515) (lf 128657491853515)) (node (lf 68727060930605) (lf 1098976173398474802) (lf 68727060930605) (lf 68727060930605)) (lf 6346391615862070296604))) (node (node (node (lf 927837191354318991) (lf 9371864816135868874792) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 846777896962130068) (lf 1125991177113255974) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 134704738771155) (lf 9002776802378071228438) (lf 134704738771155) (lf 134704738771155)) (lf 9372081034555501002938)) (node (node (lf 7969822190145161576584) (lf 9150566947541339553850) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001394393259) (lf 1319020) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357895706) (lf 7748380198661611896868) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3359023)) (node (node (lf 270361) (lf 725162012774154252) (lf 270361) (lf 270361)) (node (lf 2105533) (lf 9224479997138087886856) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 9002812842170206535722) (lf 778321) (lf 778321)) (lf 7895909104260166680592)) (node (node (lf 95119232770189) (lf 1157559254585868308) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 9224137726864941989902) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 137450899849266) (lf 16577880243) (lf 16577880243)) (lf 7822194192156302082076)))) (node (node (node (node (lf 10268844169) (lf 7600977378459460927516) (lf 10268844169) (lf 10268844169)) (node (lf 855780697969049742) (lf 747686059164614682) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965263) (lf 9530343438) (lf 7583965263) (lf 7583965263)) (node (lf 8523817079) (lf 13556596806) (lf 8523817079) (lf 8523817079))) (node (node (lf 7674638256168252833928) (lf 9298113870836938735660) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669479) (lf 97867339972658) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 115458787917846) (lf 48934106587207) (lf 48934106587207)) (lf 140204310257855)) (node (node (lf 15944730714125) (lf 9298140911126400680014) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107771) (lf 78074452492296) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029609626) (lf 135250937036836) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3539285)) (node (node (lf 12282355879) (lf 1107974028415385612) (lf 12282355879) (lf 12282355879)) (node (lf 5839069255) (lf 7748398199865981878284) (lf 5839069255) (lf 5839069255)) (node (lf 1990885) (lf 111062083518506) (lf 1990885) (lf 1990885)) (lf 7600977371862391160848))) (node (node (node (lf 41783321034765) (lf 9371765731446508404766) (lf 41783321034765) (lf 41783321034765)) (node (lf 11879653521) (lf 1157559254988521498) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 9076599806370551054356) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371822262) (lf 1126034055449444422) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 47832447049751) (lf 7896044233139708969014) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825541145) (lf 111061479538758) (lf 3825541145) (lf 3825541145)) (node (lf 1108004270019068054) (lf 765696603746287642) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3514795)) (node (node (lf 8117414157133615939724) (lf 10805583942) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341791) (lf 7231889363602151653384) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 882796793678037030) (lf 14832804045) (lf 14832804045)) (lf 3375481)) (node (node (lf 12416524453) (lf 945844441963970574) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 115458116829196) (lf 1663051) (lf 1663051)) (node (lf 16711753897) (lf 9224471008630530801706) (lf 16711753897) (lf 16711753897)) (lf 7895918115857467949080))) (node (node (node (lf 43433863667727) (lf 7896134291938117009438) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685041829) (lf 801732003941990438) (lf 12685041829) (lf 12685041829)) (node (lf 48933972369477) (lf 84672461881366) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827377979451) (lf 135254024044626) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 48929945346069) (lf 9298276005921082507318) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576115755) (lf 1098989370558283850) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 1098962979258941466) (lf 14564368537) (lf 14564368537)) (lf 3473693)) (node (node (lf 105014032031895) (lf 141296371859464) (lf 105014032031895) (lf 105014032031895)) (node (lf 516153) (lf 1107960283043250184) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 1107976775717978150) (lf 14967070927) (lf 14967070927)) (lf 3539327)) (node (node (lf 1417261) (lf 765700457271476244) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 6272631653468280750094) (lf 42336231399437) (lf 42336231399437)) (node (lf 61579966644268) (lf 111062620389426) (lf 61579966644268) (lf 61579966644268)) (lf 7822131141761518780444))) (node (node (node (lf 44531361898505) (lf 8855220876281263800364) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098981675118133396) (lf 93469293461546) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 121510330785941) (lf 801723201742061590) (lf 121510330785941) (lf 121510330785941)) (lf 2072701)) (node (node (lf 50029859676187) (lf 9298239979323086733370) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610995) (lf 137449758998636) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003542139083) (lf 765702101304426532) (lf 138003542139083) (lf 138003542139083)) (lf 3391803)) (node (node (lf 1319065) (lf 738678858970333196) (lf 1319065) (lf 1319065)) (node (lf 1450145) (lf 7231763265011608305676) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 7453367404769078444074) (lf 1827037) (lf 1827037)) (lf 7526983229984559317008)) (node (node (lf 846773498580123812) (lf 1157515274254319638) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769868) (lf 9076599803072016171022) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9224480056519836713138) (lf 107759387852868) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 7527055294175667142684))))) (node (node (node (node (node (lf 1237129) (lf 7379535384781250838556) (lf 1237129) (lf 1237129)) (node (lf 1433647) (lf 141297311072278) (lf 1433647) (lf 1433647)) (node (lf 12322848423588720623630) (lf 9076680867865308987406) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 8322457684) (lf 111063828348996) (lf 8322457684) (lf 8322457684))) (node (node (lf 82209907429036952849055752) (lf 8855274919476792344620) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 34638307680295) (lf 93469293772842) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307415701) (lf 9076599807470062682134) (lf 119311307415701) (lf 119311307415701)) (lf 114852675792889672658288700)) (node (node (lf 49481915793435) (lf 9372026963314640552008) (lf 49481915793435) (lf 49481915793435)) (node (lf 138001260109995) (lf 1126035157578367094) (lf 138001260109995) (lf 138001260109995)) (node (lf 122610245066907) (lf 882795691616272420) (lf 122610245066907) (lf 122610245066907)) (lf 3506497)) (node (node (lf 360485) (lf 801729253753634828) (lf 360485) (lf 360485)) (node (lf 46734412161093) (lf 81373255860236) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810649) (lf 9076680883258471776298) (lf 1810649) (lf 1810649)) (lf 6862963493724590800912))) (node (node (node (lf 13490266249) (lf 9371927859933582409756) (lf 13490266249) (lf 13490266249)) (node (lf 7583703085) (lf 882794047985975322) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 9224470993237368012814) (lf 7583965257) (lf 7583965257)) (node (lf 69826975031351) (lf 1098993765584617542) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5637341205) (lf 9372080991117006307372) (lf 5637341205) (lf 5637341205)) (node (lf 105015642742935) (lf 1107983375673507890) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003799) (lf 137449020801046) (lf 65426781003799) (lf 65426781003799)) (lf 1056895)) (node (node (lf 85837127663781805736280084) (lf 9372026969911710318676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107373) (lf 6272568599774962565128) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 765703200816054310) (lf 8389369947) (lf 8389369947)) (lf 3473761)) (node (node (lf 10920724719606218145800) (lf 1157507577135939598) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 48933166964805) (lf 97865930522636) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876133) (lf 115460130095146) (lf 1876133) (lf 1876133)) (lf 8043708236831480463376))) (node (node (node (lf 112711552868493) (lf 7896044219945569435678) (lf 112711552868493) (lf 112711552868493)) (node (lf 442419) (lf 765702107411333156) (lf 442419) (lf 442419)) (node (lf 5772050515) (lf 1107966880113016852) (lf 5772050515) (lf 5772050515)) (node (lf 113643749955258445950812216) (lf 1098989367538319434) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10671562903) (lf 9371864823832450269238) (lf 10671562903) (lf 10671562903)) (node (lf 16711622839) (lf 2105414) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 7748434236359582302234) (lf 8120901717) (lf 8120901717)) (lf 3457297)) (node (node (lf 52228882915351) (lf 725160912994074632) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341855) (lf 9002776794681489833992) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 1107976775717666854) (lf 16980353181) (lf 16980353181)) (lf 3539321)) (node (node (lf 32438747504683) (lf 1098966829294845966) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416455883) (lf 137448349712396) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549610152) (lf 107764085456946) (lf 136355549610152) (lf 136355549610152)) (lf 8043699234030272217112))) (node (node (node (lf 11745239183) (lf 9150566932148176764958) (lf 11745239183) (lf 11745239183)) (node (lf 16443138197) (lf 909818394999078950) (lf 16443138197) (lf 16443138197)) (node (lf 48933972254741) (lf 91269531746326) (lf 48933972254741) (lf 48933972254741)) (node (lf 139105067163867) (lf 1126035154961088620) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 101715094462613) (lf 9298077849736501100602) (lf 101715094462613) (lf 101715094462613)) (node (lf 67623924883483) (lf 141301337915474) (lf 67623924883483) (lf 67623924883483)) (node (lf 1794139) (lf 10335649818) (lf 1794139) (lf 1794139)) (lf 3457321)) (node (node (lf 7010483411371519295630) (lf 1157559253780561928) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564857) (lf 115457848393736) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 9224480013630762303526) (lf 14967038111) (lf 14967038111)) (lf 7895891089861657165840)) (node (node (lf 59926403915789) (lf 141297176854548) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 7231889366900686536718) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140753663295664) (lf 115460666966066) (lf 140753663295664) (lf 140753663295664)) (lf 9297870667660967264284)))) (node (node (node (node (lf 1368215) (lf 8043618171436002656284) (lf 1368215) (lf 1368215)) (node (lf 97318524510375) (lf 10805755926) (lf 97318524510375) (lf 97318524510375)) (node (lf 122059751022794) (lf 9530032142) (lf 122059751022794) (lf 122059751022794)) (node (lf 16712114389) (lf 1098986069003436100) (lf 16712114389) (lf 16712114389))) (node (node (lf 97316510998665) (lf 7527172396562072010796) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424633258007) (lf 11409563690) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206549) (lf 909809593067552790) (lf 134705007206549) (lf 134705007206549)) (lf 1153060609606975676)) (node (node (lf 120409073901723) (lf 9372026965513663807564) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150620029098) (lf 630578721870413832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407855819) (lf 11006427172) (lf 138003407855819) (lf 138003407855819)) (lf 3539273)) (node (node (lf 125355869667493) (lf 945844441829752844) (lf 125355869667493) (lf 125355869667493)) (node (lf 117111747322053) (lf 90169349013516) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777873) (lf 93465736691754) (lf 1777873) (lf 1777873)) (lf 8043555114444149587984))) (node (node (node (lf 110512261243017) (lf 6862963501421172195358) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702701) (lf 945844442769276954) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 6567806583544469602324) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672215) (lf 134148204101702) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14295441557) (lf 9371864819434403758126) (lf 14295441557) (lf 14295441557)) (node (lf 7010591510958326464662) (lf 107762944622660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068499) (lf 6272640667264605274138) (lf 135804653068499) (lf 135804653068499)) (lf 2105599)) (node (node (lf 103914386186389) (lf 9298239996915272777818) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548445) (lf 6567734519353361776648) (lf 1548445) (lf 1548445)) (node (lf 8389369933) (lf 93469628776486) (lf 8389369933) (lf 8389369933)) (lf 3375473)) (node (node (lf 92919941079177) (lf 765700456868823054) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 76973062275084) (lf 114912455598217) (lf 114912455598217)) (node (lf 974919) (lf 11409391658) (lf 974919) (lf 974919)) (lf 5829873772398985314328))) (node (node (node (lf 112161729937549) (lf 9297996769550045495326) (lf 112161729937549) (lf 112161729937549)) (node (lf 16308953267) (lf 90170758889508) (lf 16308953267) (lf 16308953267)) (node (lf 133605361361107) (lf 945837292856688660) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775554777) (lf 137452510462026) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12282224791) (lf 9371900852629469298742) (lf 12282224791) (lf 12282224791)) (node (lf 12416524441) (lf 945866983227408458) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 882790194058133530) (lf 8120901657) (lf 8120901657)) (lf 3424537)) (node (node (lf 34636696838159) (lf 765686712101060616) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325179) (lf 7748434226463977652232) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 9224281855247157641254) (lf 6376087583) (lf 6376087583)) (lf 3441021)) (node (node (lf 102816082665643) (lf 1157562552718147598) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053962173398221003) (lf 675618014128947214) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15772246187) (lf 945853783786176562) (lf 15772246187) (lf 15772246187)) (lf 9372026936926361485336))) (node (node (node (lf 13892837519) (lf 9372080983420424912926) (lf 13892837519) (lf 13892837519)) (node (lf 12684927125) (lf 17248337958) (lf 12684927125) (lf 12684927125)) (node (lf 102762974726248130400632852) (lf 765694404723032086) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 138004481663163) (lf 9224480056511715786868) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 119309428007061) (lf 9371873833230728282170) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916399648939) (lf 1157559258746617938) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626072694811) (lf 6272640672762163413028) (lf 67626072694811) (lf 67626072694811)) (lf 3391789)) (node (node (lf 1318945) (lf 725157614727577612) (lf 1318945) (lf 1318945)) (node (lf 1548473) (lf 135249057988616) (lf 1548473) (lf 1548473)) (node (lf 9371950412022486253726) (lf 7748434245155675324458) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 7379400270195359711248)) (node (node (lf 97318390292645) (lf 141297177165844) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 93468018163726) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662515) (lf 1125997771565662258) (lf 16443662515) (lf 16443662515)) (lf 7379472334386467536924)))) (node (node (node (node (lf 40133852274697) (lf 9371783744745506291740) (lf 40133852274697) (lf 40133852274697)) (node (lf 7010555477762724118670) (lf 1157560354231730198) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122059751022734) (lf 111060204470286) (lf 122059751022734) (lf 122059751022734)) (node (lf 16443547861) (lf 137452107808836) (lf 16443547861) (lf 16443547861))) (node (node (lf 7674566190327676371080) (lf 9298077842039919706156) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101717107957927) (lf 1125993376136511530) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 1107967979624644630) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14093889002893308837950)) (node (node (lf 119859250954395) (lf 9150548944137946316878) (lf 119859250954395) (lf 119859250954395)) (node (lf 9224227823600260169882) (lf 7453124191697502322696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 11006738468) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359055)) (node (node (lf 100617059377319) (lf 10805673996) (lf 100617059377319) (lf 100617059377319)) (node (lf 125358554284229) (lf 91268860657676) (lf 125358554284229) (lf 125358554284229)) (node (lf 1712289) (lf 1125993373518839850) (lf 1712289) (lf 1712289)) (lf 9371765723749927010320))) (node (node (node (lf 42333143965709) (lf 8043555122140730982430) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686313) (lf 10805788698) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 93468420816916) (lf 16174948557) (lf 16174948557)) (node (lf 135805995245751) (lf 16509747270) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30238650343447) (lf 9298239972726016966702) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655849) (lf 17248583748) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568621101266) (lf 91269800181786) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3416479)) (node (node (lf 121506572181645) (lf 9372081032898448162936) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091037) (lf 6272640657369000624136) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 801732000385220646) (lf 14832853197) (lf 14832853197)) (lf 3482023)) (node (node (lf 11342766217) (lf 88520216068110) (lf 11342766217) (lf 11342766217)) (node (lf 14027399305) (lf 1125976880844423180) (lf 14027399305) (lf 14027399305)) (node (lf 16712081609) (lf 134151828045866) (lf 16712081609) (lf 16712081609)) (lf 8043483061248158040088))) (node (node (node (lf 25840603766799) (lf 7896125284738862252062) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416606373) (lf 1125990077601628196) (lf 12416606373) (lf 12416606373)) (node (lf 133055538430163) (lf 134150351650836) (lf 133055538430163) (lf 133055538430163)) (node (lf 9445854497302812229816) (lf 14093746258) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963870386419859607) (lf 9371909859828724056118) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 33539064487963) (lf 13557309514) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384921) (lf 945840589646643226) (lf 14564384921) (lf 14564384921)) (lf 3375389)) (node (node (lf 86441664369572614550798350) (lf 141296371548168) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 74774039019528) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 9224317884044176670758) (lf 8523603999) (lf 8523603999)) (lf 3359103)) (node (node (lf 128654538801323) (lf 738678859507204116) (lf 128654538801323) (lf 128654538801323)) (node (lf 128657491869899) (lf 693632412638461966) (lf 128657491869899) (lf 128657491869899)) (node (lf 62129722466349) (lf 1107983372787433522) (lf 62129722466349) (lf 62129722466349)) (lf 6862900449926877265948))) (node (node (node (lf 1187857) (lf 9372026945722454507560) (lf 1187857) (lf 1187857)) (node (lf 1098981675520901284) (lf 801734202965245994) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 119311307530389) (lf 9076563778673043652630) (lf 119311307530389) (lf 119311307530389)) (lf 9372081034554964132026)) (node (node (lf 7969822190145161560200) (lf 9298140900131284402234) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001394393243) (lf 2105452) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439179) (lf 747687705345048612) (lf 121510733439179) (lf 121510733439179)) (lf 3359031)) (node (node (lf 270353) (lf 1157507577001721868) (lf 270353) (lf 270353)) (node (lf 1515697) (lf 5682236762817187397644) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 9076599818465178959914) (lf 761945) (lf 761945)) (lf 8043483056850111528976)) (node (node (lf 103915460059277) (lf 1107974028952256532) (lf 103915460059277) (lf 103915460059277)) (node (lf 990906280989769924) (lf 7231925395697705566222) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16846315731) (lf 9076897060438632464434) (lf 16846315731) (lf 16846315731)) (lf 8043555121041219354652)))) (node (node (node (node (lf 11342585993) (lf 9371864809538799108124) (lf 11342585993) (lf 11342585993)) (node (lf 3288719377) (lf 765700457674129434) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 1098956382189486094) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 1098989367538040902) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1220629) (lf 9298122878036193493036) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 909824992068845618) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106587159) (lf 10067214358) (lf 48934106587159) (lf 48934106587159)) (lf 9445881521099733975230)) (node (node (lf 33537051025429) (lf 9371927887421373104206) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094009373) (lf 9002650693891923230728) (lf 4094009373) (lf 4094009373)) (node (lf 9224362949183415074970) (lf 137449960325156) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359067)) (node (node (lf 100067236446375) (lf 1125988426924900364) (lf 100067236446375) (lf 100067236446375)) (node (lf 5839118407) (lf 93467883945996) (lf 5839118407) (lf 5839118407)) (node (lf 1990891) (lf 9002920928561263624234) (lf 1990891) (lf 1990891)) (lf 7896125277042280857616))) (node (node (node (lf 41784394776589) (lf 7379535385880762466334) (lf 41784394776589) (lf 41784394776589)) (node (lf 16174686377) (lf 1107974029354909722) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 882786898073387028) (lf 16174948497) (lf 16174948497)) (node (lf 1117028513516011702) (lf 1126035154961088582) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 29688827412503) (lf 8043618185729653817398) (lf 29688827412503) (lf 29688827412503)) (node (lf 8120639529) (lf 115459526115398) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568621101206) (lf 93468823470106) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3547567)) (node (node (lf 8117414157133615890572) (lf 17247862817) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8523341883) (lf 765686708141637640) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 107763280150566) (lf 16980353237) (lf 16980353237)) (lf 3408249)) (node (node (lf 11342749833) (lf 88520216379406) (lf 11342749833) (lf 11342749833)) (node (lf 50033081294923) (lf 9396125708) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549839560) (lf 9224480015829785559082) (lf 136355549839560) (lf 136355549839560)) (lf 8043492068447412797464))) (node (node (node (lf 25290780835855) (lf 8043708244528061857822) (lf 25290780835855) (lf 25290780835855)) (node (lf 12685041813) (lf 1157522971909570598) (lf 12685041813) (lf 12685041813)) (node (lf 51132995625029) (lf 90170020102166) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727731871803) (lf 137453047332946) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107210772) (lf 9372062982216054931510) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 34638576115739) (lf 1157559258209747018) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885001) (lf 1107970178647900186) (lf 16711885001) (lf 16711885001)) (lf 3490077)) (node (node (lf 122606218076311) (lf 10805641224) (lf 122606218076311) (lf 122606218076311)) (node (lf 516145) (lf 1125974681821167624) (lf 516145) (lf 516145)) (node (lf 17114587355) (lf 134151559610406) (lf 17114587355) (lf 17114587355)) (lf 5756068777307456864272)) (node (node (lf 59926672416811) (lf 1157518572655034388) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710733) (lf 738668411462385678) (lf 59928551710733) (lf 59928551710733)) (node (lf 68177036410924) (lf 9002920932959310135346) (lf 68177036410924) (lf 68177036410924)) (lf 7895918118056491204636))) (node (node (node (lf 44533509398537) (lf 9297942734051098345516) (lf 44533509398537) (lf 44533509398537)) (node (lf 1098981675520786580) (lf 909820588183601185) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 134704470319301) (lf 7453286328980669349910) (lf 134704470319301) (lf 134704470319301)) (lf 68727732084845)) (node (node (lf 50031738724379) (lf 9372026955618059157562) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 17248977012) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 7453250307880231714852) (lf 121510733373595) (lf 121510733373595)) (lf 3375425)) (node (node (lf 1319057) (lf 1157515273583230988) (lf 1319057) (lf 1319057)) (node (lf 2105521) (lf 639588117598289932) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 7748515309948968140842) (lf 1827033) (lf 1827033)) (lf 7600770206279531741200)) (node (node (lf 792728653582860428) (lf 1157516373765963798) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990904631520952460) (lf 882783596988366862) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007157) (lf 13153910852) (lf 2007157) (lf 2007157)) (lf 7600842270470639566876))))) (node (node (node (node (node (lf 1368201) (lf 7527109337371195686940) (lf 1368201) (lf 1368201)) (node (lf 25841409253391) (lf 1157536164975558678) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322848423588720590862) (lf 909805195021041678) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104664576213) (lf 945863681135755332) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 79724190736521) (lf 9150422824656682041388) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638307680279) (lf 141298653560874) (lf 34638307680279) (lf 34638307680279)) (node (lf 134704738771093) (lf 882787995034877974) (lf 134704738771093) (lf 134704738771093)) (lf 114852675792889672121417788)) (node (node (lf 49481915809819) (lf 9371873843126332932172) (lf 49481915809819) (lf 49481915809819)) (node (lf 138001260109979) (lf 6124949611188743929864) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003676356811) (lf 107763145932836) (lf 138003676356811) (lf 138003676356811)) (lf 3522881)) (node (node (lf 11611218085) (lf 882794047046451212) (lf 11611218085) (lf 11611218085)) (node (lf 5100863557) (lf 82472767504396) (lf 5100863557) (lf 5100863557)) (node (lf 1810641) (lf 9224254835848416624682) (lf 1810641) (lf 1810641)) (lf 7379472327789397770256))) (node (node (node (lf 92919001391241) (lf 9372026939125384740892) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288670225) (lf 88521021374490) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 9224480000436622770190) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672243) (lf 1108000964973576262) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5637373973) (lf 9371765740242601426990) (lf 5637373973) (lf 5637373973)) (node (lf 135802505322663) (lf 1157560356110778418) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 738675005982015514) (lf 65426780905495) (lf 65426780905495)) (lf 1056893)) (node (node (lf 85837127663781805736280076) (lf 9150666042126304673878) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 675614715594063880) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 7453250308979743342630) (lf 6241869853) (lf 6241869853)) (lf 3490145)) (node (node (lf 10920724719606218129416) (lf 725164211931660302) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 40136939708425) (lf 107761535320076) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 9002956957358282653738) (lf 16443547845) (lf 16443547845)) (lf 9298122862643030704144))) (node (node (node (lf 112711552966797) (lf 8043618172535514284062) (lf 112711552966797) (lf 112711552966797)) (node (lf 475187) (lf 90170758578212) (lf 475187) (lf 475187)) (node (lf 6040485971) (lf 1125981278890934292) (lf 6040485971) (lf 6040485971)) (node (lf 13872528070710259286072) (lf 1107996566927278154) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 100615985504407) (lf 7896134305132256542774) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515689) (lf 141303619682374) (lf 1515689) (lf 1515689)) (node (lf 5973385241) (lf 97866870046746) (lf 5973385241) (lf 5973385241)) (lf 3490065)) (node (node (lf 34636696870927) (lf 1157506477221642248) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325111) (lf 9076563770976462258184) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 7748542329347709157414) (lf 6376087639) (lf 6376087639)) (lf 3375485)) (node (node (lf 3087368235) (lf 1157559254183215118) (lf 3087368235) (lf 3087368235)) (node (lf 129206509478091) (lf 666610814874189838) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664285675688) (lf 9002893911361545863218) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 9371864807339775852568))) (node (node (node (lf 13892722831) (lf 9298140884738121613342) (lf 13892722831) (lf 13892722831)) (node (lf 12416491669) (lf 945847192018108454) (lf 12416491669) (lf 12416491669)) (node (lf 64327672045637) (lf 9076545764274534137878) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204578791611) (lf 135256305746036) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 119307280507029) (lf 9371864826031473524794) (lf 119307280507029) (lf 119307280507029)) (node (lf 94902964506261946789871642) (lf 14094180434) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 52232909905947) (lf 134150754304026) (lf 52232909905947) (lf 52232909905947)) (lf 3506473)) (node (node (lf 8191210140627843104918) (lf 1107974028146950152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564849) (lf 9127690248) (lf 1564849) (lf 1564849)) (node (lf 17114587343) (lf 7231925411090868355114) (lf 17114587343) (lf 17114587343)) (lf 5829873768000938803216)) (node (node (lf 59927477723149) (lf 909815645347594260) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912724082885) (lf 765690006676520974) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577896691) (lf 9076743938051301589042) (lf 16577896691) (lf 16577896691)) (lf 9371657643955939688476)))) (node (node (node (node (lf 91269532598408) (lf 8855274910680699322396) (lf 91269532598408) (lf 91269532598408)) (node (lf 97318524510351) (lf 17248206870) (lf 97318524510351) (lf 97318524510351)) (node (lf 999913480378728590) (lf 1098956382189174798) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104664461525) (lf 1107993268392394820) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 114908697043081) (lf 9298059827641410191404) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633159703) (lf 17248370730) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 82470620413974) (lf 134704470204565) (lf 134704470204565)) (lf 1153060609606779068)) (node (node (lf 102265185861787) (lf 9372062994310682837068) (lf 102265185861787) (lf 102265185861787)) (node (lf 9224227824150620029082) (lf 76974940848136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120410684874907) (lf 1098968476817080356) (lf 120410684874907) (lf 120410684874907)) (lf 3391821)) (node (node (lf 1368103) (lf 1157540562351046668) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 6272640659568023879692) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105561) (lf 11409080362) (lf 2105561) (lf 2105561)) (lf 9297933711458680799248))) (node (node (node (lf 900812294652559497) (lf 7527046288075924013086) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702697) (lf 1157540563290570778) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 7231889370199221420052) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672183) (lf 135247849947206) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14295474325) (lf 7896134300734210031662) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 909834887673495620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631447) (lf 6567788572444494970906) (lf 122609976631447) (lf 122609976631447)) (lf 2105597)) (node (node (lf 121506572230805) (lf 9372026973210245202010) (lf 121506572230805) (lf 121506572230805)) (node (lf 2072765) (lf 84671522357256) (lf 2072765) (lf 2072765)) (node (lf 6241755165) (lf 9076563787469136674854) (lf 6241755165) (lf 6241755165)) (lf 3408241)) (node (node (lf 11342766245) (lf 801729253887852558) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 9395814412) (lf 14564270277) (lf 14564270277)) (node (lf 974887) (lf 1098971775352274986) (lf 974887) (lf 974887)) (lf 6346382606463792283672))) (node (node (node (lf 112161730035853) (lf 9371783745845017919518) (lf 112161730035853) (lf 112161730035853)) (node (lf 16308986035) (lf 141298250907684) (lf 16308986035) (lf 16308986035)) (node (lf 1089990970954121427) (lf 115458653700116) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16712130777) (lf 9076897073632771997770) (lf 16712130777) (lf 16712130777))) (node (node (lf 14429708439) (lf 8043744286519220420662) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 111061479817290) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 107762474844186) (lf 14564384981) (lf 14564384981)) (lf 3473689)) (node (node (lf 52228882882575) (lf 74771488579592) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292335) (lf 97865662087176) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 945847188461338662) (lf 8523604055) (lf 8523604055)) (lf 3473789)) (node (node (lf 129204361732267) (lf 1157507577538592788) (lf 129204361732267) (lf 129204361732267)) (node (lf 119860593524939) (lf 82472901722126) (lf 119860593524939) (lf 119860593524939)) (node (lf 137454725709994) (lf 97863783202866) (lf 137454725709994) (lf 137454725709994)) (lf 9372080980121890029592))) (node (node (node (lf 13892968591) (lf 9371765736944066543656) (lf 13892968591) (lf 13892968591)) (node (lf 16443220133) (lf 1107976778603741222) (lf 16443220133) (lf 16443220133)) (node (lf 102762974726248130400518164) (lf 765694407273168918) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9372081034555501134042)) (node (node (lf 6789122479188201341064) (lf 8043735281518988918842) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916399648923) (lf 1108000967859552338) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626072629275) (lf 7231871364596804927524) (lf 67626072629275) (lf 67626072629275)) (lf 3457325)) (node (node (lf 270367) (lf 1157503178955145228) (lf 270367) (lf 270367)) (node (lf 1548465) (lf 137448081276936) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 801734199408476202) (lf 778333) (lf 778333)) (lf 7600761199080276983824)) (node (node (lf 97318390292621) (lf 10805739540) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 9002776797980024717326) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846348531) (lf 134152364916786) (lf 16846348531) (lf 16846348531)) (lf 7527046286976412385308)))) (node (node (node (node (lf 40134926082057) (lf 7527172387765978988572) (lf 40134926082057) (lf 40134926082057)) (node (lf 855780697969082534) (lf 1125988427595989014) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 122059683872910) (lf 9002920913168100835342) (lf 122059683872910) (lf 122059683872910)) (node (lf 9298276040563618513108) (lf 945866977925742662) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7674638256168252850316) (lf 9371864818334892130348) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802102669491) (lf 1157562554597195818) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834291348) (lf 1125982378402562070) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140204578889951)) (node (node (lf 119859250970779) (lf 9298122896727891165262) (lf 119859250970779) (lf 119859250970779)) (node (lf 4094124077) (lf 7748272096877392019464) (lf 4094124077) (lf 4094124077)) (node (lf 8191345281055680184474) (lf 1098968476817391652) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391829)) (node (node (lf 11745435815) (lf 17248124940) (lf 11745435815) (lf 11745435815)) (node (lf 125358554316997) (lf 9076545758776975998988) (lf 125358554316997) (lf 125358554316997)) (node (lf 9445732885817342951584) (lf 7748542331546732412970) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 8043618164838932889616))) (node (node (node (lf 42334217707533) (lf 8043564129339985739806) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686289) (lf 17248239642) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 801722104780570644) (lf 14027432081) (lf 14027432081)) (node (lf 140204310192311) (lf 16778215494) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47830836387863) (lf 9372026949020989390894) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 1157559257807093828) (lf 3825655833) (lf 3825655833)) (node (lf 999917878962176150) (lf 9224119719063502241818) (lf 999917878962176150) (lf 999917878962176150)) (lf 3449251)) (node (node (lf 6936696433977169445004) (lf 88520082333708) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228341815) (lf 91268592222216) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 97867675353126) (lf 16980353243) (lf 16980353243)) (lf 3506545)) (node (node (lf 97318121808009) (lf 909815644944941070) (lf 97318121808009) (lf 97318121808009)) (node (lf 14564270217) (lf 909804097791148044) (lf 14564270217) (lf 14564270217)) (node (lf 16712081577) (lf 135251339690026) (lf 16712081577) (lf 16712081577)) (lf 6862900447727854010392))) (node (node (node (lf 43432789811215) (lf 8043699237328807100446) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416606357) (lf 765703206922960934) (lf 12416606357) (lf 12416606357)) (node (lf 133055538446547) (lf 135249863294996) (lf 133055538446547) (lf 133055538446547)) (node (lf 2056315) (lf 1098993765584830546) (lf 2056315) (lf 2056315))) (node (node (lf 13745439023113) (lf 9298140897932261146678) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624059232307) (lf 13557047370) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368585) (lf 84669643669530) (lf 14564368585) (lf 14564368585)) (lf 3391773)) (node (node (lf 86441664369572614550765582) (lf 945844441561317384) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 9127378952) (lf 17114325167) (lf 17114325167)) (node (lf 4649007398023202455582) (lf 11140956198) (lf 4649007398023202455582) (lf 4649007398023202455582)) (lf 3383707)) (node (node (lf 128655344107691) (lf 747686058761961492) (lf 128655344107691) (lf 128655344107691)) (node (lf 1679437) (lf 84671925010446) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 1125997771565350962) (lf 68726792233005) (lf 68726792233005)) (lf 7526983236581629083676))) (node (node (node (lf 9346855575561) (lf 6862972516317008347180) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675520901268) (lf 1157522972178006058) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 121510330785989) (lf 9224137731262988501014) (lf 121510330785989) (lf 121510330785989)) (lf 9298289549712696230074)) (node (node (lf 1269787) (lf 9371927876426256826426) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 141303619682412) (lf 105015911276715) (lf 105015911276715)) (node (lf 138003542139091) (lf 91270471270436) (lf 138003542139091) (lf 138003542139091)) (lf 3522871)) (node (node (lf 1319071) (lf 725164211797442572) (lf 1319071) (lf 1319071)) (node (lf 1515681) (lf 6051171644292049518604) (lf 1515681) (lf 1515681)) (node (lf 1056857) (lf 9224173771055123808298) (lf 1056857) (lf 1056857)) (lf 6346391609265000529936)) (node (node (lf 97318390243469) (lf 1125988427461771284) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 801718803695550478) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846315699) (lf 909834881834991684) (lf 16846315699) (lf 16846315699)) (lf 9297933718055750565916)))) (node (node (node (node (lf 13490069641) (lf 8855419025868775440412) (lf 13490069641) (lf 13490069641)) (node (lf 7583703087) (lf 1157518573057687578) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 134149948997646) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 1107996566926999622) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46731190542357) (lf 9298140892434703007788) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322675) (lf 945853789087875122) (lf 135802505322675) (lf 135802505322675)) (node (lf 52232641470487) (lf 1098960780235997206) (lf 52232641470487) (lf 52232641470487)) (lf 1153061709118423230)) (node (node (lf 51129237069845) (lf 9372026966613175435342) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107757) (lf 9224011622776840503304) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956382669815962) (lf 9224480012531250675748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375457)) (node (node (lf 1384489) (lf 1157562552583929868) (lf 1384489) (lf 1384489)) (node (lf 47284235075655) (lf 9002776796880513089548) (lf 47284235075655) (lf 47284235075655)) (node (lf 16242262244) (lf 9076707904856236048426) (lf 16242262244) (lf 16242262244)) (lf 9298077826646756917264))) (node (node (node (lf 41784394874893) (lf 7527109338470707314718) (lf 41784394874893) (lf 41784394874893)) (node (lf 16174686353) (lf 1125988427864424474) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 107762072190996) (lf 1728595) (lf 1728595)) (node (lf 1144050661371592886) (lf 945866979670638666) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 47281013456919) (lf 9150422830154240180278) (lf 47281013456919) (lf 47281013456919)) (node (lf 8120639513) (lf 10805411910) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568553951382) (lf 9076563780872066908186) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3383707)) (node (node (lf 1302559) (lf 137449759055994) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 7748398197666958622728) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 945847186716409894) (lf 14832803997) (lf 14832803997)) (lf 3424633)) (node (node (lf 12416524425) (lf 141296774512654) (lf 12416524425) (lf 12416524425)) (node (lf 5235114059) (lf 1125976880844734476) (lf 5235114059) (lf 5235114059)) (node (lf 136355549839528) (lf 882803388197666866) (lf 136355549839528) (lf 136355549839528)) (lf 7527046284777389129752))) (node (node (node (lf 42884040622095) (lf 8043735266125826129950) (lf 42884040622095) (lf 42884040622095)) (node (lf 16443220147) (lf 882796797234806822) (lf 16443220147) (lf 16443220147)) (node (lf 64327135158341) (lf 747680006213517334) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827243499579) (lf 16375513196) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84628054252200188107210760) (lf 9372080996614564446262) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 32439015923739) (lf 1107996569813041226) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564270233) (lf 1125984577425817626) (lf 14564270233) (lf 14564270233)) (lf 3359007)) (node (node (lf 105014032031887) (lf 17248092168) (lf 105014032031887) (lf 105014032031887)) (node (lf 499761) (lf 909801898767892488) (lf 499761) (lf 499761)) (node (lf 14967070879) (lf 135251071254566) (lf 14967070879) (lf 14967070879)) (lf 6346364587667236257808)) (node (node (lf 24741897609229) (lf 801729254290505748) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 90169483231246) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 9076707909254282559538) (lf 1974385) (lf 1974385)) (lf 8043492070646436053020))) (node (node (node (lf 82208726765350394861289480) (lf 9371765739143089799212) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1499191) (lf 909820594022334506) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 7748434234160559046678) (lf 117112149942421) (lf 117112149942421)) (lf 68727329366109)) (node (node (lf 50031738740763) (lf 9298276008120105762874) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001528610987) (lf 17248993398) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003542139035) (lf 93469494558756) (lf 138003542139035) (lf 138003542139035)) (lf 3408193)) (node (node (lf 1351717) (lf 747686058225090572) (lf 1351717) (lf 1351717)) (node (lf 2105505) (lf 639588120148426764) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 882798992701292586) (lf 1827025) (lf 1827025)) (lf 7895918111459421437968)) (node (node (lf 846773498580123788) (lf 765700457405693974) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989720716) (lf 882783599538503694) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727597867093) (lf 1107993268392083524) (lf 68727597867093) (lf 68727597867093)) (lf 6863008536317934354460))))) (node (node (node (node (node (lf 1237135) (lf 7822257242551085383708) (lf 1237135) (lf 1237135)) (node (lf 34637770743823) (lf 88520753250326) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858300559) (lf 945833992576876558) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028053) (lf 115461874925636) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 97316511015053) (lf 9297996777246626889772) (lf 97316511015053) (lf 97316511015053)) (node (lf 30239992635415) (lf 11408850977) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 107762206408726) (lf 134705007206597) (lf 134705007206597)) (lf 114852675792886373586534460)) (node (node (lf 102815008792731) (lf 9371900864724097204300) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001260044443) (lf 6272523563778688778248) (lf 138001260044443) (lf 138001260044443)) (node (lf 122610245001371) (lf 909817289648947236) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 125905692598437) (lf 88520081850380) (lf 125905692598437) (lf 125905692598437)) (node (lf 5637734469) (lf 84671790792716) (lf 5637734469) (lf 5637734469)) (node (lf 2105565) (lf 909820588183830570) (lf 2105565) (lf 2105565)) (lf 7600833256674315042832))) (node (node (node (lf 110511187435657) (lf 6862945487022662680606) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703081) (lf 909815645750247450) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 91269397528596) (lf 7583965201) (lf 7583965201)) (node (lf 136905775538391) (lf 1126015363751493702) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10537345173) (lf 9297996778346138517550) (lf 10537345173) (lf 10537345173)) (node (lf 135802505322647) (lf 1125997774183022642) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415315) (lf 90170288537626) (lf 135804250415315) (lf 135804250415315)) (lf 1056889)) (node (node (lf 85837127663781805736230924) (lf 9372026971011221946454) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 82472499068936) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 7748398214159633039398) (lf 8389369941) (lf 8389369941)) (lf 3514795)) (node (node (lf 97318121824421) (lf 738678859104550926) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460473106039078920) (lf 909804095509413900) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16443547813) (lf 9076743933653255077930) (lf 16443547813) (lf 16443547813)) (lf 9372026932528314974224))) (node (node (node (lf 94568470151309) (lf 8855274911780210950174) (lf 94568470151309) (lf 94568470151309)) (node (lf 3892756531) (lf 909817295487451172) (lf 3892756531) (lf 3892756531)) (node (lf 6040502355) (lf 909808495837659156) (lf 6040502355) (lf 6040502355)) (node (lf 13872528070710125068344) (lf 134153975529546) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 12282175639) (lf 9150512902146787754038) (lf 12282175639) (lf 12282175639)) (node (lf 1515673) (lf 135250735710278) (lf 1515673) (lf 1515673)) (node (lf 8120901705) (lf 9002812833374113513498) (lf 8120901705) (lf 8120901705)) (lf 3522833)) (node (node (lf 52228882915343) (lf 725164211529007112) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 9224137723566407106568) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 111061815083046) (lf 6376087631) (lf 6376087631)) (lf 3391869)) (node (node (lf 3892674603) (lf 1107974028549603342) (lf 3892674603) (lf 3892674603)) (node (lf 129207314784459) (lf 7453151216593801478158) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250187) (lf 9224254840246463135794) (lf 16846250187) (lf 16846250187)) (lf 7896134288639582126104))) (node (node (node (lf 96217938927759) (lf 9371927861033094037534) (lf 96217938927759) (lf 96217938927759)) (node (lf 16443187365) (lf 141298385125414) (lf 16443187365) (lf 16443187365)) (node (lf 51132995510293) (lf 6567806584643981230102) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204578660539) (lf 137455329034356) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 101715094446217) (lf 8043708259921224646714) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665770) (lf 17248698450) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 67626072694859) (lf 135250265948186) (lf 67626072694859) (lf 67626072694859)) (lf 3522857)) (node (node (lf 8191210140627843104910) (lf 1157560353292206088) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564833) (lf 1098953083654602760) (lf 1564833) (lf 1564833)) (node (lf 14966972575) (lf 801734196858339370) (lf 14966972575) (lf 14966972575)) (lf 6420169578360718196752)) (node (node (lf 90671650296583557193433100) (lf 945844442366623764) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082829) (lf 7748398200965493506062) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846332147) (lf 9224317890641246437426) (lf 16846332147) (lf 16846332147)) (lf 6862945485923151052828)))) (node (node (node (node (lf 1122313) (lf 9150422815860589019164) (lf 1122313) (lf 1122313)) (node (lf 105015105904807) (lf 1098966829831716886) (lf 105015105904807) (lf 105015105904807)) (node (lf 114363102478478) (lf 1107963581578133518) (lf 114363102478478) (lf 114363102478478)) (node (lf 16980549861) (lf 134153572876356) (lf 16980549861) (lf 16980549861))) (node (node (lf 114910844559501) (lf 7600977387255553949740) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407855638) (lf 1098971778372239402) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 10066903062) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153060609204125884)) (node (node (lf 119857371906203) (lf 9372081008709192351820) (lf 119857371906203) (lf 119857371906203)) (node (lf 9224227824150619963546) (lf 6272532570977943535624) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407855771) (lf 111061680865316) (lf 138003407855771) (lf 138003407855771)) (lf 3457357)) (node (node (lf 3691323431) (lf 88520082161676) (lf 3691323431) (lf 3691323431)) (node (lf 116561924391109) (lf 747674508655378444) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777825) (lf 1098971775351963690) (lf 1777825) (lf 1777825)) (lf 7527055287578597376016))) (node (node (node (lf 1155085) (lf 7600833264370896437278) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 88521021685786) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 765693305211404308) (lf 14027448465) (lf 14027448465)) (node (lf 136905775308983) (lf 137447141638214) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 116558702772373) (lf 8043708253324154880046) (lf 116558702772373) (lf 116558702772373)) (node (lf 9076653869361651925142) (lf 141300398391364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 7453232287984164061210) (lf 135804116164759) (lf 135804116164759)) (lf 2105593)) (node (node (lf 103914386186381) (lf 9372063014101892137072) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684992669) (lf 90169080578056) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 9224137740059081523238) (lf 8389369885) (lf 8389369885)) (lf 3441009)) (node (node (lf 11879653543) (lf 1157522970298957838) (lf 11879653543) (lf 11879653543)) (node (lf 119310502109321) (lf 1098955282677547020) (lf 119310502109321) (lf 119310502109321)) (node (lf 581671) (lf 1107978974741233706) (lf 581671) (lf 581671)) (lf 6862891440528599253016))) (node (node (node (lf 918828892453732493) (lf 8043681222930297585694) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 133603213631667) (lf 11007172644) (lf 133603213631667) (lf 133603213631667)) (node (lf 119861130461395) (lf 9932996628) (lf 119861130461395) (lf 119861130461395)) (node (lf 16712130745) (lf 9224471026222716846154) (lf 16712130745) (lf 16712130745))) (node (node (lf 118209782210711) (lf 8855401025763917086774) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622809) (lf 141300801044554) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 9224254827052323602458) (lf 14564384969) (lf 14564384969)) (lf 3490073)) (node (node (lf 52231030431767) (lf 88519813414920) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819292319) (lf 882780298453483528) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 115459861659686) (lf 6376054815) (lf 6376054815)) (lf 3506557)) (node (node (lf 129205167055019) (lf 725164212334313492) (lf 129205167055019) (lf 129205167055019)) (node (lf 128656686547147) (lf 6272586617472006963214) (lf 128656686547147) (lf 128656686547147)) (node (lf 68727060930637) (lf 11945951282) (lf 68727060930637) (lf 68727060930637)) (lf 6198817663272125448220))) (node (node (node (lf 113811198828687) (lf 8043618178033072422952) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443023509) (lf 1157560355305472038) (lf 16443023509) (lf 16443023509)) (node (lf 119311307530437) (lf 93468555034646) (lf 119311307530437) (lf 119311307530437)) (lf 9372081034555501134010)) (node (node (lf 7969822190145161576596) (lf 8855419042361449857082) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399583387) (lf 1126015366369067090) (lf 103916399583387) (lf 103916399583387)) (node (lf 104575551798932480008470554) (lf 747687702794911780) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3506477)) (node (node (lf 270365) (lf 725160913262510092) (lf 270365) (lf 270365)) (node (lf 1548449) (lf 9076897037348888281096) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 97867943788586) (lf 778329) (lf 778329)) (lf 7822122127965194256400)) (node (node (lf 103915460059301) (lf 17248190484) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 9076563774274997141518) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880275) (lf 135251876560946) (lf 16577880275) (lf 16577880275)) (lf 7600833263271384809500)))) (node (node (node (node (lf 39585103151113) (lf 8043681221830785957916) (lf 39585103151113) (lf 39585103151113)) (node (lf 855780697969082510) (lf 738678859909857306) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 5436465229) (lf 115458251046926) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 111057922768966) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252850312) (lf 9298086849239174463532) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101717107859607) (lf 882803394304573490) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 111060741341206) (lf 1761367) (lf 1761367)) (lf 140204578889919)) (node (node (lf 1286173) (lf 9371909873022863589454) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 639585921125171208) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 134151425392676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424597)) (node (node (lf 12282306727) (lf 1157559254048997388) (lf 12282306727) (lf 12282306727)) (node (lf 5302198343) (lf 765688907164893196) (lf 5302198343) (lf 5302198343)) (node (lf 1925349) (lf 909820590465564714) (lf 1925349) (lf 1925349)) (lf 7527172381168909221904))) (node (node (node (lf 42334217805837) (lf 8043600158137004769310) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 1098966830100152346) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 97866467393556) (lf 16174948553) (lf 16174948553)) (node (lf 1144050661371822294) (lf 1108019656671526982) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 47832447000599) (lf 9372080992216517935150) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639543) (lf 1126007669787672644) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571222) (lf 7231889373497756303386) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3482023)) (node (node (lf 8117414157133615939732) (lf 93469293944874) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228341807) (lf 9076545756577952743432) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 882796791127900198) (lf 14832853149) (lf 14832853149)) (lf 3539313)) (node (node (lf 11879653541) (lf 1157536164438687758) (lf 11879653541) (lf 11879653541)) (node (lf 972891882211803272) (lf 111060070252556) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16174882985) (lf 137450362978346) (lf 16174882985) (lf 16174882985)) (lf 7600770210677578252312))) (node (node (node (lf 43433863553039) (lf 9371864810638310735902) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443187379) (lf 1157518573862993958) (lf 16443187379) (lf 16443187379)) (node (lf 1744981) (lf 137448886583316) (lf 1744981) (lf 1744981)) (node (lf 69827377979483) (lf 134154512400466) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 31337759301653) (lf 9372026953419035902006) (lf 31337759301653) (lf 31337759301653)) (node (lf 33539064422427) (lf 17248632906) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885013) (lf 10335338522) (lf 16711885013) (lf 16711885013)) (lf 3440925)) (node (node (lf 87421577519247) (lf 1157540562082611208) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 1098953083654291464) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 1098969576329019430) (lf 14967070935) (lf 14967070935)) (lf 3506559)) (node (node (lf 128655344124075) (lf 1157516373631746068) (lf 128655344124075) (lf 128655344124075)) (node (lf 59928551710789) (lf 9076491716680959082510) (lf 59928551710789) (lf 59928551710789)) (node (lf 68177238007884) (lf 7748542335944778924082) (lf 68177238007884) (lf 68177238007884)) (lf 7600770212876601507868))) (node (node (node (lf 44531361898509) (lf 7527055302971760164908) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098979476094877844) (lf 882798996258062378) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 134705007206611) (lf 7231925400095752077334) (lf 134705007206611) (lf 134705007206611)) (lf 9372076526007534436538)) (node (node (lf 32437673631771) (lf 9150666026733141884986) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 141303753916524) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439131) (lf 9076545771971115532324) (lf 121510733439131) (lf 121510733439131)) (lf 3359035)) (node (node (lf 1319069) (lf 1157509776025010188) (lf 1319069) (lf 1319069)) (node (lf 2105529) (lf 6272532573176966791180) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 882798990151155754) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 6862900443329807499280)) (node (node (lf 103915460010125) (lf 1157509776696098838) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 97866064740366) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16309182643) (lf 945863679390826564) (lf 16309182643) (lf 16309182643)) (lf 6862972507520915324956)))) (node (node (node (node (lf 11342651529) (lf 9150566931048665137180) (lf 11342651529) (lf 11342651529)) (node (lf 3288703017) (lf 801729254693158938) (lf 3288703017) (lf 3288703017)) (node (lf 7583965261) (lf 135249460641806) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 1126010965704917062) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1879244821) (lf 9371927868729675431980) (lf 1879244821) (lf 1879244821)) (node (lf 135801968418983) (lf 141299190431794) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 134150485868566) (lf 65426781003847) (lf 65426781003847)) (lf 1153061708849987774)) (node (node (lf 33537051025421) (lf 9372062995410194464846) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107741) (lf 6272559592575707807752) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 6567806593440074252326) (lf 6241869909) (lf 6241869909)) (lf 3408225)) (node (node (lf 22542605918217) (lf 725160913396727822) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 801717704183922700) (lf 1646665) (lf 1646665)) (node (lf 2007269) (lf 9224281857446180896810) (lf 2007269) (lf 2007269)) (lf 9371864802941729341456))) (node (node (node (lf 95118293082253) (lf 7600896314765679738910) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 1157562553523453978) (lf 1466419) (lf 1466419)) (node (lf 50033618231379) (lf 909808493555925012) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144050111280234678) (lf 115462277578826) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 47282624069655) (lf 9297996782744185028662) (lf 47282624069655) (lf 47282624069655)) (node (lf 1515703) (lf 17247862854) (lf 1515703) (lf 1515703)) (node (lf 8120901719) (lf 7231925402294775332890) (lf 8120901719) (lf 8120901719)) (lf 3408145)) (node (node (lf 17044242358287) (lf 1157502079175065608) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309023) (lf 765686710691774472) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 91266713436198) (lf 16980353229) (lf 16980353229)) (lf 3449251)) (node (node (lf 6789194545579406164104) (lf 10805690382) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6040420427) (lf 134149814779916) (lf 6040420427) (lf 6040420427)) (node (lf 131956697792680) (lf 7453367409167124955186) (lf 131956697792680) (lf 131956697792680)) (lf 9371765728147973521432))) (node (node (node (lf 42884040736783) (lf 8043744273325080887326) (lf 42884040736783) (lf 42884040736783)) (node (lf 12013838485) (lf 91270270205990) (lf 12013838485) (lf 12013838485)) (node (lf 46734814781461) (lf 7748380190965030502422) (lf 46734814781461) (lf 46734814781461)) (node (lf 68177976049722) (lf 16509747308) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 84628054252200188107194376) (lf 8043681238323460374586) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67623924949035) (lf 1126010968322555978) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711884953) (lf 111061009776666) (lf 16711884953) (lf 16711884953)) (lf 3408159)) (node (node (lf 122606218076303) (lf 1098953083653988360) (lf 122606218076303) (lf 122606218076303)) (node (lf 96718788214909369626001440) (lf 111059801817096) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 137450094542886) (lf 14967038159) (lf 14967038159)) (lf 7526956208386795044880)) (node (node (lf 59926403964965) (lf 1157522970701611028) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 91268994875406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1657395039200477232) (lf 9224281861844227407922) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 8855148809891132719132))) (node (node (node (lf 82209907429036952849072140) (lf 7527109346167288709164) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772796967) (lf 909820591874850858) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319253) (lf 97866601611286) (lf 134704470319253) (lf 134704470319253)) (lf 68727329366077)) (node (node (lf 31887850700827) (lf 9371864833728054919240) (lf 31887850700827) (lf 31887850700827)) (node (lf 138001528610971) (lf 16778535034) (lf 138001528610971) (lf 138001528610971)) (node (lf 122610245066955) (lf 801730900873592868) (lf 122610245066955) (lf 122610245066955)) (lf 3440961)) (node (node (lf 2953117733) (lf 1157516373094875148) (lf 2953117733) (lf 2953117733)) (node (lf 9445588753034933305504) (lf 78074720927756) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 107763548586026) (lf 2105567) (lf 2105567)) (lf 8043492064049366286352)) (node (node (lf 846771849111306380) (lf 1157522970835828758) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 107761669537806) (lf 1695823) (lf 1695823)) (node (lf 8322482293) (lf 1126007667170000964) (lf 8322482293) (lf 8322482293)) (lf 8043600157037493141532))))))
set_option maxRecDepth 524288 in
private def p29479 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c963558f2b0f7e00ac460800f00263c943c94f2b907202ac78a48d38376062a465c6b10d5e00ac571483980563b3435686ab11ba1abc46d88cb0bfa1ac446b802b118216442c6858706ee234c46183fd005e2bdc57a85d110fa010c0228793100220e415d82bd10da1efc00f8f3295ef1ac43578ae38b3e16ea469c5cf07062aba015c6ab0d62235c35688dd0056230c2e78af2805700ac007858d1d861aac35888d70d5e236c571886d057600ac00786ad11ba1a842c8858d06fa0ddc46585fd0986149c323873b0d661c5446985d110fa3c943c980110f7e03cc04d846d07020eda469c6ad0d56237435788db119617f457a859f11a52b8e7958f2d15ea16c479788d38d561abc356858d0afe18542f285e915ee2b8c55f84b3093e234a797c02b001e16347614f2d8056003c35586af11b61ab446e858d0bfa3b0c4654f2b8056003c2c8858d1e560eda41cc6ad0d56237418f852f0d62235c213822902e61abc46d86a106fa17f426186470e761cf435986b50daa1b04390812500fe15dc07a814700a23c0c41c4f2b8d561ac446b86ad11ba174443e8f350056003c35788db0d4216342c3837d06ee0dc41c0838b119617f426185270c8e1cec359871508da026c07987bf013a3cb20a7c0b10d5a1aac46e86a10afe0df41b4852f063e15dc092835f029e03d40b2883880571aac35788db0d62235c35688dd0b2216342c3837d06ee00ac2e885cf10fa230c79a8f2f1e620ff40178043008a1e4c4008173045214bc18f88c90d7e1acc36a8125024e026c79584cb0f7e3c7c79bc00301dd3cd635586b111ae1ab446e85d110fa1abc46d858d06ee0aec15e8f3710da1efc799cf0900163aba797c6ab0d5e236c46584c30d5a23742fe86b111ae00ac2e788c30ba221f4350837b06e2191c39e86b50d823cbc79289630f26167c11488c91e3a0802797c6ab0d5e236c46584c30d5a23742fe86a10c8e1cf435a86c10d62235c01585cf1186174443e85910b0e3cd446483b107f9232601780430f2605cc797402b8d561abc46d86b111ae1ab446e86a112b20ec479a88c90e5e1ad439e8f370056232c2fe84c30c8d00ae35586af11b6256479b83b10d62235c79a88c90e5e1ad43708abf1e66132c3df802b10da16bc0d14f3785760af4436802b0f7d3cce4ac83b10d561ac446b8f3511921cbc35a873d0d9624ec35788db0d4216342c386470c8a17ec799849501ba02ac3df48c98d561ac446b86a10b22161c2bf85e1083e106421388c311921e4c1fe808508253cd6113822910da00a43c94f338162185c355858d0afe2afc25d84a511a53cc635586b111ae1ab446e838b1186173c1d889589e5703d435586af11b61ac446b86ad11ba1a842c8858d0b0e0df41b8809b092a04dc2fd88010c8e3cac08c873d0ba2173c35a887d11861b041fe80430f2608a4797c42701053cb6400804502753cae18f852f0c8e1a1c794c73b1e4f1d243a34f258b220df41bd804301313c8e2fe84c30a4e191c392c46b0e4a1cea790c6af0d6216f2368c6bb0da13c7e2c8858d076d3c760c285bc9e37001c7574f19861e0942542ca85132207745264f178bee094278ac58d06fa0ddc077800301e53c4e2fa830504a13c462cc82509e1f0c140864f0d89ce1112785c6ab0aca1652784c233030a06fa761c4311d853c1e76a81269e0b15fc2094f0386d215fc0b34f018b46062a77fc5a107293bf62f882508ea715dc77e87208e3b15dc34887530e393be60bb85371df13bf635a873d0c893bae77585149df708ac0fe4ef98ab2165277bc4d509253bbe21585591de63bbc2ca83c309aa0e5277ac5ed055d3bce298853307293bc637e835e9ddf10ac2064eed87861032775c44f08a217cc28c4ee9832a0862773c6390bde12d2772c18500953b8e2f286389dc317342ce4edf8bda18da76ec2df048d3b6e35d87289db3064c1554ed78d6a1cf276ac5770daa1d2438f4ed38b3e0e52768c56508253b3e0bb8541008a04e2392c7490e291c4635c87250aed1bbe29585d503d20f8c37787270e211d4e3aa87529acb0b846b24ecd8b420e4a765c48d04e53b262fa825092f725ec4bc837e9d8f05e4757858d06fd3b162f6859c9d870e2c1db4ec18bce3ab275fc1851d7b0ca41394ebb8b520fca076c17901d93ae636d835f0d721c0a75bc9d513ae0dfa52bca5514ae0dfa75ac3450611276e4ec89db06fd3ace2fa859c9d6305e426e80f09d5f05e4078416382ea0d240b14ead8b921672755c5cb0b393a6e18f8e9a9d53080c7504ea78b960f4a752c5c707a53a862e48ea09d471d5437b4ea18606075a74fc6b1086608dc2f14e9d87aa0efa349c6a30d253a6e352852f06be049c37e8e998e921b5274bc6a90bbe0d7c39887330e013a5623e84529d2717bc22a4e918e921cb2747c1f1008d3a362d3859c9d1717c42ce48a98e561d5438948798d5a21e44544e8986f60da42e582149cf717bc73d4e87840a0722742c13f02093a0e2f9859c9d030fac1ca4e7f8232040a73ec035132139ee35786ab06ee0da431b8639095e0aaa73cc1190149284e1438a129cef1abc356847f0c29247e00e809690f7187c48f48798d621ab443d887891670e2c1f9487b8d621ab42e985d5116521e643d85cf10f139d60f183db1ce7046401e4e7183be2942737c637054212d2736c5af1585) (q (ReplayFast.packedGroup 6 0x131e03984c700921caa263c6af0d6216442c684c70df91cae35686ab0d6224c42c8837d06f60dc404c82010f52228c01a85d313211b1e11385910b1a1b1c057826f04c61cac1db8af68e5701cc1bd8371003201242b68201029b1ac4355814c8e131ac435785910b1a0edc57146c7844e184c36385c48dfb0edc2e146f78d621abc1bd8377037e16f2363c6b10d5e1b1c2dd46ed954a284c53746e98d621abc2e146c78d621abc01185bc829b173c2ea88a080e71ac4357814d0b3e01cc11385bd0b22163457b8023076d171635886af0b2216341d3c3b70b75089e2468ed280e7089c0a685fb05ca00bc03986af0d562434358890b0d4216442bf837b06ee3c543e281710996191c39e86b50d820e9c263879f0452109c041807f001e01440df8195082617121d3c3a70299089e35586af044e24320a6c6ab0d5e24340a6822785761b1c438414d8d621aac48586ad121e05342e8889505ca089c01f879f084e08a40b986e90252026c01786af121a1a842bf837d06d202b448384c30bfa191c51c873d0e82029c35a86b90f8a1b0436780db00fe02c409f816510ad089e03986ab0d62242c356890f0dd2026c172802f0d5e2434350859106fa0dec40d804902de14bc18f81270daa131c35988710b861bf4113801d012e018c03088ab10ae0d0415d835e8dd301cc1bb837104f5131e2c8837d06f60ddc00d84c7037d1b1e35786ab121a16341bb82bd056e1f14015801f018e3aba35fc37706e209ca340ce7b0975053635586af121a1ab4487814d120e17f457a8ed315ee2abc1cf8384829b115c0a68389155d05360a680730bc30ddc1b88ecb04e1108e1d88390874f167c79041b38d621abc0d985bc829b0e9c211800b00120532211c95900e62934355837b06ee1afa0a6c6b10d56242c2c8837b06fa025c3cf82290d42109c2f087310d6e1c8c380872f0d6a1cf44de893b0d5e2434356890f0afe0ddc1b8836914123b1c0b487c510ae132c15e814d0296191c2bb868106bd0e9e172802f00e61aac35786ad0b1a15fc1be8369001e000c0008709141226f40b48af510ae167c2f5813f0c2a28c41318f150f8a02cc05a802b1212092425a844902290b9603986ab0d5a243c358890b0d42161c2bf837d06f60dc41b48201112a088c2e8831d150a24ec0e084230f3e0e9c213881b0bc204e4395873501ea1af435c86f70d8a1b1c0078003000215b40408a0902d208fc180885711ca052c17246c780e61ac4355890b0d5a243c1b8837b040222542e884230f3e2644526837712b201d44de80090d7f06fc533819f10e115b654f837706d200140018a6705562824143802a88470dec2c8837d013207a6000809482a31aec363407380e63c0435781890d6216f4039c72d005e05f435586af0d5a243c358890b0d4201cc47f842302a222540c385ba82a3088c2e8831d03d2178474886ea80e71cb4017817d0d561ab448786b1121601cc00780290f3e05cc114842701061afc35986eb030a22542e8831d03d101ce39686ab0d5e2434356890f0d62242c2c8858d06fa0dec1bb80730bfa241c0c288950ba2256402680ad01e627ac3e280d500962824003809680e71cb435580730f3e05440c2804c82a316441bd837d012e0144396802f02fa1aac356890f0d62242c350858d0b0e0ddc1b8803f112a088c2e8831d12762bd44ac81e90dd21bb435e86b704de1b743a680f313d604dc34387c501aa03d42b68a0902a2055c42b40738e5a01cc77247938e76191a396c6af0d562434356890f0d62242c2c3837d06e21e4c3df81850e5a225440d85d102762bd405685fd120d1efe2d18f208f271aac2d186af0d62161c1be837104de04ec40d85bd0e5b1aac356890f0d62242c2c8837d06f606140dd889501320e9c3cf470b8b461ac435781ad0b791c2635786ab121a1ab4487837706e217ec2fe890704f6026c05680ab10361f140b7852f063e049c26582bd01be1b9e36a87490d9117164558057120914ae35b8730898f002404b43a7822e07642e88031009e26420a7c5f10c7100ae35886af0d5a1aac350858d0b0e237446b88db0056230421184c71072232c79587bf02e20af4295887d044617442f0872f0d6a1b2c384814f01be1c2c1d3414f829e00bc3558f2b0f7e00ac460859106fa0dec007801301321e4a0a7c6ab0d62235c01588c108461abc46d86ad11ba14ac43e85d10d42088c2f087310d6e1c8c380872f0d6a1b2c39686b30dd61b54465831d1e561efc15e81711072131c1bb837103d205f413d809b015a036c0a788008a571aac79587bf119620e401588c10b220df41bd837706e21b9c46185c504f60804056852b0092003c00a809710da002478445c58d621abc0c481850b8914ae35586b111ae1ab446e85cf12b21abc46d802b118214ac79587bf057a232c41c84c708461a841bd8369005e23242f0821d044e08a4452886d0f2606cc0428218919305c42c685870e5a1cbc35986b50e1a1b2c1f180df0e170e0404d84948dcf1aac35788db1e561efc15e81710056230426386b111ae108c79286e7005e011402188010f2608a446486bf0d821b0c35986b50d6e1b5436587010e46053c06e46e79e4a1aac35788db1e561efc15e86b111ae00ac46084c7084616442c3837b06e20ff4100838102fa06141d3886d0e16089c0d286bb0dcd) (ReplayFast.packedGroup 6 0x191a18ec6ab0d5e1ac449782bd02e21ab449886a106ee1b0c35b870106be0c74461cf0911410d762c88f0502da1aac35887a7123a0d7445a85b180ae27021aec37b06d23ba216cc22500221aac35786b1125e0af426581710d421b2c370873d01ba02c40d18645031a185c392416d807e1ac4357837706e216f42cf85a304f5052e35586b10f4e00fc357892f00f61f2c15e84cb02e21a8416c814b0842106c2128073123a240c1ae88730022037c4a286cf000600140b6435d8b2216342bf8023076e0fac20542d9807e1aac35786b1125e01ec3e582bd099605c4350821b044a088445a8873114206541ae80df128a1b3c001816d8d7227343a087250c2e19120a5c6ab0d621e9c01f86af125e01ec3e582bd099600bc35689310b1a161c1bd83771182003c0098011120621cc0b681bf06ba22840258047029617ec2fe8923071612520a5c3710b0e0df409b86ad0d561ac4498831d02fa1abc497807b0f960af42658171005e1a844f8864704c21cec39e814b13be1acc35a88690dd61bfc08381e706be0b6447d435d801e0ddc35586b1002221cc784816d8d621aac2bf837d06d200240058195134205a445a805310d100fe35586af0d6224bc03d87cb057a132c01786ad12620dc404d816d06ba0c7c18e8825114204a40568ecf007e01cc3d384211182003c0098011120621cc77f85b10b8905b635586b10d5a24c40b685278a5e149c43e8824918305c406f808307bf1b2c39f86c0829705c439e87410d6a1ae436086ff0d9e01fc1af814b01b505b635586af0d6224bc03d87cb057a132c350816d07be002446186450c8e185c2fd87251181230e04d86ab0d5e1ac4497807b0f960af42658171005e1ab449886a10b1a15fc1be83690e761d0435986b90daa1b3c40080db104a04a40b28869016a249c25a843d1e4621f605689228e4b1ac4355858d0afe0ddc1b484bb05621c2649380b700550f7e0b6809b0d561abc358892f00f61f2c2658171005e1a842c8858d0b0e15fc1be836902d221a41ef87090e4a02d4493840d096a12ec48e85ef0e8e21f4224847d125a0fcc03983bb083e2b3c4db8f07029a0154412803f0f4d21f603d86ad0d561ac449886af125e248c05785fd025228e409f89c48e8f16442c383a71cee16941f9472581361aac35786b1125e01ec3e582bd099605c401786ad12621a842c3857f140a036c46086c90bf61acc36a874710021a0c4128655025214644fb84ed12591c2635586b10afe05b41b4837d02d221a404d86af125e01ec3e582bd099605c435689310d42230c1f58709124e02d44d180db0d921b2c35986b510fa1bfc4128129008a01044fb88a10f4e0514110835e8e131aac358857f01361abc497807b0f960af426586a10b1a12d425d843d0c2e1c242fd847f0c861c9449147098afe1aac358836906fa05a443485910e123c1435686ab0d6224c41bd8369123a0f4c75385c7042e22d402c89c5137a19ec4e548c38d561ac42bf836906fa05a4434807b0f960e9c46080b5124e1f1438483cc9183026c35586af0d6224bc03d87cb057a132c0b8802f0d5a24c450880db0bfa1b2449186b3015a1b5440088248e131aac358857f06d20df40b488690d5a24c4357892f0b1a12d4224850d124617f451c89c5027e28421efc6ab0d6215fc1b4837d02d221a435689310d5e24bc2c8858d0a9615442a7892d123a249c25a840d089214341e18923074e17f451c8147138905b604d86ab0d5e1ac4497807b0f960af42658171005e1ab449886a10b2216342bf837d06f60ddc058800b0006001c06d86c90d961acc35a86d50e1a1c84400882502523c0c434816d0aee152c2a8892d123a10341e183b900e60f7c1c083b70dd21bd60df85a30b7505b635586b10b220dec1be80970f4e16342bf841b084a108448e890300e610341f583b680f700bc35686ab0d6224c4357892f0d4216441be837b0e123c543978003018e032400388ab013621a4015863d124e025c412816d056e0cfc25f854f0c3e1e9c297831f1d363c1c03d89668d771ab435586b112621abc49785fd0156248a148c74305221aec37a46f38eaa1bca455c0a71e291c261bd837706e20da43848ec6914b145c32a8682914705bc07c854b112b3b54092487d8b22161c36a8801005e0ff2438cac514221ac4355858d0afe2bac25a886d8942249a42bc2bd0c86037c3a088398e4e1b3a40dc0090429200618f8126883f1ac4355841f082e24723e2c5911e091efe2c8837d06f6019404a479f8d961cfc39047318d6e1b0a397c58d0afe0df41bb836901863abc396c00102d11c2635786b10042007c2e146fd8bde114a363c02101863aba263c0df0dce049a0a6c6b10d5a1aac0a684c7126115b62cd8614874f089c38480730d5e1aac2c6857f06ee0da40028003074e166413182ab005618e42b686ed09761bf22b6c56d0d621abc35586c70b9e24ba395c4b50c6d1b1e00180050d621abc355858d0afe0ddc1b482ab0ada00ac31c85cf0dda12ec39543a7800600141d380730d621abc355858d0afe0ddc1b486c70bca17a42f584b3056215b401586ed0dfa173c497872b8c3e249a37ec6af0d5a1aac499861f12511b1e35786ad015a18521d3c59f074e3c82263c5d311450e9e1d386b10d5e008c57143a78d8e089c35886af0b22163426385a7074d))) (q (q (ReplayFast.packedGroup 6 0xdf40b288690a9603e43568931063e14bc0b7858d06ee0dc4077809b0d76048c51c86d30d7a1c6c27886550cb623ec131830c807f009405886ad0d561ac4498831f0a5e05bc01185910b1a161c1be8377007e03143e580ef01361aec0918a390db60e9c35c874f00ee0ff2062c03f0d561ac41b4857f004a02c41be816510d21ab449886af125e16342c380b50166249c01580c502a6248c2248517096e171c319866e82a70af4265831f0a5e05bc350837706d217f404e8a390246274413186d502a60aba062c0250d561ac41b4857f01620df40b28869016a1abc49784cb007e138c3568931063e14bc0b780c50482248c2fe809d02461b5c35a84470e2e11aa01fc6ab0d620da42bf802501620df40b2886901ee23ec062803e84831aac35883690afe0094058837d02ca21a435689310d5e24bc350858d0b0e132c15e80b50166249c0158449096e145c30b86330caa167412085fb091e16a412485e084830c7c29786831e52190a0a9c6b30c2e1cec32140c586e20da42e585c7061d00fe35586b106d215fc01280b106fa0594434813f00460dec1bb8371018a00fc03983cf0f7e1e9c019896d00020024763893f037e0d743e5403f87721ac435583c3007e2472062c025027e008c062896d023226840a986bb04de27120a9c6b10d560094011813f12da04644d080f70f9602cc12f8241135d031605886b10d560dec1bb837106d200040048ec70f9602d405987250b46249c01586330b3900fe35586b106d215fc01280b106fa059443480f711f6050c09f80230b220dec1bb8371007e1d143a586bd0d6a1c4c06280010012026476381bf0f4e1f2c16c8872818b1aac35880230b220df41bd80950f4e106c201403f8d561ac41b4857f004a02c41be816510d2008c35689310b22161c1fe807706ee0dc401f827a80ef0c7c29786a10b0e15fc2fd85a502a6229201fc0b10d561ac42c6837706e209cc124802b01661f2c75780ab00423b32012c077004a1acc36a80230d621aac2c8858707fa00fc4b9800300f20314491838b120500fe26386ab0d62008c1b8837b007e0804450859106fa00c40f187a7097e27e2263c6ab0d62008c1b8837b007e0804450859106fa28244c880310f4e12fe001809880ef00fc01186b10d560dec1b88073040222840a68037132100fe01f8077004a1acc38a86ad0d561ac4498852f00461abc49785910b1a161c1be8377097e0ff41c0838b124617f4261846d0136027479b87ca897f01dc01f8073004607a4001897283d31ac43558033003a1e9a0f3c5a9072906ae2d48392807f1ba403b817d004a1acc37586ab0d6206140d588a100021ab435586b112620c7c011859106fa0dec04a87a7006208844bf81e712da070401f415583d21e9a03bc6b10d560094359807912461b5403b815486bb004443941558d561ac41be859106f6008c04c87a712061ba406281850062228203cc6ab0d6216441bd837d004602643d387150daa1ab4498852f02de1abc49785870bfa130c03c880108da00cc1c083fd05c901e635886ab0b1a0df41bb809b013a01e2062c6ab0d6216441bd837d004602643d386ad12620c7c297816f0b1a0ddc093893f0136004c03cc0f30f9501de38586ab0d6216441bd837d004602643d38f1f071601cc0198e6d12fd009635686ab0d6224c418f816f00461abc49786a10b2216342c3837d06f61b2439d80250f96132c15e80dd01b6003c04d809d0132248c3d38011002621cc481807902fa06144508031018a01dc24a40c584420e041c5807308421bba03cc6a106ee0dc413d80778bf6191a012c6ab0d621cec357892f0b1a0df41bd837706e20da401280ef1d8e02ac49184c300ee0aec00f887280ef0df41bb858d01de1aec35586af0d6224bc013c6a10c8d009601186ab0d5e1ac42c8837d06f601dc3d38099004a009c2e140778d561abc358892f0192249c25f871f0dbe1ab4498852f02de008c350835d06b20adc0158f15018a0384434854f0aee055403c8077127d0d7639d86ab0d621abc49780c9124e12fc3508f150d76190c30f80c700550cf6493861f0055053e35786ab053e053a18ec7330dc5086e0b884c684271ab435586b10a4e24c20b6c6af0d563b8a0a9c6af0d5a11ec2f4861482971cfc365407b8dfe0d7a01fc6b10d560dec1b48051040a084c45a4023804601f40038a0d0d561ac4011807b0f9601f4030886900ca24742a88063116a0d04004800700a200fc357892f057a132c0b886a10b0e0df41bb837106d21c9405986170056191415587390d7a1b740a980f5026e209407b824911f501f635786b10b220df41bd8097003a006c2e14023807e1ac4357837706e205b403e8023037616ec2cf827a80fb1aac35887a700f61f2c03e89030026257203ec16d0d561ac43d3837706ba0144003800900fa247420d821b116a01a4434814b0442230a0a5c6ab0d5e1ac4497807b0f960af42658171005e1a841bb836900fe1b0418e86b5067e052a10dc6ab0d5e1ac4497807b0f960af42658171005e1a841bb8369043601fc360831d0d6a0cf40a5c73d0056191430b82b080fb0d74004805102da1aac358807b0f961e9c0a586af125e0af42658171005e1ab449886a10b1a01ac0368869116a0d0410d831d00fe01f42b8842101aa01cc0aa8ec30dba248c35e85fd0e72) (ReplayFast.packedGroup 6 0x15fc1b48213000a16441bd807d0f52104c1ae42138d561ab42c8837b06fa025c3d482130d621abc2bf83690b86104c774833c84271f1435586ad04261ea41bd836905ca002c1aec219067b1ab435589210b6222da172c6ad0d56248410987a906fa15fc1b4816910d601544e042d98e6a090639386c484270df42c8837b123d01fe114842700fd07a628683d0830f12341c941558bca054e2cf859c829b1c9c36d40c58bca1672053c5eb0b3901e62d2859c804b0094411881301fa1f92012c025109a03e447a407787160ff2013c02700ee0b841718a7480ef2a5416e8aa8804f287451f82df1441009607d80f710cd008e17181c6801f1aac35786b1125e0dc4011858706fa0094412813b013601dc05387cb02e2009c00786a10996215c30b858d0afe0ddc1b4800500060ac425d833c804f1ac435583710046161c1be8025104a04ec056892304261abc49780a70f960af4265802700ee026c350859107fa0e0423684bf0e2900fe12f81be804f1aac358859106f60df401180990f4e01dc2c38371004a209409d83a712c6009c439801111561f2a013c3710046161c1be86ab0d620094412813b074e01dc4cb859106f602643d3896300ea271401f802680ef0dc4011858706fa1aac3588025104a04ec35689310d5e24bc2fe887c807f161c011837106fa1aac3588025104a04ec1d3899700e60dec57a820107ba061c55a839508fa001c438402780e6008c35886ab1142053473e402580461aac358859106fa0dec1bb837106d20094058802701323b1c3d387cb007e01cc019893f002221cc03b814d132101de1bd8371030a080201fc591004600fc2c383f8804f00fc01185910b0e03140b786ad0d561ac4498852f063e003c03b892300f2009c09280230b220df41bd803302a9009e01f80230b22161c01380c587f20b92013c6ad0d561ac4498852f063e003c03b892300f203143e586af125e132c15e8153013616342c380270bf60ddc1b8827b092a16a41c086d90d6e1c3c01f83d5072209040f485910afe0f8c205841e84831aac35886ad126214bc18f800f00ee248c03c80c50f961abc49784cb057a054c04d858d0b0e17ec24a837706e209ec2d483d50722124c13a803f00460dec33d814d048207a40fe899d0b920c042878672804f1b54359873b0d561ac40078077124603143e586af125e132c15e8026848328a41ed897682a705bc16c40c5804a02c42c6837d06ee02ac0774079807e009405880230d621aac2c8858d0b0e15fc1be837706d203d40b2886901ee03e447d892d0a321454335866904821f2c07786bb0e8e11f44cb8ab515b60fd41ec807280ef00fc01280b10d5a1aac3588931063e14bc357892f0d4216342c3857f06fa0ddc1b485fd098601e407a816510d203e449685190a2a195421e86830e961ad438b846b0136027403b40798d561abc358892f09861ab449885fd007e0094058831f0a5e05bc01186a10b2216342c3837d06ee0d743e580ef0136048c36b86db0d6a1ae438b874f08da1a1c1c083f500e60e9c1ee8996807f009405886ad0d561ac4498831f0a5e1abc497858d06fa0ddc01f80f500f2003c062892306ba1f2c0a980ee86bb130c0b782bd013a0b6606f86e70245054e35586af0d6224bc062892309861ab449885fd00f200fc07a831f0a5e05bc08b86a10136048c05786d5003e1acc439873b0576191a062c079007e1ac435580c5125a143401280230b2216342c381530922123c1fe83a682a702c435886ab0b1a15fc1be837706d200040b484b510d2249c05a87cb01de1aec246887080f31ac4355803f004a0314496850d02a61ac4355807912460b6435886ab007e03d41ae86af125e0dec1b4837106ee00940588ec70f960af426580c5125a143428886ad12620c7c297816f0d4216342bf80d502461b54359873b0c8e19142fd86170bf212dc125870880f31aac35786b1125e0dec1b4837106ee00940588ec70f960af426586ad12621a842fe8079097f1acc3c9435d8d561ac41bd836906e20ddc01280b11d8e1f2c01f80c5125a14342c6857f096a12fc49380b510d10b6635586b10b220dec1be802301321e9c2c6893f00663b0c17241538d561ac41bd836906e20ddc0588ec70f9616441be802301321e9c2c6857f1206004c4ab84b510da254a062c02501621aac358857f06fa0da406285470a9624740a98868818b138c01f81170226138c01280b10d621aac2c6837d06ee031416c835d01de1f2c124824d005602dc49386af0d5616342bf863909750d76271803f022e043c07a83b9004a1ab435586b112620c7c297816f0136048c36986bd0e3613bc21e835d0b3612fe2bf80b106d20df40b486b10d5e1aac2c6872f00121f2c25a86370e490d762bf802501620da41be803f022e043c0b4806b07a50b6601f80250162045c2bf837d06e20da41858ea7021e054e0358168818b138c01f80f50772009405886ad0d561ac4498831f0a5e05bc2c6857f06fa0ddc1b48655060a171c278866d0e3617b42f986bd055e12dc369802b124e048c05b809b00ef03bc3e5403f8772009405886b10d5a1aac2bf837d06ee0da40b28869007e24b407c80770f9602cc01580c5147e171c339866d04923bd2062c6ad0d561ac4498837106d2195432d88fb04920c3203bc6ab0d620da42bf80250162)) (q (ReplayFast.packedGroup 6 0x1a3a439c2c30ca521c6145824690db138c435c45310d3115c1c4486788f2114a42bc5a508f60e52426c4f50a021652412c47b08a1208e2f984549027021c02348018866178a3f2c3050e051f3621685e28f970abc0cd47c5821e05dc09885948f7f118422147a98bce054a3d3c4e907811e7e1d88ecc8f27002c647475583be071a339c5ad0ea919c6339859b0ce11e460cf817e8f1f115c22147558b5635023a5c5f50e791d26221874787aa115c1ca47458b423b341c884cd0a721652166c5bf0b760b3439fc4d10ca51bbe3778ef08e7b16842ce473b85a23a1a39cc4e3077d1cce0ef81828e5f08140e2472d81aa02fa394c2f30e511cae21a80968e530bfc1bf472787e20e52392c34f02d11c8e1eb83848e430f5c38fc45f07111c6e13e8f128e2f0cc4347471584060712389c45f08851c3e03a803a80f3179c03c470d85ba0912384c45d08851c1e33c85dd0bad1c162f38e8c8e0704a4089470187b60ef237fc13d02291bee2748446842705c410946f98a4a228a10dc4c504351b5e73d86d68b6313142d8401f8596007a359c6b3001d11ae352846a8deb05bc40046478d4e191a322c6a70c8904960b78124824705bc091412782de049a348c6a30d21020e0b9808281bf05c406f40db82e2036a06ec17101b91a0e35286828d0b1a9434246f18e921c32377c7490df115de39485768ddb1c8c2bb46eb8e4215da374c71f0aed0d7e381835e810305cc04046db8b8e1b6a293c5590a4d03c635580f08a9f1ab42a7455182f6154203fc17300fd1b8626a8ec28dab0b1478446c5858a3afa04cc17b0131024e0bd8092812305ec048409782f6025a09bc177026d02560bd8094826b05dc09a413982ee04e20b4c17502d105960ba81648bc71ac42f140f382f203ca077c17901dd1a3e356868e8d3f1aac34f46538d5e194a0b3c17502cd1a76355869c8d371aac34d468d8d5a1a32345c6ad0d151a263568688887705ec21d41a383460d7c37f86bb8e7e1b82350c35f0aee3b6c38244b78df60d7a20ac35f0e0e1c12207c4150afa103a0b6c6af096e1aac0b685ef0c721ac436486a10b2e065c2de46a1896e1b240a7870b02aa1afa30ec57f0b22104c57e89c10d6e1872144c28914d517163aa86f082db1abc355858d0afe05b42e486a1096e17b431b8639096a0aa436a44b78dce2b0a0d9c3eb040105b656186af0d5616342bf816d0b3612dc0d9816d0b961b120d9c57f02da1abc2cd86ab0b1a06cc25bc6370c72034425a41b3801201440b685cb096d05b62c8857f0dce1b24004841302da0f3c005870b0c461ac435786ab0b1a15fc1bd837706e20da425a86370c7a16642de81b30b8a3b641f5820103a505b637386c90d760aa4385816d0c461afa35dc5870afe144c3648009160216342bf84b50b22104c56b89c10d721aea373c5ab15f91b162c3857f0a2616342598afd0d8a2702340c5af14d512de2c3857f0a262c045738ad709ce1a0425b46e38c720aa439546c99cda29aa311c6af0d5616342bf86c88c3b188c35786ab0c391a0600389c086bb1ab4355835c8cd319a434386ad0d561a02144caa105122bf236fc07500b91b7627183d08db71ab435585110bda19b236bc6af0d5616342bf837706d20aac25a863c8dab1abc355837706d218e431b80d105551b262f88e6f0c711a8635686ab0bea1b2230dce71151900ae1b48377055a1abc2c6857f0d4212ec01588b90c3622f2311c6af0d56188c43d802a8c47186c31188c68da714341e946cf8d5a1aac285866c8c3b187448b46c38d862bf235bc6b715851b2e535820515191b26181866e851b29841468a028d8b15fc2c8805108262c045618ad70d861aee20086ba8d872b0c24f8ae68d6f100456b44b795ce2bf4535858d0afe0ddc1b482b1096e1adc50646bd8d621ab4007892b0cb223ba35dc6ad0d56245448b865712211ae657384a114191ade14684a311991ad657e84a514191876462861d12251ace35886af124a187446746a18d4227ec376828b14b51a863768289051a27fa343c65d0cb600fa340c6691236196448c46698d5a1aac47388eb0cae23a2319c5910772161c1fc8633111d190e4ca81e115e518ce4ca83db15e5187e44086591139183651a82e3160118163c7879900b21de22f0c5e10efe01643c845e180aa015c41a45df827e017a2d8c16f013a0ae406f45718c0a18342ce4551846a0252078c55b0d3d007e00f80f0887710ec11e80968a9f0ccc346452788523bb2278c4310a661652277c6a90bbd131e35682c90c12194a09dc177027512fe2f8845488d70c7c34244238b42108a20fc5790afa0fe21fac4cf0abe10ac2ca43e38b1215e41a4872c874f05cc019852d024d0df62f4847f08a5084e15e84cb0aee1e7c06d403f807e084c35886af0b2216341bd8377000200241db86f50b850d762f6866e807f00fc35586ad06fa0ddc10980070b1a000407887cd00120d741d385af13f603544a443a7940603544a9435d93ae16bc4f1403f86ee084c00080090b421ac4357837b01360d7401f85bc86bb1aac356837d06ee084c003858d000203c43e680090d5e24cc2bf8369055623741ae80b712521a0425a435d89960af40b886a101b627fc4fd86cf05121c9c3a0864485770aec0d2433d87d6012210dc09d0a52086a172c2ab0be218da109c6ad0d56) (ReplayFast.packedGroup 6 0x2bf2013c07d001e171c0138eb2807f0f5436e402b892e0e72007c16d00562c04355837b06e20da4127800f007e076c2f285eb06162bcc5468afd1542174416f85ad06ee22220edc24f007e2c040ed8af2849f0dc41b4816d0056093c2f8830b0bca0a2421e8b01004e1ac435786ab15e62a3457d8aa10cf60b7c2de83c5055a125c31e8ac30d7216bc1548a6a878b1ab457d807d004e115c22e8ab31d021b143218886855b110c144424f95fa18641568afd15e605b401586af06f60dc41b4824f15f617ac18586b5110a16b41bbc1f90e1629aa127c2ad15fa2bcc144843d160200ac35786ad0bf619ec2fc88fd049e0dda156cb0115fa05b454686af0d5a196416f8aa10c320ab41bbc62111b10ab6125802a851300ac57385e915f62bcc0b6802b15ce2a3458085f715420b7c33d837106d205b40158ae70bee0c2c2f786ad06ee0f1438582ad051222fa1e2c37106d205b40158ae70bee0c2c54686ad06f607e4738888683b719ec57d41978d9e21920a7c0f9102100ae03e80271d562bcc580802703b61674015867b15f6098430d8402805700ac01381db0b3a0dec1b8819703f2186c1e2807d1602053c1e684e30cbd053e3568893004e161c1b8857f0f1a012c4ca83dd00662acc3fa8395027611f4311814e8aff16442bf858d80ca104a0cbc70b0d9100ae01381db0b3a2a3458086b10d5e0dec1b8802b0ba60b4403e80270b3a18341288b010d0e1ab42c6861b0386062c0cb8e8911620f1c43c458d807e01f458086ad0b1a161c30f850d15ce100c130825f15f6124c4f784611131100e0c18a5080571a1c03e86ab06f60dc433d865915f6003c01582610ded076e013859d16020dc41b4830b03b6009c35886af06f62a8454682df0806174c441440380fa2c042018a8d15420b7c1b883690616076c35585cf0baa222443f8657078e22022eac6af004e1ac41bd83710ba73c740fc4403951a2c0455082df06e20da418581db0d5a0dec44381f90d5a2c0416f88870d62009c3578f1c878b0f542ed41db80fa1ac4356871d0c362a8454682df03b6175447c85d3078a0f1c33488f30a8e1c2c35686b111f2106403e83b91d12229c36588c70805175603e86b10ba2175400788e10cae0f1c35e471d804e167237bc1f90ba20f1c44f461b80fa172c30d46e787d6108a36bc5f708a91afe0f081c48d6f154c1a1871c8d6b1ac435786ad11fa174447b46b38be63ab2319c5ed1d591876287810e8bfb17f43f642e58fa220cc07d882a8563172418381d4824f14bc093407381ae1a82015c02b00e501f603e86be851b0a1c121407d8d9207041b8837b00fa1c2c0fc407d804e1b24005807d0d621abc355858d0afe16f40cb828d1dce12ea146c6af0d5618f430e407d80fa1abc355858d0afe002400380010d6e1ad414684bb096a1b5c2f7863904be09f4319428d85ca2bf42d5837706d20b9415886b30d5a2afc14685d111a11ade01386f68d6b0024003849705ca1ad4561407d80fa002436446338c6616bc50189530e5a278a319c37b06ee0dc41b489fb12921cb475b407d8b2215fc2068ad713821adc03e86331212012a371c5c9121d0b9635786ab06ee0da4172863c8d9f23cc07b88208d8704dc02745fd81f220b2013c02715ae009c2c885870b42167c2d183f315e605b41b8837b03f21abc3568afb14a22acc54683d703be224c44885fd07111a062748444896711741c340d182520132013cac3004e166437380d10d01053e356858d0afe12cc361889a81a31abc355858d0afe1b8a015c00f0b9e00fa013c16d0b2e009c0f486cf0055009e06880270b2e1b3c2cc858d0afe0f0c3c1845510ea12ec0358ac302da0dc41b481150616053c34048758b223c1406847838b2e1b3c0b6802b8056183454640d181a21afe0b68a8c81a300ac2cb86cf0da61832015caf302da2a342d1875514a1009e35f802700062acc5618af30b2216341db895d074a24041c240278b2e1b3c01586d302da03441b4837102da0c3c01380070b22000c0b6857f06f60dc41b48167042e025c3c185a303f11e0e41588750f06014c4e046bf805605b42d485a50d7e034600380d08c270fac1e7402b8c2612bc01545d38ba6174447146138b321abc3558637005716440158f0481a3165c367836906e21b4c1878f110b3216442c6858706f6000c06883cf012e11441c6861307fa1254056825f03f2011a015c5970d9e16640b6858d0afe0ddc1b883690012001c15884bb08aa14341878f11004e00ac57e49018d621ab42e985d51201245e0f8818a912b05bc18d80371129245622b86008db716ac561435d86e20da41ae86db06111b3e2f986ce82ff06740bf49139e4e1ba2488c4e7088d243e18381d6921b0f0c289490b8602075a484c3d50779241e2d78a5682730cac09c49058a621462481c2310bc523fe2f9850f08a523ee0c588f583b2071a475c4a3088523a613e824291cf138c08b811291cb125c22b845091bb115c30148db8b46167246bc50f1045233e194822b06fd232e4c6898b06fd23265168a2b06fd231e45484ee9187117430148bd846e178a45cc67f0a461a8245bc4e3088922d621a8550915711a4450403b83c200ea452c3d50729228e1cf8ecc91430f5c1c4489d9bf621ae1eb873910d519be33a866f06a203c243ec6770cda0c9c347487b865a)))) (q (q (q (ReplayFast.packedGroup 6 0xdbc346868f0bce17ec0ba87dd067205ec3b9816b0b260de42cf86470bc61d0c40e8229082a0c543f986350cee17242e946358b020d9c33081550d3d0a3e0ba81770fba0ce40bd87730c3e164c18c828f103e0af4265867d0c6a19e433884cb057a1a942c0816b06ce10543a186450c2e1a7a33ec17702ea065c2c0836715f21bcc34d802502ea05dc3ee85530d4a05ec3b9816b0f5e20741148427082a1a843a1867d0c8d1ebe2c983790bc51bce352817702f61dcc0b585930c2e19143a184150c6b088411487f3117a207225fc5f104a218d425f428f8cf2187c1478671032e05dc0bd877302ea1f7431289690026004440b85b90fd118960008003139204fc50a428f8b020d9c34f83190d4a19e40ba81770fba0ce40bd87730c3e065c0b5859306f205e430b86250c5a18ac3ff80d301660ad450a86750bc6172440e89fd04520b7425b86f3051d065e2c083670caa1a740cb475382f605d43bb8229108d1cde0ba8177109203e4407414f82ea05dc0a7469382ea05dc0bc87af01f21ed232ec07f0232036a32bc0f70a5e219230fc17502ee05e43dd80f70f65186635382bd09961d4a0cbc58906de1954346817b02ea05dc2c98025032e195c3ca8619044208a430f88bd11dd18660bb880b0b120dbc32a868d11e614bc18f8175108a154c1a181790f8205ec3ca86a302d6197420a87590d261cdc477861911e216cc46f842509921a8239bc16b082a1cdc0bd83df0f2919760ba88450aa605e43e0817b0f2a1a8c0b582b9057a21bc47885b511de109c2dc84ef11be1cd42648710832f05d40bb865d0cb2065a32bc17502ee195c0a7c14f109528461158200941b14dc09b4a098a6e1832079c2c7015613640794a058b960f3a501c045105527fe11a809893f7120424381da93f30f4421483d293ef14cc1fc49f186021b2a4f7c6d30a1a27ae2cd845493c70844106816c93bf0afc12849d787d60f324eac183048a076416881d49047171c43e4623885217cc1bf85f31046188c22949d188de3b324e6c45f088912a623984a9089d272e17c829d04a122fe2e5836105fa22fc44c49c5835a16fa4e0c5930b120fcc4ae49bd860e04324dbc5a1072126be2d789a3801229a24d0c2d10489206e0bd817506f20d9c40d8070933b128c22349978b5e16ac53649958942111a496c96b001224b24c8c9b90a1a26924c6c2d1021925fe33d897788d2180a4b9cac112db16bc534496786ea0dbc1bc8367119614344ba496382f605dc023495d82f605dc02449598012190a4abc5af144924b6496897c920f241c53c49539372002453285af15750f0e0bd817502ee01c41e1804892930dd41b7837906ce232c22f8984928b289449fc5ab147524ee0a5807a92670c7c34149318b3e19242e0492f83b2060a496c5af130d12f6275844683ff043429b813a83f707ec1b681fe897310041de43df8452109c27740dd857a132c06e83df010112b625e857b0971059e2b4816882c717dc497825102c60d240b384ad125924be2fb834f019e059c496c55d08a924ae2758444925314dc28b492783ea07dc0b6492586a2158431a869e9247171c76249218942110a48fc457015d24760d680050876024c21c85be923706b4002818b087607d42df8439012d24662198902922707c40ea490f8d161a3c2bc85350d3e19da484cbf7120337642008dce91fb14d434648f986a21a72471c1eb11c523de0ea81d703de07ac107816c91c707bc0d681cb033623861a282bf02d90fee2d183fa909b07c442648d98b4618ca468c5a7018921360e981d507ea2132467c45d0711231e0f883fc917f172c1aa834b03ad229e26d84d70355227e2e5834d068a075a44cc6710cee179c34748938b52172c3f5818b03aa0c8443a4327864e0752448c5cb110b22141e748898aae076c26784cd0355221e13c855f035613340ed48858b52079c1e8839109aa1564298842b03b51bde2ab86f6909b245c3e3884c910719ec301487f92261a0a426c321109921e6183811290eb172c36581d3068e2136116816c9057150409d47f58a7a04ea3f5c2c503151f1e16289168f8b133425d47b98a72076a3c2c32903150fee0d6818a87ef0fec2c283f68f070cac747476b874a0e123b1c5650d3d005e06a80168e8b139c1e047298ab2157c22a471d8a16208a385c1d70646074a37bc4cf05110bc617881d48dbb075c36481d2819f0d3c06786db8ac605a2365c5cb03a91b26119832302d91af623483868d7306b42e046b5943204644ea46b182ea05dc180810c8d5f123c13784908d5b002454c85af14b11aae0bb8179015d1a1e0bd817502f21f1c3b180550f7119a62fb84508c872ae42d78a628c471334310c55f03b5186e1a4855d02160592306c32f026d175604c8595845e074a2c8c5c707a1161e25785ef08a115fe2bf8033006e1e122bfc7eb006a1daa278c7a90d1d100e28583d087eb074c1a381d4878b16142c18579001212ec25a85ef06fe0dec29b853d08a50dfe299853908a50dee0268049046a025a1bbc47906e302bc1638eae86d331f422e8c76801f003c467435d801e1d12189c00f0f890c46007884c855b003c3944289801e13c213cc00f07e909de0078eee849f003c77c41db801e16520b6c00f06fd01f618883610625009e13c836b04ed003e36d807d001e171c0b6802706ba) (ReplayFast.packedGroup 6 0x1fe34f869d0c6201fc2e386750b3a183c347407f8b02164c205407781b605d4009807b02ee027403b807f0a8a1524421831d0049036e0ba8013032e05dc1b785890d461a9449e802508da212a03bc175002601ec34984c50992210441d80770b661d4c0ba8847013a05ec3bb85b9104e004404182410e6a13ba036c06d043101de0ba817b0eee05dc3e985930b1200bc0198077107902760ba817b0eee109c21288470b6620ea03fc07b02ea05dc00987d30a4a05ec3bb869302d61c4437485770e9e1b9474c81510da201fc42385b50b66209c41d822505721a9a03fc07b02ea05dc00987d30a4a05ec3bb8693032e0dbc2c485dd045201fc2fd868f029e11ac2e785d1107a0b9404e884102ea05dc3e9831f02f61ddc1ba836f01b600bc09380830136004413d8185104d036e1b785930b120de410083fd0b4606141c585be813b05d40bd877702ee1f4c1b78379013a1bd4017820102fa061441380110572069203fc17502ee1f4c1b785891266131c425401380f60dbc2c480130d1e01fc304873680ff05dc03d80f90f5e152c0ba80db004a1a8c2c4836f00261a3c2fd868d1132171c34982bd0996165c320817b02ee1da4406842702d6164c2c485bb0c8e1d0438885210a3e20144598806802705ec0bb807b01f21da43d7880d084e08a40ba80db004a1a8c03f854b0d26065c0b5814f0ce2148c57c80130e6e0af426586a10e2219fc3a08646802705ec0bb87690c4a25a40098011100616e43f340db82ee01ec07c859306f2036c2f1880c81b701fc03d80f90b0205dc1b3869f0d3a185c06e873701ee148c408866101b503de03d869302f605dc07c8769084e152c0b5861881bb16041b3869f02f605dc07c8769084e08a4354854b0d2605d40b5836f0b1205e419b831d0ffa034c40480b3056a281c26086490d1e283c45c814e81b705dc1b785890a46147c40888070ae21a3a03fc17b02ee01ec07c87690d2605d41ad8343028a05041a0833f004a1fdc3fe87af066e203439b842701ba00440c987e680f703dc2c9837900f6178c477407b82f203dc3e0807b11e2132c15e814b02ee202c0bd879502ea21140b5836f0b120de4114842702921b3c346868f0bce036c03f831b0236047c44088c10c1e004443781851d5a07e206dc175108a05dc1a18635004901fe0a3842704521a841af811d0242090441c807f027e036a0a3c229028d052611484cb057a0c7c10981478292051c0a1835f048220e432e4213863e14bc213822909960af43508577028a05040a8807f0232084a03dc14b01ee05e43e08177101605ec3ca8175108a065c2c7837502d60dbc2c4833900f60ae415a886f117616d419b88ef004a109c2a9828f0d1e194c2dc86cf0c2e237c29784c90d6d0a3e0bc87c102ee202c0ba884502d617ec305860911da1b3c29484c510fd052e07b8175108a065c0bb836f0b121a8c352893d004a1b3c33084f080f703dc19d8339029605e43e08177101605ec3ca8175108a065c0b5836f0b120de41af8ef100f6090441c82bb1e4e1aec46f82e710de00442d888ed051e1a3c36785b30a5e11ac0d288ef02fa109c2e88083110200bc10042e781ee0cec19c814b05cd0cee0ba884502ee0d0c19f8025066e22ea19cc17701ee202c0ba884506de162418f84c70d9d0b9e0bc87c102ee202c0bd879502d60d7c15d85b911bd0aee41c824109921a9a147c5fb0c0e1b3c2978682829705ec3ca8225045221bc2da88ee81ef065c0bd817502d605dc30f828f01ee0c5c3bf814b0ade15d42b984c509821324265885d10be213c43182bb063a00941738339082a089411488290b6e218219cc175057216e441442e78b1e0dd40ba87590ea21a4430b86530bf6181c173431d8b020d9c315869e857705d40bb8335067620dc19b8024829705d414780f702f61dfc18b861f06ea05ac0bb836f029620a4008822505720ce401287af10c21aa42138359066a20dc19b8863063a2304041809b0d823b5c35d8647057617ec0be827a863b0ae4112801102ea05dc1b78379005e00c408c82e501be0804366817d063a0aea1acc2b9044a00441af85d304821a6a19cc61f057205ec0ba80f70efe0894008831702d6164c1bc86a30676174c1af81190482020c2138338829705d414780f702f61dfc30f819702d605dc1b785890cfa052c1ac82b5057a20dc43185b510c2109c19b8025074e185c317885f0a9a1a443ab87110cae131e304868e874f05d407b817b0efe0c5c2c784c710e6195c43285fb0d061d3429583de866f16041b3862d0d3d052e14780f702ea05dc0a58337066a0cec41a8837004a064e0c986f30b020de41b383a68de70dbc2c4868d08db18d434743a78d3e1a7410a85ed0b9219d20a5c28f01ee05ec0ba877f0b260de40a5822906710b9e341886482970a3c07b81750c3e05ec3bf816b0cfa0c5c03d814b06be0904353884f0b6e21840a684b71d46105438c875106de1624173868f0bf6184442e8529013a0e9c1c2846c85cf0a3c18b80f7032e05d40bb836f06f2195c432846b0d0617442fd82e50d8a061411f81f903820b9a353c013084a037c34dc119010519f60ba86a90d4e21842da88628673178c430428f82ee0dbc2c4828f10421a3c30483388ba70044112893b01bd0ce60bb828f1042187c40f82bd099605dc40f86a70b12)) (q (ReplayFast.packedGroup 6 0x10cc432486f8b82219611d85e290c716ac6dd484989422124223486189d6265242ec5e50c92185242dc45d1c61213e6498e85181d19ce3398d43109b16b4719484b8be23aaa424c4e91c95211e2758e1e908b336c3408e1c90870e241ea87fd8ffa1112420c239012d20fe17087b2907b128c1458447018203f4438483b8b8e1c1241cc515002520de16f87b2817302e422348358fd6147413a482987b20efa413c2df1d0d0c761b3858906de0c3418e482589d2352a40fc5610d3920762d68e48902f16b46da4811848a090c1708c75050e34ba407c3e10489203609f80c0901713ac404c2e11d091f0627187c0900f14e429e837a900b139c1df4803861a004a3ffc3d507991ff627181968fef171c6f8413182620dea3f9c5e50c9218da3f4c5c903ad1f9e27683be8fc705b44f182fb03a11f862e38eb28fbf1e1413a47dd8b921c123edc84d03e2258a3eccd4b0b9234923e9c5c71d051f3e1ff83d514091f061ea81968f770c8413a47b585ba1ece14382468f5f15f41f947ab88d239e23d1c1df03891e562cf8c1a810b0214310478b8b3e38aa3bfc36503f114b60ec8714820b14441e840dd8a5a037205cc1050172091a3bbc2e11b251dce2cf8e1a8ed3167c6c7476387ba1d660f1870e8eaf11a41c44165869205923a9c59f1c8d1d4620083c08e9f16bc69446a18b421a823a0c57b02d11cde20085de82e305bc0b8809e8e57168c39547318b3e355a395c59f1a291c662cf8c9c8deb167c721454b8a960e12379c1e1038d1bc60ee81828ddb167c72a46eb88ba2482374c3dd07111b960f18182865f0cbc0ea46d187ba0e12367c45f08ba3142366c03f088d0f161e283888d83118449046bd9a52078c5c646bb93f20ff235cc45f074d088e1118e968d6f16bc65546a987aa21a2353c51107a51a8e2d78cf48d43167c705469b9b0a333c16e8dc68aef19ec46140df8aee02f406086d101bd0ad616f81c681bf0ad406f46938b5e34ea348c5a11a091a0e24186828d0b16ac6014683875e0e3a33fc3a50d7919f625086fa8ccf0e94259465f874a117c1c3465d88d2395232bc30303a9191e22e86808c6b118422246318af21614205462b894612f2312c29f0c75110627484408923133424846238af2160c25a4621808e012c2a081368c3f07b40ea4619825202ba307c48f0d5518362c2853906f518262cc859705ea09441a681d68c0f011c395804c8bab0ca40fc45d384e60cac05745d1858e134c75745b786423c5a28ec32b065214742db45cf8e6630622dbc36d06560ca404b80468b6b133424a45b387a20f3c2ac85168b630a7c0cd457586520c843654573886a0fca2b8c67b0cbd15be18081d48aa70d34007454f85ba071a2a6c3d70ed5152e1cb83bc8a930f5c19f454585ba1d52297c58b097514962c5852387e60dea28fc3550c7114760268435008d0c7e1f3831e8a37183402544f187a627e431044ef8af215ec24a44cb8b0a162c24a44c588a2131422a42bd800a0af2264c35302d1131e1178096898b14c424a42318462085a260cc250b563042236c24317ed11ae2be8518884b0b7c12244218b56307a201c3d507110fe64e385ab13650f860ec82d10d950f161ea88b707a10e9e2218399070d0d6e31b88f90c750d662d78c0a868714c429c83d08683142c109862307a50cfe27483be86770b7c3aa4339892e09f4320863a866f07541fa830c828f07cc0a3431f87da076a18ec517002505ce170824481bb05cc06e43198a5a2252178c91b12390486214812085cf17a4412421d843a13ba172c9ff0ba90af600583c4857714bc49941878b4a061a147c3ad13a109062f789ca844b168c35c42138b8e100a0d2c3010229007e0bc801e832f172c1e8411d869604720c9c32f1405059e1ab816682a3172c0eb414f8b520e420a5c5430a9d0526196868a828f1724178414584a2049e190827a824316142c5842b07220e3c2d28492823f14742bc851a823b199c08dc55b0d3903e62c080f78b26104a06ec42100661ba437883e081b719d433885ed0ec502760bd81770f1600cc3f9408382f605d442d87a300a622ba03fc59f0c9216ea03dc005143101de2cf86490b7900962e48078802705dc0ba81111466065c1b7858900ee1a3c03f817700f6004c07e817501f616241b7868f0fc60c64291802502f61d943d787df084e08a435481790f56065c2c0816b0b260de41b3869f0d3a02742f686750dd21bb42e385c91e4e1cc434285cf0ba21f5417283f903f200bc0c2808300221f3a04ec17702ea05e43d584c109961f6c18e87e080ff19c457f4077804a05dc03d801301fa05ec0ba80fb0eca1ebc3ef84270d5205e43d5819702d617ec03b87e30a460c64341874f0e22131426587d90c161f8203bc5fb004a05dc03d801301fa05ec0ba80fb0eca1ebc3ef84270d5205e43d5816b0c1218443f087d9057a132c28f86eb1dae191a012c07b002603f40bb817501f616041b7858906ce15142a485470fb6009403f87d6802705ec0ba859306f2004c3bb8077084e178c42340778b260de42f1807b0d2601dc39b84cb02d605d40bb80130fa6149406d809d004a1524388873502f61ddc1ef8846813b01ec34980770e6e05d40bb80130fa614942c0816b06ce027434f86170c31027603d8175002615142a38843107e16041b7858906ce) (ReplayFast.packedGroup 6 0x407c83d286272afc1258381138218a40ec83d50b1e05d40bb836f0b120d9c1e1831314ca004c522861d061228e41308494948b004c2c7858102ea0dbc2c98367148929960ec8a650bee06242ce4a6587022704285850d09c60dd41b7837906ce29945418a5714e6286c54982e10b5a15c454888d1151d2996532854f056a28f2532ca1f00462a9a189c3d503b22afc1c089c10c52092c1e1817702f2097c05783130312112c2ce43c387020f0c4f6c9ed15662b0c532872f13712b0e38f837506de0de41b3899f0e5e3ada559c37506de0de41b38a810e3e276a4f6c58f02ee16240bc80af12b709bc24743c3870227041bc8367042a0f0c189825f15ca2b044ad865f13d9092e004824b06f20d9c10b424b957e0e044e086290b46092a314c58f0b0205d41b7859306ce0f1c2e38ab28497164c1c0858f157e00141db837506ce06b4112859d0336002c314824b055d2afe1b7837903f12ad627182d100250c4e2c7858102ea0dbc2c9836700260c4c1844ab380262916189830e948329042d78a44955f102c0384aa9897226fa552c4830912076a148c2910c892a861a5830e953f14e42494a958b421702546c3d9071128562fb8349142929862d181b714c116de14f85b6950b1b5c51c84cd0abe12ea47ec3a5073914ee345868f09ea14ec51c469f8976131223bc68b11fa11dc34640f18d3e03c42b086d689b3134c26c845081df136407748d38b46234a423ca8519a2211c70a4a8594ea389c2768cd294eb13a42738cdc94df16a40c54a6b800605a22a1c5430d1d29a60f881d094cf07ac0dac1b50315298611a818a94b7092451c80ad02252966195813a8caf0cac3fa447788ee27f22a9c2bf0cae154c7504a518b420ea42df4a4d835e066a077c0ab01dd28fe2e582f5041e075a2dac5b5147120964128d53196213b46a24825904a13ac2738cae904b209465a4a398bee114a4e8c34313a128d62e581d2946319ec2ff4a2d8b0e12bc150800301e6034a514c5f1053e18fa197c32f021928867798516943b043450ac34f04a1281e0d38a06942714f409b4a0783d6281c2cb818a941f0c040e84a0783d6082c0e94a038bd211442d2893a93fb17a422942318c9217940048199032a18e403b835504610196024842f00ca0dea051c0d50145274626684f092d314c4266855703b524ee49d839292c30d24185495f86160d24087493d8dee0fa413c83d292770e5437b84528f730e4c1c884cd0f7124ce1f58390923b13ac742491b83be2e6a422c22b1089029e2cf80a69207187c10c48f983ba1cba478c45d078923be035811491db04a430348df886e240a1a0c5c706810bc62d182f0910316bc426485d8b3e217232bc5c90cad087620c821c908b04541a98218833f067c0c0481180022d523ecc12902191c1616382728d9b16b45d844e589c6045222dc5110e0511661fe83cc87431174495435b89c63a1211dc437117903f620087a681bf16ac5a240b9817220f433e80df01fa08ec3868d9c8477037c05c823b10b620f4250844709d639a211dc0df01721c1441e84a11242111c22e84e309d62dbc73583a50b8e116c1c240fd81be02e433e883d01fa08ec726859f0cfa20f4250844709d63b04728423b8dd602e207ec0df017220f407e84a10476216c0028447074213ac1d28b708477037c05c883d0e0a128449083a108ba0e945b740df817208ec06f867d048a0b746cc423b8476167c05c80df06b618cc424435b90c202e211dc0df017208ec375867d0ea508ee06f80b90cfa03f43758009182a202c3198e4e81bf03f405c80df0476168c0d689230dd60d6c3248077044a10dc45e818a86b71c344308db88477037c05c823b0b3e1c14375845906b62cc222cc4a1074a116222dc3d5073a0ffc1e544598b2e1b341c2435b968615145b3423b81fa02e4058843d0702248c382835b0bca08ec1cf838708ae2174196868d0b0616141db435b8dd600241ad880b1ccd0d6e1ad8c2281bf03f42e5815501721c1400484a101be0e941d040df9086116422d845f118212844b0895f163604fc22383a109ca037a382c00501fb03f405c85af094220f433e8d490fb234b4490844708ba13ac6b08d630b8e35642a2870519ed1f6607e80b90cfa16bc41e8d49094223042e584bd1102358a07ec0b90cfa03f43ec88110e1a3492408c7d910222112427c437099e0eda408c59f124620423ecc8450bca167c75581c1017203f433e84a1088e13ac3ec815481fb0a1c250844701fa1eca422c0b90dd616bc6ad43a1888e1f041c240df8742037a19cc59f1d8102e641e833901721c346c84339907a0ce405c80b1108a38dc2cf8ec11c76002427582e1109d211605c80f508ba2114460c45d1085216e2e387a88ce7168c3ed43398ce602e605c88bb0bda0ce432486fb092e23a431d40b991760ce427480b90d020b7422e85491b1e1e2c319477384061fa219cc8bb10b617b446083390ee5230645d885b0c661c346c3433988ba180422183390485216e2e387a910b6171c1e248bb82e638d2408c0b10e1a20421adc2e109d602e211dc64900fe170411d85e30afa162c25a835a917316ac6b948b7893e110a459c5af1a3d22be2d58d9c913317243ed41058b8e0412353c5c70d4d22562e385c91b3103f607e80c0910316ac2d787a91ac121fe2d68e1c90e7))) (q (q (ReplayFast.packedGroup 6 0x1ec02e806d144e28f41ec83bf09ce15fc515406d813a03e402e806d00f6223c0ba80090b02162428c8a0b02f2190c42a857f0fce2bbc27487c290ab0174036807b013a03e44ac888e8f87111c42a80b50f85190e1ec8642911f282c44783d9144e26d409f80ff023200dc4f2825f0306291a447c37506de0de41b3888f118a289c51e88051191231646289579416255c565882d15dd255e5058e85123a13a456f48c5936a0cfc4dc488f8b02162428c857e905b13b474240f980ba03e404e88c50d6229f403d83d90afe138c07c809d00ba1ac453e882900f515fe4348a38813b03e402e809d0d622a2204ec629013903de502881a813b03e404e8a1b0b0203dc502409d81f201b4505836f06ce027418789ab06b6004a04eca0b00f601b402e819709c63a144d98e7f133e097c4d385af13520014497857e80f703e4036805d14ee1ac44ae8985013a065c27186b100f502765118ab70b0205ec0ba8589155a14642768013132e0f041df810307fe00dc03881cb013901ee03d8996903305ec0ba81c904060f041ff80708fa3139c4ce477582f605d40bb882d0fa200cc3ba479982f605dc3cc888f006220620ccc17702f21eb401987bc81f301b40e482030c52066403680f9137e23d402a46ad95762804512457f9366163c2c983b712820e942bf40f98c5203e21e9c96f04be25e20ccc06d02f605dc4c988f5009d01b602e82d106263c5c0ba8177021a01b44ae825f03321ab41e9829f12e2255c4a249719302060c0f18a8287a705d40bb82d1021a01b40cc83d3123d255e17186f113351ab65218a5305c6285a0ccc05d04be16042c4801302ea05dc08685190d9607640cc8183148106662c08589002605d40bb8313021a066428c406d8b021624168801302ea05dc02e8313021a14641bc83670d5a28140a8806d033305440cc8f168d5b05dc0bd804905a201741898f1702ea05dc08686ad123e0a7c4a282d106263c5c14f801309c6282c4ab82e313ea266c08c8101001227224abc37506de0de41b389db12ae2602080c13f0201255e3cb858f0b0212ec33484571cf1247e52a8a1905c629c2356c2d102ea05dc08686ad0b5e2b22356ca8905c6255a189c0130b0205d40bb8589062501760ba817700ba263402e89710d5a28041228a9a90871ecc53146ad94ae01743568aa909c6268c1228843139a2772421c8c702ee05e448f88429347091454e497180ba25c4356894707ae25744c7497180ba1ab41ec894795860efa356c05d14162a5c3568a5d14da0b443d946ad801226c43568aad00ba2aac2008aa91013138c1e040838b02162421e84e70a26020a356ca57140a03e403dc00912e101761b3836f061a295c2c08589002614640a88203140a0ffc505805d143e177c356405d86ce0dbc1868a570b0216240098519140a017403d895d133501ee00984e30c5225745058975101225aa02ec36706de0c342c08589002614640a8820307fe268c31489a500ba01d44a3807b06f20d9c0c682189347282c10183ff0bbe268c17089c900120f4c53849a394161ecc4d180f894af0dbc1b3830b02ea05dc0868a7314160dbc1b3830b0026138c1ba83791526295a539c36f06ce0c2c00984e314162a9c5398a6d143e0b8c74286ad8d5a26b2549cad70489295e5498a1b05c23a143d989ab0012295a571c1dd0a9d2b6e0f0854e95af0b7416f8a3c959f1e042224a0b8f2e282a55fcabf12b92b160bb8179123d1e7633d879c8fe300d43f84ac389c62aa255fc24b12c529b60ba8177021928062868aa893db0e7c0d549978f2e288c4d88e85140125b60048996911717d4181825090ef27b4536483986063c5a3fcc1dd038d1e6e51289e10232261a3b8c4e3088d18163b88789006e1e6a02ac17b02ea05dc02a8605107221dc01887f89073014c02b8850902b0cf441c479792da2b022bfc17b02ee15fc40a87970062222a559c9c1009d2aa60ba8177021d2a8e0bb817908fa02ba4b6c00b12d91fee23d87fa8bc30b442b8431d863a18cc49185e0951f16ac57647fb8b4a0e4a3c0c4e3021d183e2c785890c1d0c762c0831c8ecf0f643ab405995b227943ab8aac80ab05ec0ba87fb00aa1d9c01b877500b21e023b3c17b02ea05dc3b380590ec901560ba8177006a015401987d08ff71e1c01987fa8f0f05ec0bb8787006e1db2462c58102ea05dc2c488ad8a26043a42cc4a1094a2bb23d0c5810b2610340bd817506f20d9c10b8a450f411a1e2c08593081a05d45228687118a02cc42c47a190b21e8402988ac94cb06b40cd4a4f8776111a522cac108022b4a4b8c97114b927b61438aa28ff705d40bb87fb00a61f5a4e0c36f06f207f441cc17b02ee01241ea85810b26102c40d8ac115522b4a2f0c58106de16241b38838810705ec0ba85e1010526460df85be92e316bc55548c78b0205d40bb8589021e0434183851290730c2441c41b386de0de40d9417f82f605e41c2839f02fe00b2125c24b0702164c2c488c703b2060c5274907882618a600483d3135e297a1e9c5af15810f0e4c0898312e225d416e8e848497092c1b7837903f90c4e086851684970e040ec83d5157e2704314824b06260f0c1e9838113821434285843d00020d9c1b7837506f2241c4c88a19004629c24c8c9910e5e27224c8c0230e5e26421e9c381000227b21e1c3811382) (ReplayFast.packedGroup 6 0x440bb817b01060cf402a858f0f2e160425d8175158e266402c817f15462164406877d006601d4018885312ca20c40d9825f000a21da07dc05507f1020e02a808312ba0f5431483f900aa03ec56e84b9158d03ee5058a3300b2160402a858f0f2e12ec2d58ab9067e0efc55d84e301f61b5c125408380aa25140088083154601540a186290b5605fe4cc89c713e6046402c41438022020c55186290205020e041845700aa282c0a18ac71576289455c84a30881050e02a8a0b10b2110c547408380aa163c3cb85810976282c1ba83670286004c168817f03ca17d4157862905722164343808283cb079402a858f0f2e160425d814302fe004c1688a0b1d5a0b5c5638abb144a2ae425186fa85af015416b85ab14762bb45488add09d2206216bc0551416216416b89a5137219f44da42d780aa163c3cb858109761e8215cca0b00aa2b1c125c871153105fe2f9844c828701542c787970b0212ec2c48eea820728943cd80591365020e02a8a0b135a271c4d2883d1371015602a808302060044551837506de092c0a1817f04f5050e2cb85f105ce11ec229866b0cc6050c78b417f82060154125808302fe17244e083fb12e5092e02a8011039f17c439e417f8a1628e42c88011071a1f82081ca3315ca01540418103002217c42e3873c8207020c02a85810b12145456985810b26102c00983031036282c00982d109d23a144df408380aa17c4008858106de164c1b381e502060c4c168830f1d163aac0e7817f0822020c4ab89b9136a086e19f87470d01020e51e8a2b144e020c4d2410383ca0dbc1b3810300260c3c02a8013002228e423d897300222a8c1ba836f053e3a2c13d81cf14c9040e02a81e50be216041b7858906ce1464081829f1d563c62081c01103ca16042c485191546086c56085af002205dc0bd85810b12146419e84e3143225f435a891f0205086e425805483cb168400840558022168402a40f7877e2ae202ac58106de16241b3831d0bde0154755863303c90156008831d0bde16740bd817706de0de41b383090026086c19e83c7079207f407b8217132601544d289ab13762b6c4d6421b9382258c008831d06de0d9c18480130b2627dc551837510ae09d20f2c519100505fe2c0817b02ea164c55741438c5e1852008c0111562092c2c9858912c60ff204fc0d5013d03fe4ca8a0a81bb0774387409d88360174036c033006f00dc3ae405d82f605dc0bc841b0f5a00d43ad401180222ac202cc0ff14150046505836f06f20044017806d013a016409f81fd00e5016602e8059020a28ca04ec05d00b2084c4a98a0b013a1284560409d80b201742e3877107a101b602c85810b26241c502401180ba01640828a0b157e25d40088197140a18a427183ff00da25aa008c92d020a1e5c1ba836f06f20d9c2c884e30a1600441e188cb139a0f4a008c9751302282c09f893507721e5c1ba836f06f20d9c271850b00220f0c0808e85119617d416882d704a209f439981810306203405d82b90386126c24e821b00b603741c4401192ea2604505813f0f2e138c1e18e850bea0b44128827d0302060c05d81c30022016a036ce850bbe0b443b9405980b2050c036805d08c602740a1837502f605d40bb836f06f20d9c4e0804f12de05fc4658949159d05fe0bb805d02ea187204ec14300ba118c4e0809d02f605dc027805d06ea05d41b7837906ce1874086860f05a209bc4bd8755131d050e0a1817f07b20792231c17502ee1874463417f8c5205fa039c0730ee9106e0bb817908361ec20bfc05900ba05fc23389cf08c627944e0864313b1119e02e805902fe119c2bf89c10bfa29f456681e1038a00ec02987748bfb27042fe8a830c870ef41df83ff09c60154009820305a207222fec8a10e421c0422b840111fe2aea2bfc9c11436289c1de83ff145e01540f0871488cf282c02e80590eae17242318a3708ce004c1688303143e21c40aa8a3a88cf1ce4513446382ea05dc4de417f82ea05dc4d289bd136a05fc4d5441b82f605e43de80310ebd05fe1df84e31376004c0f0807b85a2071a02cc05d0afe0164314807b08360f640bf8463133e1d5c3ee89c288c70f64505817502ee04fc3ea811913d215244f385f310d5106e50589e5136a046407fc13f01fe2ad4080417f82fe269c4cf89b51cea26ea0bfca0b02ea05dc09f80730faa1c3c08c894302fe274a0a1c41b07b2050a20dc57f028607961ee8acc82872b141c441418d8a00b2039c17b02ea05dc03987d500621de2039c17b02ea05dc01b80350ec901662bf817502ee270402c807304de050453e8a8314860f640f185fd077d0506137817502ee05041ec882909c613a42fe837d03ba29220a0c6f1148d01ce4e0817700e605044f28acd02320f740f087ec828303d40ba817706de0d9c1ec882909c617f400981dd03c20c241308a4a80e72704505817502d605dc0bc893714fa276454183d902321ba43f687d500721ec42318467077a08840f281430282106c0394059938215fc2c7858900f61254321858f0b1212540bd817713ca2b6402c811908d21fc43b7464381ea0dbc1b383d91052138c2748013061228e44f3875715d101ee355857f08ae1ba41c483d91599017603d805d0aff2afc4c940f9936a13b44e4409d82f605dc559898080db2afc4ba405d8b02162404e80f90a32)) (q (ReplayFast.packedGroup 6 0xc240b18a2c8a2b277c00744f982f23c4a18ec5c7063913c621c801d012d0b2e0658724837f0b2c0df4405800e0b3a10ec419043a22a4202449d861a01f41a381d2864f1a2c1988326893711d41ca847508cf166422942d9899e00da040c3df05b20202231c323006a0bf40fe44418bd211fc228441d875a3b320b3c00302cd106e6ff82df1aed105e2cb856c859f0b3c26f8eae88230d240b443f980423ac21e9c539086200da018c43500610206213808087930f241e18d8b03c62e5a1e4cd091712078467c43c383be07745d543798bde12ac22a437586420d1c01a436f88de00da1b3c5cb0d4e144418380da859b165c166435f9d0205dc4eb435d88de137426c8599072505ee23d817a86af0db41b0821903a10d062158036865f3174632849f18bd0c7e0d98392863b13e41e8431998761b3c62541259d720492114c1dd17210206114808086270db41b9827481db0b1c076431188fa0042184ca2d095e00cc08586d685af15742b186d6857315a41ab82ad8b921a72144c30104a109e6177832e84ef07b410581d0849710a4110c3a9072102562d0839107de0252103c78f015d0796200874480231144008893a83b700443dc41b380222a920ccc01113a105fe00884f082f7004450141798022154a0bbc01112d105d600888e082db004449e416b80221f8a0a6c0110681050e008831e820700444fd40ff8022249a07dc01111ed03e600889e281ef004437b40d98022238a06bc0110db903160088874817f004436440b78022222205ac011110d02ce008889281430044448409d80222212007c011001d0256008835c81070044188407380220ab2036c01105110176008827880b3004413b405580223c2a01bc01103b500d6008816c80670a8477e4031808627fa009c0950aa21652008c013006205ec0bb801100920f5419e804713821ac40ba803313420432019c0350061004e009803307aa016427183bf15a500ce018817502ee2634050803700621ac4500817502ee00cc4d1404f8b4a031201bc0311402282c050899302ea05dc08784e3132a2b843798a80806b251c54d40338f0203fa009c03101ea004c04e804f00b200cc07f8966806700c401986b10026260c505817502ee2624086805d05a225ac00487b312f9004e018803300262b0c0274013935e00d40098031006a0ee446340138062282c01b8307020a004c56584e3088e128402740378b02164c0418413140900d601886b102ea05dc5008aa9021a138c1688037006a091402a405d80622aa42718751009d01560278751153500de0ba8009141600c40bb810d05a22804358803710862a6a01bc031128e0f6c578403580622aa42718a01136a0efc1ed89ba80670044314803312d600d40368423128100d64d98a0b1372128402c84e300a900ce314803300ba00d44c38981126a00c40088a0b0b0205ec0ba81770b2605e45008aa3081a26244b7840101f2138c08883bd05a207240e380530ec21db401b80d90636107437c405d8066261c4c089350c5200c407a8011141616040bd817502d605dc2c9817900ba280455189c1081a26244b7840110a220bc07c877b0fae088418d8521024a017c3db814d040e035c1af405d806600d64c58987141612843b88058806718a401887970b1e16041b783790066280402c84b509c607f401a4037941602d41ce40358022282c039803700ea00d405a8423017d00ce2c08593138210345228032806f282c0398037016a05ec0bb8604806f05ec0bc841b006e0172050c04f013b138c02c406d80620044505817b02f2280455189c1133e035404e4035883600d40cc403382ee1e643c3803500661fba027c031002205ec0ba817701f62a643588a79009e0cf44c3810d05a2071c0f08abc809f02cc55c8a0b00da127424d80b7127200c407a817b02ee05e407b89c107820f540278417130e017418c80330eb901b605980b7092e00c407a801102f605dc0bc8abb0d5a2a8c55c89e1077e0f5407d8a990d6219a44e08457009e0284036898681f700c412282d114d902de0598a0b01f600c43588a99016e090a07dc01102f605dc40a80b314f2282c05a836f06f2261c07d81fd006228040ba8abd03c2071c41982d10a220c4a07dca0b016602d44e08ab91d3a01ca07cc3c1131102ce05980311402111c55d40b3816600c40ba8177088e187455d40bf888e2552059c0b3157226cc52283c08167020c0088aa30166282c4f080d50002253a059c03114da0b445058ab90012297c40c80bf050e29e43588a98810716042c4851300b32aa40184055888e26e2018ca0b0f2e163c2c0836f0b120d9c02a84bb0062016428c8013061a1b5c0418ac7108e267455d408380aa24fc2c085890062016428c80550b1e1e5c25d836706de004c18686d71416216404180590b021624018851900aa163c3cb84bb06ce0dbc009830d0dae0b444ab896d01f1020e1b3836f006216042c480590a32004c18680550b1e1e5c25d8a0b02ea05e43e4885f01660924466405980aa00440bb817b067a016451d808315462b1c4d7817e8107015402c8ac7147600c45818aed09d603fa02cc01102ee05ec19e8031141628cc2d58ac90b5a297c0048103154618ac55d403180aa25143148083002205dc0bd833d006216ac505810315462aec2518ac5088500c650580fb027e) (ReplayFast.packedGroup 6 0x170a4a1c59b08a51f5e26687d6928338d4714867b1c6124f602e8932817f02fc0624925806e16841e5446788ea119c1e546c386da08cc36143cb88ea1c9a1d5c3ab006d0d06401847507960d041c8480387d2200a464c8690b0d22de2f7831090b30c8412847f383c6077c5cc47959b5219ec6d2469b89fe1fca32ec69b0cba0b8c16f8cbe8cbb359465b43198632197470284611c15197622f865c8f1721645bb88c917b11ca60d381a90069154e136803488170f5c2ed437587262a7c1c842b58316076415a41d58b32165c1ba840b03aa154c22943758b321ca20eac34309aa00da007c20d0422003c1ba81d48d9b2e4c2d786cc8417082c17580348e63135c334472b88ba22da08ec11d14511c6605687f48deb17bc376c11b08a9195e2fa8251124a19c229dc32d0a750e9e51c8f170226296c32b42b788ba0e9a148c601066a0adc14846a18e321bd44a087950f16100435089430e561bb41c1c43f07060e9a395c7190dea25043ca878b08021a8449e87310f5a1caa4a1c7190dea250425c8794927f0b443434719927e1c64395c00512851c663958719033e1cc238cc78b0d4216642cb83a50ed60e1c1ea8457079e0ffc1ce849708a21bb4250800b0e31250e2cf8b669283002449fc731127b16bc3c545158b32165c304851492371664435488983c6246a384c4a30e11134e2698888916b07cc1ab4043808622d2198c33114210b0600c82c11d5d024e21a80929277166c2cb800b0362193c31d88650b8224e626784b491bf06c42cb864f0b7a1dbc46f8224926f00c403849359d3a012243ec2f502cb095401a410780e2001c0b2810700910d6e168835a90e716642cb887c8a87102401b444d88e2129c22640bd827e035405e433389d213ac6ef40f38666150a076c5a901e603b41328eb1072516ee2e088730b7521be43785ba866f0dcc1b58201066d1fce279803686a30f5c450838508ae0e7c383411b8c921fcc31d8351023524b6115822f0c41249e3f4814701f1247e324859f00ee170421b83b6921b11f4766477386ca1dca40dc50f10351d8615f87608df3092c37c490785ee287240ac8150e8d23de286816c8a4f17cc293424b8b42092a3a3c5330e8d0f4e26a83d291c719242f2859f065a1852118c2310335219631d85610c7100a621c802910811ef601a80ff036e29ba03fc3910f7a01fc324857d10ca2a520bbc66302ed188e31f86390c46198c2b184d1006d23862e58612900b0f6c40248cd8b5e35da465c5ad1b21216642c81dd03be2df2464c1dd03c62fa2463c36d026d02061d28080918b0b740e44581899a1602454c1e303ba36aa44fc5af1b9d224e2148412842b0db410a432f865e224c6a184a11aa1224e25184a51a7922462848036911f0d1c00748898a66155c01b488783c21c3a383c85d0e0e01fa442c47d0bee004243cc503006d21de1d8879f037602ac0164875854200cc2578867823a217e2fb863e9073155c25d85830a3118460bc88388a2b0c04485851503a904ae09582ed021910fe21f83a68b1f163c22844bf84ae097401a40f18a1e23fc1828f130c2219c41a884bf01e10f2e2e3850b079521665ba81e117b521561ca8391085606ca429c4230f3e0ec446981bb0086214601680ef858e03ba421c3d9119d0bf617e8034907b17c418086868bbf0dac0f985de90670abc01a823700ed20c628389d6905f04a4023481f8862136e26d83b690370c1c371811500d21b6a40cc1e307b61c3a36dc3530db520562bd858312190d3e1a780348a7f14fc34640f781ee155c1f781da8cc715f42c584b4882f198c20b480780ba0e42401c3e5006d116627f857d0af211623f8c4ff0afa15e436b855f08b11fbe23d89fc8fdb18ec31c834b103d1f8e2d083108faf11d401b47d58092282402547c9853e3c4a052c0a5022e268408947c386c60dac12a830a8f7b0e4c03f843302051ee62c288068f67101c1e746f98b421be2037c56700de13223d8c5f306211eb61d2839d0782125c271838708ae113a3d0c56308211e6e74083eb0f33165c1e747978b3211423c7c50306f11e1e2b683ce8f031e140fe477d84fa29923bdcebb03151de62ab85188eeb0d141a7810c8ee70dd41a9810c8edf06a414c819a8edb00d407f8765836e062a3b0c2af06c209d23afc5ab1b4d1d766c38d891972363c3238d768eb7094c00746c98bea1b2221fc39d087e0f020bac32102e91d1e2ac8429006d1ce626d86528e2b08b41b983650b92035a37cc55f03b51bde2d78d8a8dbb171c03c46cf87ba07842ed46c986061a1e34382508d6b16a40c5819d0146005c22b89ec82db11f474a859b0b320f440b683928d6314341f583e507d211f42378037064a1ab62b1856713dd0c9608a810f064a20aa0b6c38b08a6113c2cd816c8d570f743b54687857e0544365889f001d19ae14c82a501fd190e03a83db007518be15f85d28c57043c20881128c53033408a45df83aa074c17d82ef0bbd183e1b6837304e5181628888788b131664286858908a917f604480488bbf082c01a459587de03422c9c4f710cd16461bf8572827304e4057458f8ba202ba2c4c5990b2e14340cc84528b03134c057457f846a02422b6c12900c915a6283815b021d149e2858452881b1564293838f072a10ac2cc840d0aa71144279805c8aa31b5c0cc8a388a43))))) (q (q (q (ReplayFast.packedGroup 6 0x23142d086b3109923161aa831d1c3221342f986111b7a21ac6e6487f87aa21a66fd842316a9208e18e8e1886ab16bc1aa47a383da00d21aac3550f46301a1aac7a310460d542e489d51bc50d566d18205118a0d52411c1791b4625c472947a38f46208c2e4817913aa2fd2411cc090e662f923d1c31d0f46168410d8822909b38a44b88d8c9047385c4b88d870b923b1443f47a39c3238a42a48dfa863b053418e47918b420eb4499431d863a18162d78e2086ab25c46f0431d8b5e0d5418e8605020a0fac68186050b8e16b4411859f11e23432302c5af063a181400383c91b9e19de1468c8e8c0b0d5418e86050cee06343c880cb134a0a345e5897119191e4608283ed0a22171c18386e3117e240a33bc605063a032c1aa8541078518161aa8605063913861c28389073e115c27046058a8204141f583d50a22181433b8bfb12e237e233bc5c70f52233c4d346059aee1c7c6178129021e030c43486188a830414302804505610d562d78d0b0b5e2eb41aa831d066200044c48d8c87931444353830511dd0f0e635828d1acd0c7618e897a86cf0ff42bc841286ab16bc1e140cb8a221a9c2e380ca8663144418386e305620cc41b383550ce1032e065867687870f0c18e8cd7020a0fa42a0879107922e5c3978b7a8f2304141f485411b1a23e460545418a221b8c15888bf10990f0e3c883c30a811e463c883c3063a0a3462c4791878615043c846778bea0c143d185650ced1e8e78983050e4a04522a0c1050d4e10a428887a30c5615041fe47a3885215e41fe4791863a333418e8791118e1e8c5b948c791f22f523c8c31d0b8e23c465d86c90f52331a1e1c8c70006262458483c30f2126260ee879116a9231e4c488c71b19262618e8cd6918f144418386e305620454198815906cd032e2888f13060a032c08a47a3840a1e8c671484d86620d9a411c9231a310c762d7831d1a151ece1bd88c7012d1d2e2fa89ca878b117c1e245618ac2208a18ec5af063914fe2d68e10863b14fc3d9874b131221344d485c707d6168418e49898b8e213402c88f11bf521362e387a91c611d2e2e387a90a7e22042f6873d109a00043a5819f13122d223a5c53f0b8e1ea444085ed0e7a2134000898d0e9623c44d5484d909a269e7158d8f03be269a02cc3eb0c260f442d08059072126966e68d6703be26924d5cd7703be37e24c6ce2b1b1e25e45ab484d91e235dc6fc81df13191ece2e387a90a7e1ecc42685ed0e7a38c44d4c8c11bf5269e6c7872f18191ece1e481828e97171c3d4874b0f221ecc0008b4e8f671e4447887b2934b359c3978bf4931b35dc3978bfa8f6700045ab431d8f66065c18e83910a0a0eb401b498996a6151459d453f829a388229ac39f07aa0e4216cc53f05b2263466f8cd719d23384273899518b10b6629a823f131216842a382d9132722dc0134535931214d42a38993134a168466285f1053e3a2c43ec93b03b62164128827b05ea082c526887c934b14d42a3853f13261a5466241db8b42076a42bc3d510ad14fe29f8993131217b44cdc5c90e7914fe29f89931336268e2e489d4933f2f5c2d58bd2933705e466085ab199114fe4c489930b9214fc4ccc5ed0e79076e2f2864903b5265e0ce85b09327329c4c7ccbb0e66338a4c6c00b0a69262e24f84469313333466b8cdf0a96338a4c3c5ab19cd26161d2843e8ff707643874695853e16dc78b898305ea193c330c035041606bc2d8464b853e222a2a3cce70b56335a0a9c5e902a514fe2a38ca88a6b25ec65945198bca16942ce8edf0d2a19840818614889b17bc23e8e950b0e11442c784ab0a31105e2f7844d0c96105a23dce9d0845089e113848d11c614fc42e42d98bde11ec3fd885d07520b9c229853505b1260e2f887ed04a1260622b85868ddb17bc25786ec92fb00cc15087ec831f06040c782428a970f5c2a54875895e21d24bdc5af19ad05e60bc888a92f3077c3c8497588021eb22a3c5ab194908762ec85470439198e1eb8389077e115c2718a388c4b19242f2829f001618944328663127221ba0edc63b10ca002c331893903b525ce168803292e3077c39742ad90ca0ab2429c5ef0b52167445b81ad11be1e140bd827481df1e7c07781bb08460ec4429841f06de10d401648678dae219c78b487590ea1b5a4b7c3a5070d25b600281ad02f6247a427c1ad0b7a213c112496b91c609c2447ca65111e0fea28cc5370a3125a632489058bee1674332c8591e2e0ab631c834b0cca0ab455043af89de24121d5c3af07551246224849092cf16bc714455b8ab618fa16cc55705b12596190830a92c7077c0ee8ba0833317bc22981991d2512062d284811d0125761b682189287250c0f44215868e0854187480793d607a23ccc79708fa01741c7454388ea150c23e88070eee1f5421c842f0f320e42403c46f08ea1b5c0bf89d700ba25522a1c50d0b121b5c40389d683ab0e3c1ca842b03a9101e20385428f2f11f43cb8394899f13542678668892715e42bd8492893713cc24d4959884a38d24abca0500b2065a4aac5970721254e2d4891686df14e41b746878bee1a1a263c435098d1dde237869a85bb0b746b3877719710b764a982dd05c637524a9ccc105be33724a7c31312930ca40fe494788aa113c2f484ee8f771fac3dd432587d623dc19242dd85c20b746c94945846e) (q (ReplayFast.packedGroup 6 0x39fc3e080388d1b1694393885d11c61a322ddc5590a2504864708121082513de24e8d0a894b17dc180828914b61f6428182ca893b091c02e81790d46091c24e805d0d2a16ea1aec50309ed0d5e18089df06ad0a2e2f9899a848f1a8c1458d0500122f741238d0f09720f5c689428b848e343c4f28bdd080212741e084e30b561fbc2d089931a31091e24e814d0d46340468d805d0b9612740048bdd06ba329c17082470016316c1458e851a32138c0cc435d80ba172c680849d06ba143468c84a511451b4e276875084030db410046918b960ff22a5c78f006d02562f7801108de02547498503124a08861f78220812b12ac3eb809486bb14340cc416d88fa126c0b6840d09fe23841ae43fd8a1a1b4c0f489f9082615e4356855f064a043c1fe8129128d12763488d0f093a152c68948a38016316a348c6a31a2212740028b2f0d22199c68b46918b56346402e85cb02a91276688805d093a343c4f28bdd03ca346c34885ab0c66346224ecd111a0a278462d805d0942111c2718ea707fe228a186c5eb137d080624e8a11040205441b2830c8e17160c2bd851286db172c1b0836d04321c2a438c64d0c7917e639e89270bf11f165028ea70a0e200a02ec05d13ce1f1468285f3029a343c4358d128f8b346c43885bb0d460a7c3e28d171a2627ae33d814490e333f468d84251a011f1614f864913051bfe51c87c50dad1166286845308aa133425d855f08b11296438828b094a0b4437f80c093d31bfc02f44a98a1a04a4254810f0d5a03340a1880693cf1a8c002805d1a0a344459783a513ce278462d843f0ed60eec4ca49e780ba344468789e1165e341462d892108ae199c68b85ab1a32167c471885b0c92217434685830b0a0edc43749e38af618aa02ec6a313c60174687800917ba10041de85ab07820f5468c84e30bde16842298e9306f20e443ebc3a90fad279600486a293c7017468789e10d46344462d89e311471284490839d08ae228a4f1c40100122f724f0c00b0d4527762578e9282ef05dc25d8563021d276e41780610fb1274e474886480bb017468089d319f9276616f86f293a7109468d85c70b56266468c49d1880e3a92486c90d051e0ea434d816c924f16942c583ad0f37194443742a98552076a0d7c4611105017602e85bb0be206bc351829f0e7a094442c85a10fc6171c156830f068e16c42dc839308ae329c688892b1a3506be02e85bb04aa17c4065825b0d460024002829f04c62554128868b03f60bdc01a81af0b6208bc67e8d171a36344c5c58bdd165e19ec0f080750f1905163cd898280bb1a8c02e85a10b7617c414f8e8b1276076c0a245bb8b563462216c5a10762108c49385bb0c9a0dd2166c6490fd9049e4be80330c9e1924093405d8b4201740ea87d319fa344c6538b8b1a3604ee0f0802280bb07542a8850d07e228e436b87ef074e11d435882ed02760f34087855f08260174208842d10ea0b324aac3eb025215b419e837b0c2610e44aa479b8c8217fa1aeca0502720d7440143f18a1a28e436b84cd08ea1ac41f841d587d6150c0ea879a87e3101c1e6413187e204c2452c4e708ae22941df495d87de06ca3f4c0f90fd11ad60ec86b4893b172c51a86cb068e257424e49cf84ca00d22a8c50d0aa1272e1bf803693931ce42de40cf84a2033c08843af8dae0ebc33449c7885e1f524e2c469014526f62fb85031379102e33d840a93872dac3968c5483ff0c0412f81a504b207fa4e0c4570145175e33d83db0bad0ab62cd82ac909f001442747bb8b521eea1a0c46f06810dde2bc8376825b160c096497d8be225f2361c2390d85255e4ab839092770a6449d492d86da24b2449c55f11251dce1b18772882f11c420b420b841e082a192c50d064912462988490900f1434403449b87d2126a160c5cb0aa1031e06382c082ef11240bb46c789ba1b1a1e4c5a31389032e1e480ca8e330cac38c435582fa0d5203fc59f00fd0d5e13d832906ad26fe28a859c937b0c0414480ad09ef1c94086437789ee26f451c412d825a0dda4dec53d0c5526ee2be8522937309a41fc49b5926208ec03b49b38b5e2d521aac5af06aa231600088c4936316bc6c649af8a12057c08749ad9d8a22024d5c9a31b1926a672983511cb1269e4358e28934b198c714486d87b221b441449a38e6638a24c6c5ab1c91191e3238dd0924f167c1d8807e85fb051c17e8926931338843f18c4092e325c4714490993463632426c307109a1b8a3d0c1290a1e235c30e8703019a1e82377c4570c310ba615882e914f629fc3774903827a13921aac18f06a914ee183850f0a76235a47cc92f05612136381884d0fb123be18386e30e061f64284835314d5213628484c8908b16bc6fd46298fb2142439243558b5e18a4477831d06aa0b640c688450cae138c48483c0908b18a44d2481b88ba228232bc3070dc6211415846298c52173c18e835505b213e45f546298b5e0d5418e82d909f2213229dc629103503c646b850f01e20c1429d865691df0c74609831d06aa0b646ec84f911dd0d562d78355181523be4778e4086ab16bc1aa48ef92e236621aac3551189227644e8e28918b067c5aa48238b5e31021aac823118a0d542d788ef0b9217cc001873d051a32144358c8c91df16bc42648238b5e208a463c5af1c3123162d788c48107020c1bc48c586aa) (ReplayFast.packedGroup 6 0x308460f82430cf609f42ff864100a9052616d8149101e36820a4c05b004a068c16982db06661e5420681fb17321fcc03a81490f1a183c048433382421b945dc42db85b6203c6d542db85b600940d1840d00b61b941698b9b00b616ac5e18bc10cf606bc30185ff1706115c3208ecd00aa002c14c83f90c5d0b6e0128e5d0dca10345df42d38b8e144408283e907d60cc4169824510f60b4433a85ab0bda2fba169c10507aa0fac31e4247973a1d646d641a38346091c122818305be077c5b44247834604141f586f10306077c58541a38346091c138c80f1679091e123895502422c7c5a18b3f035e2d1a123c16d101e2cfa0b6c80f02d9068e08283eb06622cfc0b6c6e5160d009601281a30e6637a2012c1a3198a00940d18bf6804b068c02d816d048e35bc01282d31bb210041388dc3130a378a138c0fd169500960bd82710da6009407e8de684e3375c2d285ab1bba18cc19982a9132a31ea123c1a302da35bc02d81a3048e09c4169cdd9169a1004145c7ad1b8509c612381a300b63764369828b1be1091e0d1805b04e2378c12386fb0942002c1b4868118f509c60d1805b04e2375c3698de70b4218cc4f242718346002c4e4424781fa376a0b6c16d034635ba0b6c16d00b6068c2e581550fdd05b612381a300b605b45a68dc304e225bc24b85ab08ae11442f78dee82db2d340b6814d02420b4c61a8ba107c2060a169c14d02420b4a123c05b0346091c6f18b4d0b9612dc2e582da896f23c46e142db9b8a09c4250800b1421091e0d18de90346091c169c6e51745091e2e5805884271ecc28d837a8347068c5ea81a3048e2fac2a28c188413215c1de41a380b6084c16c82470cba1c340c68a8704120914121818303020b6c169821f0566366420087ad1296068a104c243030209f40ce84b7041235e40cd800b04061cdc63444b783020674121827d02e6367c0cd800b04061cdc63a42098e0a090c0c082b30306087c12282d305b62a1c0c68a8b096e17141048737001631ba382c5f3112a1cf232ec05b04260b64123870d1b46113607e8d9884271974109844d048a0b7c0a68ce88cbb084c1238cba84271c3402d844d048e19745a0876b07aa084c0b98db68cbb0534382865d04891b7e5cd88a90305113636f8ce10dbe1e4402d824719762cb466683a50966339467181df089a071a01fc03f13291b7e3c8805b048e1f3c36f8da28f9f1c34005884911121f3c40580b918dd202e634880b10b63612444c6671afd212659180b9167120666c08dad0ec62e723e7cd81017231c23c8c2470f22263a226c2df08991e46123870d0e0b05cc0c18dab1b6e282c44446df8a8a394a31ecdab0eb22e6a226c85b19d10eee2cb859b0621091e123844c84e30e943b587cf0739091e1238271101e0eea123c247089b203c16c4247848e016c138816d051611340b989f284e3016c4078270848f091c02d880f0c7a0b62351cb21189225d461e43bb93aa05cc1dd463d82e609c44ea83bb8b3617247258e1310d63982138c173001627542e488491cb5091e123880f05b227542e481731841091e02d880f05b2091c13889d502e6172462b4271801605cc4ea85970b3617240088b6d1382328a123c17313aa172472580fd1cb504465b68e5b130a384a02dc271048d00e627180750dbe016c1dd813d0072045c088431b8e0a1862138c2711b9d0a16246818713721862138cc0b000a1a8c71a84251b1a18f41388a17050a1e445aa8bad103238a2142c31b050a002c620824503060b440ec82770c0e045c04f8c8e850b06344a689510016060c0c08243164a087c1598285048a0b540d1431b830638a40f18bac850317a423f858e8343129c48f41258486060c0c080a3013e0a14140831b034214a40924947892206c2014c029009524f62128d8c91272eb44028e288f2305cc0c1824505b20764168827711d91dde0c1818103b206743bb882e84e318f470c41b193fa11c44ee8379123e18ac0d8812f04e118f640786a30c791dde21d80768c7b18f44a38d8c8c7b38bc3998d928adb043c356862a88cf0fac2868589100e119c49e89d6881b25543c885a106ea3a041d481311ded04862e583eb11c204841e881e9081a05b44e387768243172c1f588e1000a18f41e8856d0ab2048231ec5cb07d6238400283d1049701942ac892880ab16844ab83e90b9617e43e2824b1126015431e4a178d4638d2407c80f03051a8e68589a30d4524263788bac8d4724246e743e187c21a8a37dc6fb0886376c22e8dbe942332044788c76921324246854a0b8b8e0162504c6f11779091e1238d0a915f22bc6c34a038b56397a500c98d1c3127ee0ef85da93ef16ac70849d18df60e6c3d345058a0a27424fac5ab1b1927ce2d58e6893df16ac65e49ed933636324f3c5ab1b0527962d58de48c63057c28945bb8c6216ea4f0ce1b09ce38e24e4cdcf18fe376433e8cc4909333a44248ca281ab1fbc6e740bb81aa02ea4cdc5ab1b69264e2d58b288e5b12843964947867638a2492c5ab1941240e4e485be9147384c6bf833b1c1112462f2849090df16ac72c47ef8b5637ba248c49102351e6e2cf879a8bf316842fc87d78b1619343e0c3ad10dd1e3e5098a388183128c0608903133912fe18085f10512277c14e825d097e03e40f68a0e8caf202432b4751840627a2351c11900ea))) (q (q (ReplayFast.packedGroup 6 0x4142e381df0b4201641f2809312462e8c0fd84131bde01d42af849f0f1101566ec80db1add013e02f804f00aa009402d80a5024a03d458c8bff0b560e9460f82e90b3e068c23f84711792247c0ce801681eb23fc22b80f5036225bc3998bfc83632c444508b16824b06c40e18c17024a2ffa0e1cb1506322c720d8c5cf01e904961d2843f0ed60e6c52740f591f22faa052c05502f6016c02a804f00be02942d58c1f182e308415484e7132a2f32052c0a5038216ac1598c1e814b16947608bea80bf017c02780551826216c610833b1831017e027805500b62fac60985cb02aa1082027c055004a016c027805f01ea10041dc83c109c60df44fe86a308ae029207ac4010411017e02a804f004a016c02f817b01ea1ccc72040f5829a070445181490e662d9202fc055009e00940bd805f01ea0ffc09280251c062d7c72087630385049602d85e9004a16242868eab06fa0f344cd8b4103620f5431e40f580b6009402a804f02f603d409241c380b617ec4c68753176e068c23f8946834719242f4861511c611da092c17b0bd2380c5af83a512de23941ce40f58bd216242868eab08aa2d046bf849711f9017e0a6853b1b31013e02d8025009e017c20081c280bf013c02d8055004a017c07a81251cb60cec729412590b61ccc71e40f5824a03d209ec00b124903d639980f4824b04943998e0116ba1dac4b783d508be311c3788bb5125e0342092c5e70a221a9c08285c713f20f5420985650cda19e44fd8e090ed62d9202fc04f00aa1ccc02f80f5884a398202fc6dd1c81013e02d805501ea013c2d582b31b69013e02d802500aa017c0928b630b5621bc02789a91c0d013e0278227055224ec626896b13823262092c4010b560f042738e69024a044202fc4010dc6080c02f813d060e13941e040f580b601540d180f504e10ace121818104fa06741184271931a17943248243030209f40ce800b0c76219449c8930824b23a40ed40f580aa009402d880f1b4603d44cd8b4104e22e6c0928d7f0d721ddc619412595162a1c11382a9186604946374271805e1b7a0d1c05503460ce46cc41a390b601520b6c239105d01560d1816d00aa009402d8c1d18262c642d58c1f0bde002c60c86e516fe09c410f8bfe84e319fc4508bc908ae04a42c741c38782060c271824505a2070c4f441a380b6068c13880248347068c0b68055004a0914121818105a20b7c13e819d0336002c72588d70a1e1b6c08a41a3804a015402d81a305b5087e2d08094834709140c1824303460c5419a824303020acc0c1821f15aa2b4472585ab082a39043a1867b0c0617fc261864485b70154723416d82da173c16d431989ce24441cd83c085b705b460b805b02da307458c82db0cce2ffa16dc16d05b60ba60058bcc85b705b402d8055182612842d58beb183e168431981af922230820b6c05b004a01540b682711c8e38fc701866716bd068e32a80f503060604122824303b2087c19a831505660ba20b6c16d00b60154012818303be09c4720416d80b6009413880551b32068c0b6805500b60b6c71f8e410016325c012805b0942392c0d78c490886115c307831b03e623b216dc5c90b56266472441a380b6015401281a304e3100412282d1048609f40c0819d0782138c3a8819a834739043728bb682db009402d805502da23e46d9416d9c8e395c0f28e6680ab009402a850d0302090c0ce827d048a066c00582d1022a1ab42644149874a14344b7838508ae0f544a1405580aa009402d814902da068c16d8bff182e199c2128b1c834705b408283d50b8e068c13888f10ed62c52138c5c70a2227e408286a70de22de41f683330d09068e08283d516361dac600416d82da172c60e8bff11e2305a0b6cbe7161e2fb43338be281b7036c198414980aa016c0a4816d0346091416f8e13056e396a123c00b1931068e0b6814900aa009402d81a3048e0adc6d185cb1ca62d8c72d897f0ed631341ea8786848f01547038055048e172c6bf424780b601540a4816d034627546c28d7d004a01540d78c2d0252183c49786068347068c123866704e2172c6d142718cce27546d14247856e09c20d1c1a3048e172c6d5424793aa35fa0d1c6e5174905b60b687331cb905b672b805b00aa05b402a8e0f1b66009402d85cb0bbe0f14629831b0016115c4908c9e82db395c72e816d1032068c1ea819709c6091c3b18bbe848f26540058c8883471d645df414980aa009402d85c70a221a9c08289f907aa068c123814907da0ccc0c181df048a0b4438185ab06320e2470641498de20522123c1050d4e14442e389f9048e0fb406d83330ebe279c375872b001631ca199c5c71d8a3b4443942478a22171c4fc810506ce1a9a0d1c025020a0f5402a805b0346382c3b58b668347009439981a31b66036e08283ed0d4e14442e38147060e22fc34780da834704141ea8331048e2d0a02ac02500aa1a440a6846703461ccc2128a088347143447b81a3167e30c4122800b05a231b4169c113022e027a0d1c4670dca2e6a02ac1a300aa009416986f106660cec2068b7c866710345c042db98360cec61142d3838204141f582da8347015401281a305a61094378818303be10345de42d3820a0f541f580dd0293060c0ef8bba80ab052460c805b004a068c1698149183a015420682db8f16060a02ac05b0b56) (ReplayFast.packedGroup 6 0xb5c1928dfa8183017c4fa8cd70127024c0ee80231c69024e6fd81d51759017e2fb82c10d0e172c4df84e305a23a1466b4055829a386201fc03f182e015401f824680ab030402f803f00aa009471f80dd05b221bc2f8829f04a20a2416880931b45037620083c109da396a060c05f007e01540128e3f0182037207ac08b105d037643781a31b45030602f8055004a13e416c8ea90e6d017e710803f80be0ba401f80dd00be12840d780dd0b56017c01280c10346307a060c05f01822faa01fc0dd00be00fc02a8025000a2c4c32f8667178e098c60a40dd80be302a037c00b0c9631ba02fc03f00de013c01280dd0242017a06ec0550016325c02a806f00be0374012829f0be209440128e4b10c20b641808d9881bb00943258d9880bf017c02a8e4880df017c01f802501ba01bc07a81211c76139c78689cd08ba049207ac06f00be009439981a31c59037602f8055004a01bc70e85f101ba387202fc5ab00be00fc01287930e6603d2060c179004901be6c6879300be0154012806f1c6617c414f825105120b4416c88471d0901be3258e3280bf1e4c03780b10c2e00fc02a802500be05242f580c104a2216412b820b05ea293401a40c1894609f440682d9060203020a4c70913c22672037c02502f227d202ac055004a01bc2d58149024239620d1c29f01b63b220a4c5ab029239640828da282931b246d140d78592035a037c0551c41016e0028b4680ab01bc012805b0242015206ec29f01b904463998e5e80df044402d803f004a01bc00281051682197c3338c3304c636ca037c11100b600fc01281a30292266c4c3800b00de127c65041498292262c4e6844518aa11741318e6480df1dc403741a3894202c422384e30292261c4cd806f8b96242c0d2806f1d4d052627589f2822300fc0128111053e3b2416880930d92171c478885b1b65044602d803f004a044409e87330dd61a843f041118d92266a02dc03f004a016c14f811113060a7c2f8825105a2024c14f85f104a20b2406b8641029219246c7414988ba180206bca3f0b96035a088c29f0be2094416885c71246192c088875511e21a82088c8f10ed1016e02d8025007e1e4c4d181111c7636442e5814919b626fc2f588f11c6d052649588f108be049671b82631885044608887091b1a335c71885cb0619044625184470e12110c275845f1c72098c622405b807e00943c9805b0e6638b407ac70911d6117c62780a584c638c202dc6c91b221b242e387090f5236ca01fc03f1c0e00fc5ff80a501ea00fc02d8025001604943e480051c0610043a28110824b0b6470184e9132a321a07ac025007e029407a81051afe048614f85f101b9041614f85f1147e172c4c182510592035e10580d70b6103d614f85f10d9209441688181033a16c410181c91afd029602d803f13ed01e61688754807f016c01f8079004a21bc2f8829f04a20b446d187551ca501e601f805b004a21bc2f8829f10fa073a01fc005007e016c01280790be20a7c0528beb020a0942052c0250be2029414f825101ea041606d802481eb03d46cc81e51b6d03d601287c9089a0b62052c025053e02942d089230c4a306461089eb18390296012829f0be2029406ec25101b70b4404940a5804a0a7c00585f10b42248c312825105a236ac6378db7123a1b9465d840d173501e601f805b133601563998a02807f009401f85f1053e1cf449d825110b20bd4330403f80b600fc03c8c1f004a01544c681e51cd101e62d5805a807f009402a800b024216ac60f85cb140624945e0803f16d5016e02d8c0a80ab172403c8054812b15740b4409383920604101899680bf364c6c88d870fa231aa02dce2100b2024c02d802500be17c46fd85cd0e79017e02c805b00bd024e710805b00b2009402f85f1053e0a2416c8e351bf60a7c2f88289108e16840ed821b04a2386c2f08e1680bf38d47198e1909ce26743c9405b804a016c02c89ab001617c42e5883d0e7a332c6ff8df7190a24fc48e405b9c42016c6fd85a1001638cc6c68c8f0946110c22b8e811211016e71080591bf600942e580a7000a0484193800b095a38cc647894116aa2eb471484a300ea078c3d2857f113501666fd80250bea1cf42e489aa80ab17d418185c9111619bc14d832d121d009602d849d000a0092027c401070612e2015c4750a161c742b08340804b013c5fb805b004a100402a804f169a0a2c02c402580aa013c02d802500b22d3401589010292370a02cc055009e016c5a6805907fe24046f18dc3001631fc4ca84e30ffe1daa02ccb4d1bc6370c1d2800b18fe12841ce402b81aa37646e185ef0a1a0e94015845480ab01540bd805b009e017c02c8de280bf01540bd8055009e016c02f87ef044e2d346f18c3703b60aa413e872d18fd017e02a804f0dba376202ac05f009e016c01280550802024c3808de88127035410f8ba280bf0094027805500b6017c0c185a10fde02544b18d6e80bf00943488dd880ab013c6f1804f00b6015402cc05f080212841ce84b9073e0f544db403f807e1d6202ac05b009e00945a680551bc637642d0840d1746017c250874901b901560278de3009e37a40278d6f00aa016c012804f169a37642e58121174616842fc87c507fe016402fc00b18fd0166250839d0a6a1d6202ac04f004a016c5a680550382378c6ec8de90d4e)) (q (ReplayFast.packedGroup 6 0x168400385cb066e0b6c1f2806f05ca15ec2048eaf1d4e157403885d30c1e2464370899080430004009c2710126172c125801307d623841e8855900421614046851702520cf2010c5590d0606cc127838f004202ba009c2710126092c159818d06da08042e583b108461e7c17483e50906141c00987c50ace082c08a810f015200b40de80be84970acc049827104960634100800d0b5e0ba40ad8507022a0b441228dce85d3168403789568497172c1f588e107a2255412542b384e2024c2e582b285b7065c50284091441003e00781d28127231c0498604858316bc64740938582024c0c042c19366067c27b42b3839e2202154c18d0019089e113888085173c3471a427184e2068e0be81a312cd09c64d885af1c521ccc27b42578e5e302a123c0011811076e2d685af1c59068e0d184f704de076c1328247014202cc135806f03d600d41ac80f9081205840008936848f0d642d7818104be373c6c68007106e323a0edc60504be091c135868b04ca060412b827101f216bc0ed811f108e16bc6e789410b5e0634458819111aa0aac1a288f305c2335a0edc5af04ca16a4135827703b6231a13bc91703e206dc0b5427184ae06340d8800c84af001c1ac4247848e097c72d85af1b1210946e54247848e097c2d783c3048e097c13885af04ae09dc42382dd05161c342b88cd8851715c46e84277800209dc6e4828d191509de2128805173e03b43778f0c84af06c412b4271848e097c2d78c95051a3752123c247000e305a123c003048e097c2d7800704af16a40c68c0517ca2fd4386880517a60ad45bd86d50291091e0038c208387070c0a7839509120eaa0e1c3e907ca0eac18f41a389ee070c0d1805109ee06c42d788c716aa028405983d507d607643878bac8417141c17d81148347068c4d84209922e07c40db80ad0c0d070e0c0825f00a2068c2d78dcf038638820eec1eb03ab0bec01a41c38b5e097c0d885a9031a070c0ea81db900a2eb20eac1f1029205cc4bd41c389ce0ee40d8826f04ca16a46c7867b100a2e5c0e180ff03ee1a2c0ea811f05ba01f447941d5801a05642f087d883870524135811f05ba01f434588f28363108c469804310ed06be0f88148834b16b42d78e3a8347097c0c08827113d06062d78e3482c716b471d4149831606dc476413f8b161e6a09ec5a3109d046e2f2811a82631614098412587d6150a090c925191d04760848cf082230bc400a410980120052082c8650cc90376160868709c6178206dc5791375035e24e8cee81770c1478986290fc9024e273847a80f30bbc45a406f87ca0fa402cc1b3083a00da02ac3790c5500fe160835b0d0d009649582d8802b13dc012803f00b20a7c78b80050b6e14842fb80dd002a03c402a87ec802b0164012829f007e17dc78b80150fda16dc16480790b6206740c04015804a016400a864b17d6009401f80db00b300542108c0a80ab17441648121024a11240848104802b0054012803f00aa148414f806f00b2326a037c025007e0154290801500de1a546374079868e082c1874055802a04f402a4015804a00fc03c80db002901e600a8079022100560588055004a00fc04985b7053e001478b80bb01ba174400a838101ae0b6407881251306042422482c9020b02bc324827a81af0a7c78b82d1000a3a140c084e3033a28e42d88457040625bc39b8b5e802b024c06b801481bb0a7c78b811d0dad035e012803f053e03c44c182c90bee0a242db8d7f02f6037200ac03f0176103c0128093000a0a7c058805502c60b64433813f092e174406b8d99168210043db839d002a060206bc64b0d2902ee012803f01260a7c78b85b70162053408280d7029a17dc286837706f204943158e9503aa2962049c055004a00fc03c8093017605247248a030a9a00145b541499b6a02c42fb83010512277c14d83770292125c33486d70a0626f4392810d0656296413b8034829317dc144827d0a2a27dc0028885138502ee049807900aa009416c80bb02f236d2060c00516c102ee4c686d31cd1024e03c803f004a024c2a885cb1b69024e02a899b007e009434382d10582138c742854680f316ac02a405980f23c5a02ac059007e01544d2802480bf148464a40598f2602c401f802500b226ac2fb8301051226fc1bb89df0536017c1ae811280bf0cac01a827714b20eec6fd4059807e0164012805507720b6471a8dfb027e20b41688f170fce09f41ea880d092e1e5c62080bb10d101563c98e1900be02c402a8093070200fc01280c10a1a28e422b8125150a100c1e641258dae28e42668377053e260c1bc860b0c5612540948718818303040928e3301b70a7c06d8f16824b36442db829f1e2e035e0c0830f033a0d1c2d840c185821a1c271850d05a23a1466d829f01ae260a02fc0550126009401f86171402185c058805f0182143451c8a850d520f32060ce3519ae008c0ef8e2880bf017c4fa405580aa00fa049c793004a00fc2fb80550182024c6fa8e1d0b6e0a7c4c1812182f60b2406ec7e304f5024e0588025007e017c06e812501260482092c0250a1a28e409285b7053e260c1bc82c90c1618ac056827a824b143451c8dfd150a1ac41e6412199b60a7c78b82d10eaa335206ecd771b2216dc14f898302f60b24486827a8183009401f80550c2e280430b80b10182143437f8a85079a) (ReplayFast.packedGroup 6 0x28d42ba825305ea03e44968218820b0cdc010810503820cdc010818d06b2205a19bc2610bee00841b38369000607c412c86110c420ce41d78337011a013425384ab13950da60e08261004223342d78d87185e363c4558d8a86cf17dc010833503e2096431083390b22013219ac33506bb070440b433590ea070413085f704b20cec14e825105ea00842d78c6b185e363c6bb89c516750416001812504c217dc2d181bb11a607d4082833509fe1a7c2c584cf06b5041612c833b0672234c0fa81bb0b46000409282610bee236c14e81050c9a1314255814300920234278835b8bc616fa092c5f70b5204940084359829a17dc12c887506720cec006829d04a2260c550864d10be12ac0a1806500920f34044869a8403094c10083458bee0d0614e82768677168c129876c867328343c74337866a20e41d74335947213bc37f43338b6a1b5a123c5a9049d06d601a80ff0369070612381c104a6096444082410f7907062d182470bee00442ce812503821732123c5a30b5e098401082470fc221146208e31128225da159c811181509de17b8250848f008413085af048e21144408b55188238c443a84690146323a127c5f71dc1091e01082610b5e000446981d90e5e2fec5e28c05048e22ac606420983761e0446941af91a603144a7412d8376234c1d8879f129e25243058944818b06ec4da88d2812706ec46983b108461e7c0218850805717cc01585268123126c286894f14b21eec089407589ce18d2037c45f1e19008612f8013108a168c2d78dcf0042093c037826f0026024c03a8091035e234c0ec80c5025a16bc2d68c93106e38ea096c5cd064d03162d78d871b26363c2058d8a812309ac009824f00de008403a85af01220b7406289b08127082401080010125031647a88d28127008413285af049e01bc13781bb11a61e140ec809304ee031416e81c7025909de11b81fc818b16f42df873907660ed42f785930a95024e127806f035e16bc049893d1b261c3466e40938026024c06241af80060082099c7cd10022812062c50d08b2114c056805480eb07c413282e504d6245c3ed80c5003606bc2cd8e8f009604cc05683f308d6114a010c013108a16bc6e7802100ea168c03785af049e0724463820902d638d4714897b07ae1f9a104c06f0392231c2d7888106662eb20e4c5cb064e220203ac5a300e90526049859c80eb01bc010824f00ea001c2d785ad02920acc13b85af0b5a072410442b38b5e387c41b8c8a8293362c6c881491b0d09de64688371c5d082671d81498bde21aa096c5af066a361a03ac5af004201bc127800700ea09ac0488d8d025a323a03ac06f000e16bc0098d8d191e01d4096c7b519ad0246286831480eb04b428680750d760f4203ac59b000e0994286845906f23a4c22984a7080e00dc1e68433086216fc0db826b015a00d40ae810e8043168c0a4824f00de09dc1598021041201d42d785ad00de004c5fd8c0f066e0c9a03ac2b3029201bc127826b08ee09bc00980210122211400983f70b5e16b4037824f031a0cdc193881d0d9a076c71d8e3716b20f6403a879c866f16bc2cd8e19066321b45d642b3829201bc0498eaa84ef01bc009818d04ee21143488331001908260f887db0412181c2cd845308a214dc3bc41498026211444f81490b5e0aca193c5ef11b50526037818d064e052400681590fb20b441a583450b5a16bc19b8d911d0e303a19bc5ef095e18fa19ac5af102e2e5c199c5ef10d90c9e193889f049e16bc6478e35106e3632193c18d00de0c9c198c5af1c3222045d683d911910c9e006850d07fa166c22a8453019a02b4087406f84be181403782da84ef07c4068882f11da08e4263818b0b2e074a116c1eb031608b40e8416b83e204a4409826b0f8e05aa0d7c2fb02521dcc534406f835e168c00085af00de0c9c1278276835f168c0d783270b5e38a40dd826f122e0cc471841af8b5e0c9c037826f0b5e38a471881af066311743748bac83bb03e40eb81dd03a509de132826b01f2008413b803502d60bec0ae8151022a04342dd853700e2144c2be89fe865b10dc2de4099813201c2193c25f0b5e373c1278325936216bc4ac431f89c63a72037c24f00dd0c56094895f0e05072616f8edd03220722127c24f062a168c3e94315849e17cc00985af113a231a186c03500e60c0e0ae87d885e303fc0c542e988c61fa2172c26b14ce273a127c26f049d0b6e0098844849f168c12785c71359093e00988c70b5e21147188e21103638a2100c0ff11a5052613285a301fe0522009c0130402092e1aa84f68403080412f889e844f15e412542019102004c10085a91245080600985a9049e22642d78201044e0aca100c0130b5222642d7818d04020ace4bd870d1b19093e00985a90c66093c138c5af000e19da127c8c70b5e26c40d88c0b1c522eb43218b54849715ec2824227800e04a44d7820b000206cc05f420b87de17f2100c5a904ca06c40a4800d038707d407f8073037b05643ec41a38b52070a05fc0ed0c3102d605a80708153126c1dd83eb0f32184a049c5ef1101004e00985a1116e2202037ccd71176373a009c1a3002500860f587648027089c13880930b96004c01083eb11c20f4400080650f0e10244944021812609c400982b3031a00842d080a9015e01bc42a8a04815f15ec20487c48153)))) (q (q (q (ReplayFast.packedGroup 6 0x1c540c5400f8b92003c0f782e880df26c406688c680ab18140bd80398042208c02a80390132172c33940558b5e38c402a85af00de21140d28e2880df026401c81710b5e10f405080b307aa07640968bad1ce6335c04c8039004219dc05080b303260fa403740af816607bc05085cb015e07740dcc8030372229c1d685c280df15a403741a587ba1d5a0b8c6050132072401cc8c70b5e38c401c85af03a500e604c8171031a008401c884503e216a43dd87c714d209d43c18063116905c62d78171034a388c70785af0b5a02642d481db0c6638da0edc5af175e38ac4028e38834b04b40d2809903b607fc46c853e83ff02642d486330b5e16b40c689670d9a0f6c146833f1926335c00380030562302c3fd8b5483b7069423085af0515069630281718b5e38c44638171034a21140e9c469114238a20d2c09903e200e42d780210b5222643e38275110238d4195821f009a074c4bd4171918e16bc71881a502e2231a0d2c5af175a1d9c42241718b5e2eb471880990b5200e42d78dcf0d6616bc1218245050609fc0b881ff03b606941ed87010cf6175c16a85db0832088a0ffc5ef0022250446e41d387aa1f9a0e7c5a903e21f1c3dd81d104ea1e0c0318078835f166c2cc87da813326c42d185af025a0264440892312b1026604c89b0832305cc5e74099918e02642d7810512ce21144558e308133060404c85af048216a4605803900421cbc0ec8834830309c4096c5af025904d600d8046825b00e46e740999362231c02a809912ce1afc0c88242813316bc2d68039004237346e98099035e2d22066c0550b5e00e40108967013204b45aa40998b5e020e1ed81e10d7e1c04443821d077d01562d78bac8073015401c85f50401015601c8179136209840c08881118e015418480210072168c041825304b21d2c01a81b70316076411b80ff038e16fc2de82d10c9a3b2431680991045020e10d897a80ab0c2446380391e260a5412c874b006a06dc2d180550042062c11b80ff0b7e16f4326862d01060e7c0668c53096630f2066c305013302641db85850d1e19c427186351052383a041cf13052a1d2c2d18259006a06dc0c580ff060a020c066811309fa01be2d1806f006e229c3e041198b4606dc0c58237120500e613081190072168c1084119807204640e78055004204d430241cf8042073c0ff81d30ade242c1a9875a83a700842cd81d3110104d62d78823108e18d47184119807209643458021039e015410281350612047c4bd88c7004213a42d78823175a250408c8820840b09640ff815d045a07ac1068a0e83a70c040ff828900661c942bc855d14b201d20e7c1f104b2073c2cb85150c12074c496822c839f09640f887db0f8e245c2cd81250c4208e401a82f514d20d3412841c186020a244ef834e80eb0c04089406f8b160ea41ba4039936209840378039061201d42d788451c6a38a42bb8e3080df098403781818002234c0ec85af04ad0416010882280df06042d1806e81332e94586865f175901be03783090042208c2d78845175a38a422f86e880df220404c825900720154010818d039e1f5c082837507520704019897d0b7229bc0fe8365061e01bc2498a9f066907061548099910200e4003802104b2020c1298055031a17c40e787d7020a0dd41d481c10132094414e8035036e29bc0ec802312f5026612c8247042a0c3c204816106ca02620e0c5f1120e01bc089810f0926092434e8622820b0f1c77983911dee0e5203ac055004216a4740893309263bdc2c28ef30a7a275c2c6833c80df168c0828395083a200c283810f02be056c006403984c20c2401c88c700422114411807500de38d203ac45f056e3c34733403984c200e46cc81c1007216bc0108c2f1b2601d46c741c1807201546d1403984c200e419985af000e30147438973103900e6199800306660c242d781c1055a093c5ad8bb31c7218d453a80071822081439d8038855b16b41278e391c7618d41568a74849f16a412743338b5e0c240108333187e386c64584610126028c5a843338b5e0c242d4824f1c690c262d780551c410b5e35a81c6855b17c412c825306821ef2127c8a51e19024e00180010125091e2f8825904922a8446d82ad0c7e193425a41058b520cac04140cf9de6144a066c493083e0e52041c7f510560e5202ac5f70106041412c80cd00aa0c040ff89df142a0b5c01a81eb141e03e40b4830911010336182850f074d01562fb8105010600842d780cd019e143451c87f10666116402a8a3908ae323c62080a316a9015612c87f500020152067c5a3049d03362fb810504b2020c01085a900221fd4123850d07e21b5c067810f05ae033420843338a1a28e42fb800704c20ccc265837f066b104c1e6410592f616bc08285a90bee004422b8083087a2eb473c89888483000c049422d84a600d2108c84b110108062e388da820b25ec2d7810504c238c2082c5af1bf604140e0c0211881041604187ab1759020e2fb8083024a041407884670bee091c092c515060209643e3828914d208b41a68034820b020c0e083350402205a041c021020a09641298339010607c44a98e8f003608e401a860705ea0844534408386ba041401081250b52094c12c85f7002211bc1e58241006a03fc53786c307de020c1b74125824a091a082c021031a0cdc082868703e2) (ReplayFast.packedGroup 6 0xd40458239047a0ab430c80c313c63aba156c48f09ae13542e1429f87a6135c2e14291849a20bc068843509c61c0c17680bb05ee04a408783f30af2160c29c8619053e0a42146c2630aee366a126c4e301ee05a602589b081ef1c0c17681d901760b443f2828b04c6356c062c1c71a4e34bc69485771a4102ee047828b04be04a40098d4707d60b52047c3b90252095412d80bb049a241c01a823506ca02ec04783b9025203142bd80e509ba137c07b8169102608cc4a240f78af6160c78788ac818b023c0558129063e043c062800102ae0dc2062c255011e02ac1dc831f0252043c06280c30252043c38183710c560f8c3d740c58d8e3b3205dc08f0156096c12a81290bee28e448384e3006a3a7411a408f84b6095409480bb0bee241c01a82350c3211e423e845705160a341dc825f07e6023c02381d9030633b44508cf28177186412d82550772097c0948075056603dc00080030176070417b80c5006a0ab4045838b008e08cc01642b380ea096c12f853905a6034207bc619077203dc156825b04aa04a4241820b006e26bc0af81c1021e0bdc2ac8035010e204c1158070855b098c12d82550252093424789070b1600d41f9823481ef0ee403a861904c6096c12f8129055a123c15980f705ab0134169c23503f103de30c8129071a0fbc01b815b0fb2043c12480f701a50ace145800c85633c3469742ad87721864094858b0906148a155c239047a170a154c5830af60a9e289862a851b0a3402583b900ea26c214fc129052b030c087429182d200041b842358252012411a80d0849b17d412681c182521c0c3ec855d0a26160c29885330c320124061801906e101d609484f9060201d43ec855d0a2614c4299861901a20b1c12d81ed038200d42cd877312150a36009804b04ae2334331825700961bda12bc5f70252241c12b84a48517097c084403988e604a4286810509521b5c01c817682071864163810306363af419089da8513091414882428507006441740e1863604a430c8361064214740708094850304a43ba82bf055509fe779889084e30b44169425784b60c0412a87a313b502162e5856f146a1b2c1fa892d05d6021410c42298d7a077c114410d8cf623ca04ac113012a0432127cd410802351a123c2451b7909062c58653044908b600a81c584a60a7c2f8888f04a106460e28bf103222f82111c5dd0791087e0ec83fa840b08142fb87e30b420d5c42582d8840b081400a421d9206087411284cf086e0edc45e8a6e843b1cfc398865282e707fc00b8bdf043a033426081ff002e2f7c0668173133d033600281ad02f6033210ec01717be06b41fd89b501a908561028852812305ec47b8467012108461358314841b16a40d787c70622049413a41ff981607fc00a8421029a304c60c85a3000a083458c8b7f07b60814429876b17fd08360ff8015041a1084762863317d606b446f82050f0a2fdc13a870d0f422f52106c1ff002a1084468841712d90816129829f111e3c5a015c5a1005507fe0148bde83bb094c0d482670ede09943b0819a804f08fc01341db825a33d20e4c1c919e9074e00b831c83930d5409641a5821233aa0d0c7331aa9067635c8c2683271a6c1bc412d82fa0424096418182fa0422096cd35004f009c4078d46804f04b401385ed0b92060439e8d3a8303355409681811a9e152447c8cb2830335542e4891b1d89009e0138d4118c6357c09681931a7606046aa8d5f0dca2e4c10f81731965064e6af81630303353c0b8c4a11221058e2f7886b1aa9052e3498d36804f3504096814b1a76009c6a781631abd009e0be84af0b0e0b9c23e8026829735546af8d41025a052c6a7816383ca001c5ef414b8b0e115c450412d82fa0424083cd410b563572025c0210b5e25c402582b2820b04a4254850d0ad9040e0948001000e0a02066c1a10de9031609480d10092022c2ea406f80c2022443c810e809725e4714403984aa14341a2825b02521b5c3818379006a043c253808700d201ac0a1810680530d54010c4f7002f22040108381007201bc04c8365002e06340aa80c50096171c0c281810c0e052c42e853d00521abc26a813e805305542e386ed00190086440803900de02641b080170b4e00840258185108a03341f58029126503361f58e8109020884243804d080e040c4188a1280ff0a9c31f406f9102005c03785cb11a200e2037c017007220ec09689b10b5e38a45d689d91c69005e00b810480ab0d3428f4017802e231a025c5a7136a062a00bc0170b5e37ec440803906a238a200bc5af00960154440803901320d942d382210bc601bc2f3864900fe1a5c03b839f0c7206741538b55002e323a04cc2670b4e0bc40db855280df234c0dd879f076222f404c404b80aa16bc02580cd035e16b401c8dfb1c5221ac0b8404b832616bc02a806f03e2234c71a80390b4e07c448b82211082012c1ea817b077e139c302406f8b5e0154096803902f6058c6c98d8900de232a0b1c0390b4e088421281630bca192434689d30205064e0968055019a00e42d3826d0f8e03e44d08a68819b0c94096406f8d1a115c7864055918e16bc02a806f019a0f6438f860482e31c841a88e24819b2eac3908ba880df16bc02a80390bd20cc202ac84512ce231c2d7806f0072169c02a8bad100a3b0471a40998c16170a007c00f03d6)) (q (ReplayFast.packedGroup 6 0x4c00a801f007204a43ec810f060e0bbc17d870b006a08d40f683ef105e0a0c42084c7018e29bc0cd81da80cf01b400a801f00c6019c0e082ef000e0a14094820b0072057c03081b31d1e0c6a036c063000e00e400f8067002a002400981290002043c385837100da07c40ed406d80c600e4004801301a20e340b581da80cf1b8c18380690fb1018e00a801f0252018c036861900de21343718147060e03e438187d904d213f4033848f0092162c1f9406f80da186400a8039025201e4070810b05de0bec04a85830a7214c424580d1046a043c3628035059201ba04ac015012a0054036861901c2042c17d82ef003e04a40f6803504d2123c2c5870b07e6043c030804881c301e4036861900c6005400f81290c1a036c153409581a2023c1f9407980da18640318015003e04a4000800500f2070417d807b0552123c134803503da03d203dc5790a6218aa036c015003e01b403d80010506039c477807901c2070203dc063002a007c094807b109a036c31585130e1618341b8407b80f607cc0f68015003e041404a80eb02050256082809500c601b403d81ed037e0b3c00a812900de038c087406f80c604a41b8815f00dd042e00f87030fb214c4318410580f607b416382fc82071c2c01a82fb0e0501be030804900de1b8401b84330b85038e00f81290e1602ac1b8407b80c6005409480d1011e01ea04ac063002a04a40f880d1011e0a0c03dc3f300df160c29c837080db04a40848009140e07c4141860680c701b40318003002a007c094861900de07b40f9803504d2001c3068525091d01be30c801501a2023c29c83f280db018c00a812901c601b41778035046a07b404783f30a660a52036c0c30fb1018e17d81bc802b04a42e58063002a043c75389f90ace104a00ac0630b9601b408581d70c3e244c1a98015043101b60368a3503e203da016c04307a600b2036c7d905f60b442e582790a0e018c01c8129039620bc068822f07aa0fac0a184c7006a160400280e9059201b427085af048d01b627082451a61018e2a085cb003e04a400080070f0e01b440a806f0fb201ec03181cb008d01ee49b8a3480df01a430d815080db01b4087401f807204a400f814d0a1a0414381810f06922594036c06b1d4d007e01c8129003e11e4239847f00da01bc023807b02ba0254094801f08f211cc036806f008e076400481f10206060c06b410380da01ec0ae8129003e11e4239806f008e040c381832303da00d418380090072001c14088810bde193c3f641038252007c23c847300da01bc03d815d00d2011c0048039000e0a0423f844b0892186c08181f103ae0ae431f888103b5040e01c8095812a032613280fe812b183c2ea407b8252007c23c847300da01bc024804700721f6430e810f0e8e01c40e5834712c901b600f847f007204a403d8103026a01b40248235011a007400d8ebd0592178c2e1406d826a040c27b807b0006007c01c804300da0254064812c812b1e8401c80950646258204ac129012a0d843bf40c980f6007c09a804300da059c23e84790192000c01c828102520fcc2be862b0896112431f888080db11fc23980390252043c281806d0156050209ac10300f6000c00f847f08e611e401c8129105e023c09a801d006e140c1bc870302ee0c8422a82730b3204ae16485c0820701ec00f84790252040c068808f026a1dea081c0c9002e351c03d87a1003e11cc23c8039025207c410884e30a0600dc046893480f7032400f847308f211f4094800d01b600dc04781d90206005c6a381f503e207dc095815900f61f620acc159139d04ae6908d29166615346914103803e11cc23c847d0252036c01b808f01ef07640c184f681c307b40ea40c98016001400a87a1003e11fc239847908fa00e409480db006e023c0f881f700ea1dd436280c4811f20bc21a80d0803f00e4047810301c2186422080c906fa17a426c801f058e0fe42ab89310975023e047812903e23a3c137826b035e034410685930ae5023e30c82c711fe00e4094808f105e0344141823d07aa10d43ec810f09a6259419084e308820d9418d8607002e032e00480bb877e351a047c619058e00e404780bb0012040c00384050daa06241fc85c0817718641638129017600540c280ff0eea03163b9819a8177023c01c832903b2186400680c301921f6422082d10636005c0e38d2a811f23fc01c8329062a138c30c8129000a0004001801900ea0d940fc8017126a351a03ac30b012900e6145808f00ea095c01c8d470096366201cc0750a1a00e451c407581760c0403a87d913e205440f681f306a6059205dc0c504b602ea062c08f0516097c0628d47009633ec6cb8d791b2a0d541468d9e818b05a406582390516097c07b87d902560b4417b84f704c6356c12a8035046a0f5406282331a72233c6a6423383be15c469740f784aa096c131824d0c3203dc41780d100c20fb4247857b09ae13541658233006a23b413b801b0b321702119c0f7105e093430c826301a20fb424784d509ae0aaa07bc24d0c32098c12d825f03f203dc11a8233046e13ec2ae829f091d093612f825b04aa04a406186c7047a07e407b8365046608dc30d8095000210142e1423d818604a4417828300c2181c75783650e8108e609484e30e06043c17682f70176093441780d105220fb4030825504c6) (ReplayFast.packedGroup 6 0x356a01cc3dd11e200e46ac4097971e0f7469f4095804e003c1ea80a1029602546ad845d0ff90256001800f07aa065c271843d0b9605541978446801f009c04a814b0126009c04a814b001e001c5ef80b303b2172c2d487db166a1c3c5c9400f801e003204ac095004e000c2e582b71ab616ac1378155087a0cbc3898c28812b009c04a8097013b0adc6ad40978b96234204ac5ab0ed62cda007c00f011f001c631400f8002003c0a5808f1ab6199c59a408f8b96055400c400f894202c401380b303d6172c04e85a90126003409980af011e089c0dc800e811f357c25e8cb2804f009c06b408d9052351a007c899001d022e2f282cc8113168c1044087849e2f7a03dc5a10fad01e607d810880eb06bc0924073802e351a038c009045901be74083eb068616ca036c37306d607f43f5406b940e168c2e5813307f606b42de80d9059203ea033c1a70315018e0d683c9103e16f2030c3c909b616f2023c009042e0d8c13a404387f6042201cc1551ab500c614785ef0e7a16a412c8011006a11d40db818b046e07ac528803703260de428085cc805b1ec461380b1077200b469a870d196623fc22b8d5501461ccc59a80ef09ed00b62d58d5d005a068424e402d81e232cc3a587b1184e17cc12982590022115c0518e79166a06d45c9401f8f6205ec2f983fb11b606b42e48785129e0c4c13a82210bc6006e16485bc8033220408340158032007c016808f01a220bc00a803900c614cc01b855d0fb21f0c4b2836500360a0c02180968037007c01c801500c600b4047801901a214cc01b855d0fb2006c3e1832104e6141c30c848d07e50066016801b007215ec02380190fb2018430c84850c1e00c453588ec80c300643ec802d00c10066023801f005a20bc00d801500721f0c190896504e60d9424288ed00321862023c01f005a006c00a8039008e276c30c87c3064212141394063803e005401c870306420c52023c4dd0156006c01c802d13b60c8409f831a803f00b406883d50036042400f8511005201ea00fc129021e1c0c179802d003e018c00d802d01a200e4246838d071609cc162812a803f04a4087802d008e007c031c61900c30b1c11e401f8e060bfc1798129021e00b404780d1003600e429c801f04e6121401b83f30ace1a9a00fc02d01a214e400f837304d223b4247857b14d5011e094810f005a0184417404380023c6a018c36306c2006c01c8272805b006c07b401d9a8e2f7c12783bc803704a400d801d021e0574064801d0e0604a400d810f02ba005401c896505e6204c4e7401d805a006c00b84e3003a03441ea80ca803b00742ae87d905a214242bd802d0036000400b8015003e04a40ec8009000e351c1b88457038e0ac4693401d80360004094801d0b0614c40038370803b0074068801b0086021c016801f0a260994039830301fd007600d8043010e00740168001003e14cc75d80310a2609ac3f5830c80870074016801b000204a4024853300da0fca00ec01b025202240248429003900b600d81290086141c01683e70bf900b6021826b0059010e00d8015007204a4087821100d61a9a016c01b001200e400382810002005c09484fb006e1604132802d009203443c3806101fe166c3ec834b0c7e041a016c01b0012005c2888039003e09940948581000e0a0440a801d010e018401a87d9069621c4083401d8252011c00d826501fe05743b980708037005400f80390252018c033801b008e01240fb83150a66010c1f9801d0a0e050c0748185005a1862021c5330afa0f9c289401d8252006c02480150072019c02381f7062a14cc0fa806307e6141c0a18581003a03940ac87d902ea034a00ec1290036011c00a803900ce07dc00680750eea0614062401b803610d40338015007204a4135801d0016001403a8365012d007600d8435003a000c5308096803b006c02188d30019006e0338015003e00e4068823503ee0c5400d8097087616142be8439085e144c1e78597030a16fa00dc0d1046a023400e801b03120d6a033c12900ce01bc024801b00f101be1ea806f03ea019c00b800504ca01cc381845b00f7138c05d407980de019c001812904de018c00f8019003a186403d848f09ae06242e0406f80ce000c094882f01a2023c14182650036022c30c818b00e601ec22d8eba80cf018c094806700de160c2c5837b00f218ac28883f280f304a4037858b06f6160c0338265038620bc420818b1d76104c353406f80ce04a403782650386034404780370a7214cc30c823d021d01be031801f02520dc4315853112b5019e03181290a12043c2b386a701b5018e2d4826b00c6019c098806d0a121c0c17f826501fe00d40b682f080db04a403681b3006e186407280be80db0fbc0248439029d019e2d4826b04ca06d417f870309fa14241d5839312ba0e42031c26b002a00e418a806312aa141c0d14063836200e42d4826b002a007c0e0830b02520c54067857d06f60f541a3877509c6005c53280ba802b007c094801500c6019c036848900f21f64087830705f601bc28940798072018c036807902b606cc2ca81f1002604b427b407980ce018c00a801f025221340e082fb082201be2be806f1d1e16a44a982e5108101be27b8063002600e4096406d80c600e430c82c700da030c363823d050a06ac0f9831a80db1864163806300ce))) (q (q (ReplayFast.packedGroup 6 0xd943e54091805a04240d685a300520fec3c2808f9df61df41214051805217bc028408383c20f7436885d9073e088a032c005168a1aac6d740518ed62d12026c10911d200de532852d07f5007e00f8bad010608fc014814d006e005416e8244806f08fc05f8083005a0014004808f009a143401b81e9100e0f342cd855f08a6104c265847112da12ea01bc083009a00b405f800900ca08fc4d083e70a1a16240898115008a04bc35687eb006e09d423889fc809b020c0168005047e02fc004805f029a00a416e804d00a2138c05480911d0a30240b98c1d0ae23042048c07519b901361f3804c80a3020c01680050012019410983d50122115c041823f017e00b40028009011e05341c480508123020c11f802d000a02fc004808f00ca114c227859b02fe134409e4065800a13cc15e87b9089d013611f814d00520b742c28065079a138c048804d03b2071c054c02917ca3a1465c4091865604da032c58500ca10bc28d408f805202441f580a90936053c109843908561f544eb4083805a02fc041817b042a031a041cdfb0052363400f8083174e007c2128bb30be621ac5d54083805a001401680bf0106335c10f854e810700545aa8c41005a02fc02f8083043e071a041c2df04e2143c71a401f811e02ec2f9801f018600b405581ad010502ae0a680ba8107007c05d85f30106115c43686e91c2d020e04180bb018a00b400285f3005e08fc01488ff08a6114427a818b0ba204e44a74083817600b406280b30106062c0ec80ab0a9e23fc66b4083835a00b200fc0bb005a0314084801f016600143e98df9169e020c6fa40c7804e0fea062c08f018a168c2d08d02818b02ec2f9808f0b46030e0a6886d1a0d02fe084802c803f02ec016823f003d02ee4ac80b380523632057c4570dd1023e0c0802d805a023c025802c80d7357c212806a805b00a4695802d029a02c2016c0af005a3502057c05f050e02bc0168edd002e092c71a40af805a00a4691808f805226c2016c08f0b5e017c6a380af0b4200b2058c4251abd02be6a3869302c60062047c08f002e01aa050c70d196500b6212802d1abd023e014805d0b5e060c03581df1aa901ae0148d2a80bf017c64b806b0212023c0a68075194501e60a68d5e80bf01ac002805f191e01e41d28723193501e603c8993191d01e62f7807900bd023e0148c6e80f321ac64d405f80d6017c6434075835a168c15a401f8b52007a02fc05f042a0482035c2c118c5017e64785af0212318a028c02908360912014c00f002e13dc014800f0b5e01e2014c029007f003c00b818f09ed00a6007888100d600fc00780510052005c27b85af00be0e040bd82051c6a1f9c0cf887e80bf17bc01f800f0b5e269c422403f801e220404285cb02a601d4007803f00a200a42d7805f011e324464680dd18f1023e02880750a4201aa02fc05f1ba901d603a8084807f003c46380a1001e00a42d7803f00ea023c6ea40a7801e004c03440a1810a172c0078149001e16244bd408f801e16bc41f8085007e373a042c8c7001d01e64628c0a80ef22040074069801e005c27b80691c5201dc0c686e5033e060c5d68b5503b2021203bc06b00eb003c00b880f09ed01ae6e780698b5e003a008c823001f003c0348075014200440348075014207bc0078a0700ee01aa03ac00f00ea0364034407580ee023c03a800f00d2281c3f58321006a0bd413a4077801e01a4503826700ee05d403c8035041e299203cc26d00d101de03b800f00d2099c0508079039a09840d6819b04fa029a055c60b0145029e12180d48147089411d85bc8143023c034800f031606540e8409b852e0a8c01a409786f212ac2ad4077801e01a450381ad126201dc04ac4370bc5023e2d1806880eb01a4132826b04de003c0348a0700d700d410783fb14ca0a9401340698212003a013c0110b4606b4481823b048222f200dc58b0ca500462d1801b059208ec112400f804e004400787dd1abd004603481da801f00440078d4706323502034c011001e009c130806905b235044e88d4680d301a401382610bd60c044ef825d01ae03e44978a0e80d32f7c00780111a82351c0bc8074804f009c008c0111a9d009e0138069001e021c6a387a7004e32ca034ccb31a82003c6a380070cfa318a013cd41001e351c013806917be01ac03ac1e51abd01ae6a0800f1a8e009c0348bdf0802195a034c00f1a8e3504003806b1abe0c1c3718069022a138c4ca83bf07b63182035c4e7132a318a013cb9300d6009c0078d471a761c846aa402780d6026c01380d700ea073a035cb93002a309a013c17d1a82003c6a3802713a20b62013c02709f205f40e440279a82009c0078d4700d610040478bde80d7003c6a387451abd009e0078d471abe05c46a040119a82004400c86930bde3554007886b1a8d004601385f702f6356c2d08010804f00640ed85ef02f6356c2d480119d5a00446af8d5508ae220a007c027001e05346af85cb003201ac0cc81550d0e138c6ad82d10ae23552035c00f004e172c00c832703b5003e00780271a9d00e62d18108801f009c007401b8352006a013c06b0211003e00781791abe009c2e580a71ab6230c33d8d54804f003c0a585cb0b423a2c00c400f9a6a009c0078d40804f172c01385a30fb60f54050814b012e16ac04a8039160a2e541d281550966) (ReplayFast.packedGroup 6 0x4c10d8d4e804f0054009800f0b5209ac11082650f7a01042bc802900120fec088826f0e2e00ac01381ad0af216a4152869914ca223c1a980a3081e00b42f68671016e18fa016c0030b9a047c46d86270ad500ae74080ad067900a600185a9008215ec2bc826504d61ef41108015002609bc6ad809310f600c46af801904be1a64014806f1d02166c22b802b001a101c1af802d0c6d0106110805903661c9a018c019012609942d4826b0f7a088400a85ed0d2e01ec01881e703561c9c02c802b06e201140208a6f001a16e40b08edf00aa02d201dc0031a9d00c62f68697036609bc244887b08ae004c12f8d5b001e00c42ab86711d6a00b443240318d2e004c1378d5b1dbe00b63208600805712c403f40298006003c03e811f104a00a42128cab1a520b8408640298006209408f800f1a3e003c03e802911e619ec699402985be0b8c656401b8b4606b446d88df0fbd000e001801b1e2e00b400c801b000600a478985f7012e00ac2cf89688057006c2fb8003012e3c5c01482f91e26216401585a1110a2414327803104f500a6014803b0b9a006c2fb873d005700ac2d7803b0036351c6aa86631a7500ee01585af0036000c6aa803b1ab601e432a867b028a006201dc00300363c5c0a6808b003100be6af8983011619045188d5a803700ac024802f003605f40848d34803700ac014805d0076000c01b801b005500ee01580490085006e024802f1a69000e017801b005234ac00d8d550056000c399849c805f16bc0154003803600bc0018253007600c400c403b803600ec0174003805e006c0018259067600ee14e80188007006c00b802b1aaa34ec0018b92805f005c00d80630055006e017810900a2006c10a8299035a168c15282f1005601246f4803b1b850146084815300a225b420b80cc80a300ac024802f01a900ee0018ba2805f01c401d402b80a200ac017806b00550146015805100e201aa028c02b003605ec015810900a2014c45e83fa80a706b400285a300c1014601580530212015c161805106ca002c15740518056042402b80510035015e0d685a3065a0892028c5e904da182c04d805f08a1006e08481ad0b46009c03382bf1206014400d85e280a700ac01dc29300760422028c903012a170201dc5a3000a06b4130821c805f3c5c016c10904a6223a015c0291b1a012c6a0401f809634d2001c0030de600bc374846908ca000c0f083dd005600ec01e831702461b6429580528007000c00f84e3005600a40288829005a143465d402d805200b46b440518b5e138c015802919561434046401f8006138c00f850d0b5e20a401488af00e2351a00fc02b005216ac65e80710d6d000e0578a3908a61bf400f85ab07ba000c028401f8052007c45c4043805235ba017c029008636cc02b8457151a015c23f804300560e04014802f0892016c285850d092227ba02dc02919be143c2d5811b1b3900be021802b005e016c0148d9880b700a40248cbb1ade05341d385ab1b6a0924045405787ba0e1402180291b6600a41cf83a507ba1c1c37280df005213dc00b80051a55010e1ee81e1007a1ba4367804305761d3429583dd0076014e0f083df0bb1010e0f083dd0076176437986590cb60f741c283a30d7e020421386a50a5205bc02b805307be1cd438883990aa900ae2d580430016010c02d802b00ca01cc0388e6303c2060c0418d1c80e7007c02d802b0212020c6f54065803e010c02d806500e204240418de880cb17cc0218065029a21b472240658be61ba443586ab08ae149c060404380ca016c015804b0086357a032c06500b700a42d78d2b00e605342f9805b011201c404880730be616ac0434089805202246b6409180e617cc014886d1b2d02264358d68810f00a44358d9c80e7016c2d7802b005235d46af807110c5016e2d7802b005201cc6d88d5f07ba1dac02d4073805216bc04381a50be621b4016820100e5021e2d7802b005205f40848d5f1a52010e1ee85f3071221b422b85271a8d00ae0148043005621d404385af0b56002c6964087808600ac43a804b027616ac0058d588057021c17186f3010e010c015804b001634ca015c089002e00aa044c087021216bc5718cf2810f01240218029010e042445940878052005c0058d1e808700a400f80431ade007c171804b00461fe40ec81e119fe0fec6994043808600bc014808701220f7405580170ed60e14599839f011206ec2d188d3046e16fa055c043010e024401485af0dca33aa048c0290e9d021e17186f300cb012c6aa404380e2019401181d9008501962d5802900c901ae0168dce80c700ac69a405f8afa14ba024c5af005700b400f802b00062cd2015c02b074a007c016801913020e1a015c0490b5e00b402f8d3b02f600ac035405f805a351c043801f003220244ee4049800e007a016c00b003f08fc014805f005a04240488009003e17bc00285a3035a08541fd81110f0a07d43358a650462011c00a80630092045c056845309c602ac016823f02120244004801f035a0fec3358a650b461e1401481f50462011c00a820303b207fc0c840ab820202a601b8cba80c7168c74f806280731ca4178401f803e16ac01c802d02120fec05585f3015102ae0148db5084a39a2054c1ad004e028c305865108a6114428084ba807300e4016406d80da29bc3c289491df6)) (q (ReplayFast.packedGroup 6 0x66003818d001e002602689ec800f00240c7800680130084003cd41000b16bc00780071a56000c2d780071a9e16bc00380051ab600242d58001184e118436087bf09320a22002c0070b5e00046138009003a001400385af0032351c4e8801b0b3e16ac18c8d5f0bce35746598d55005a249c3248733172633d41108099048a09fc28c869705fe09c408a863918c6158c0ab82ca803b000c00385af1a9d006600185af0002001c61380091a9e16ac6ae800f1a561ae469d85a1124602c2004c0070b5e34d400c801b0b421f8400480070b5616bc6ae82a1006600bc6aa4019800e16bc6a380030012001c2d785ab1aba353c69a89d106320a846598f131abd002600385af1a6a001c00c801b0b42002400380050b5e007c6a389230006318c6a785f1003a1b0413e8d5b0116094200fc0050012001c2d7803b13a20c646af801d0e3632ca00ec0031a9e1cb4631401b800e16bc0008c270006001c2d78d4f000e16bc35c8d3a8013001c2d78001184d001e08480010b5e003c0038009038a005408481ad038a168c01b8299054a0fec178894e8013001c08485a3035a1e14004825304c2046401a829b006d0026001800700360424004800b000a16ac000801d1bca30e45fc8c830942027c16b8995017a045c16884e30226332200ec04d000d006e00185ab0002315470886b910dd001e2d7800f0b5636d40018007021216bc0078001038a002c00a8c2b1ad6319c3608d70800f16bc007823f0b56001c6da8015821206b4005823105320a94136883307f5001e11f81090b4606b42d7800f000200240058785062609d41b1821703b9001600285af166a000c00285af1a9e00142d78001033a001400385af0002000c2168d3a800f0064002c5ab0212001400381c516d5001e00285af001e2d040848005000e16ac03a801516d604241fd81ad000217b44da801a802b00145b64007800a2d32000c007002a0004084826b07f60634007808f02110006000801d003e370a00ec01d1b9e007e1458006803b001c084825f000e042413780031bc60adc6f6401580060074003810900020054137825f003e008c65f8cc1198e2cac3338cc28047009c00fc007031a003c00080230e1a35fc003810900461c34005826f031a003c01280b9003e0adc63840258006001c011870d031a003c6d140238006001c084825f1bc6001c014810904be0634007802504d6168c132803907f60764137802b1ace374447880230fed00ae0c6800f021216ac15b8d711be60a9401b4029800e042412f80011b85009600180070212097c0048001004a00a40158bf31b7a370407e8dbe8057000c01480070212097c137802b1b92375c15b8dda8057000c00e800700520094084825f04de00ac6e58b4b0a9a3782015c9d10c8d00a60018007031a003c0848009004a09bc00a80010e1a1d740148beb1b32013c6d1402980062f8c6bc80fd1af50096003810904be002400a800119be0094013c015000e04240c6800f048609f40544025800632fc6608bd1009e330a00fc0b90e1a31aa00ec005000f001c00b84f70306001c1aa801d0b5e00046fd80191c6a012c6c6801f1c3238a40f183d7175a00543f38cd6803f172c46081551c6100760018605000f000c6a78007003a003c01384f6803b00046a08693056e09bc6ad4007801e34ac0038d3517260054050400784c60004003814b0006001c6a0809d1a9d001e0018007000216bc00e82631bf6181446388431c61007613180030002001c2d780171bf6181427b8bad1c620d5400a845d004a38d2003c019000e003c00e8d2304be33bc3998d3e803b001c000814b000e098c6ad82b70006001c0078d2704be3534399811c800f000c302804b0b5e363441e85af05b602940e985af12f60e8471a4001803a00040038013003e00145c7800f0de2348a00ec001003e0014009802919dd000600f809309ee007c3cf84890762061c21183d50b42004c007800703f6001411480191aaa00ac4918001003900ae6ad8d5f0d1219ec44683970732225c37c889a8053024c00fc01f02120fec12f826b000e004c0078efb14ca09f401482431b9d00a6001801f021216a40d683fb0026003c0038949046e16f4320826b1df6299413e81d90012097c137802916c6305c0188bb88053004c0078007003e042412f800904d60fec77d8a6504fa11b4009800f000e007c084800b04be09ac1fd8efb14ca09f401585a9035a252411b85bd0c820f241d680290c5a29440ec80ed04de01040188ba3170a01d438688fb09422f0c5c382d1007a081a020c109001603b412f81ad0b522c9c5a684a100ea1c3447d820716da2cb4168803d81e609fc33840318e1e090c1ea8ded122a079a015c2431add00a608485a90026003c12f806c803f006400980290056035c12f85a11246357c0078d2b084a007a015c013005200ac69a825f01ad00ae009802b001e34ac009870d196600b66a38d550de607841ed82d1007a239c1df4029800e004c0148b928057001c0098b928053004c00780278de234aa003c027021200540098cb3004e001c08480130b4208840148d470dce0fac74080ad06f5001e0138109002a004c6598003000e1684020857b0af2009c08480130052351c1f58e81080e0f3422b84e30056111469e402b8006353c4908c628053000c2d080270212) (ReplayFast.packedGroup 3 0x5000604240004003802e350400180071b9d000e1308071018d00066a0804b1362003c000803f113d00060078001002600440048001001e01dc0018013085900260048019010a002c03b88930002006400480850016139c00781790026005c0c685a1024e18d410d800d003638c2005c1791c6900260538001800600540058009010a003c0008e290e42208a00dc4bf05b1006600180158c0a003a005c845001d00260008068800f001c08481ad0b460634007823f00020064005878503ba09d400a80088033001c0c6800f047e000400c8015021206b42d1818d001e0fec3c2822b008d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29479 : (runProg 6 (evenMask 217) (s29479,get4 s29479 0) p29479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h55 h57 h67 h90 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u26 := (R u90 Z1307 90)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u182 := (R Z3810 u194 194)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s29479 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z5137,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R Z1147 u118 118),Z6254,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1990,Z7134,Z1990,Z1990⟩,⟨(R (R (R (R Z2970 u26 26) u50 50) u57 57) u186 186),(R Z7743 u118 118),(R (R (R (R Z2970 u26 26) u50 50) u57 57) u186 186),(R (R (R (R Z2970 u26 26) u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z378,Z5459,Z378,Z378⟩,⟨Z1363,Z6466,Z1363,Z1363⟩,⟨Z2176,Z7350,Z2176,Z2176⟩,Z3177⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5784,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1509,(R (R Z6700 u55 55) u119 119),Z1509,Z1509⟩,⟨Z2333,(R (R Z7518 u55 55) u119 119),Z2333,Z2333⟩,Z3617⟩,⟨⟨(R (R (R (R (R Z907 u2 2) u17 17) u26 26) u50 50) u146 146),Z6054,(R (R (R (R (R Z907 u2 2) u17 17) u26 26) u50 50) u146 146),(R (R (R (R (R Z907 u2 2) u17 17) u26 26) u50 50) u146 146)⟩,⟨Z1712,Z6900,Z1712,Z1712⟩,⟨(R u112 Z2476 112),Z7649,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4799⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5185,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u32 Z1215 32),Z6308,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),(R (R Z7169 u55 55) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u51 Z3017 51),(R (R (R Z7778 u55 55) u99 99) u119 119),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5505,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1402,(R (R Z6520 u55 55) u119 119),Z1402,Z1402⟩,⟨Z2204,(R (R Z7393 u55 55) u119 119),Z2204,Z2204⟩,Z3264⟩,⟨⟨Z680,Z5837,Z680,Z680⟩,⟨(R u96 (R u90 Z1546 90) 96),(R (R Z6760 u55 55) u119 119),(R u96 (R u90 Z1546 90) 96),(R u96 (R u90 Z1546 90) 96)⟩,⟨(R u48 Z2350 48),Z7568,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3760⟩,⟨⟨Z1001,Z6104,Z1001,Z1001⟩,⟨Z1819,(R Z6987 u118 118),Z1819,Z1819⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7668 u118 118),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z4877⟩⟩,⟨⟨⟨Z288,Z5261,Z288,Z288⟩,⟨(R (R (R (R Z1275 u9 9) u17 17) u26 26) u153 153),Z6350,(R (R (R (R Z1275 u9 9) u17 17) u26 26) u153 153),(R (R (R (R Z1275 u9 9) u17 17) u26 26) u153 153)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z7261 u55 55) u99 99) u119 119),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3052,(R (R (R Z7808 u55 55) u118 118) u119 119),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5671,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1445 96),(R (R (R Z6586 u55 55) u99 99) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),(R Z7435 u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3394⟩,⟨⟨Z736,Z5958,Z736,Z736⟩,⟨(R u32 Z1580 32),(R (R Z6825 u55 55) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),(R (R (R Z7601 u55 55) u99 99) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3863⟩,⟨⟨Z1042,(R (R Z6156 u55 55) u119 119),Z1042,Z1042⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7032 u55 55) u119 119),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7690,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z5007⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5303,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u90 Z1342 90),(R Z6416 u99 99),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2146,(R Z7327 u118 118),Z2146,Z2146⟩,⟨Z3133,(R (R (R Z7845 u55 55) u118 118) u119 119),Z3133,Z3133⟩⟩,⟨⟨Z593,Z5721,Z593,Z593⟩,⟨Z1485,(R Z6634 u118 118),Z1485,Z1485⟩,⟨Z2292,(R (R Z7470 u55 55) u119 119),Z2292,Z2292⟩,Z3510⟩,⟨⟨Z770,Z6019,Z770,Z770⟩,⟨(R u96 Z1643 96),Z6861,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2433 112),Z7630,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4743⟩,⟨⟨Z1105,(R Z6198 u99 99),Z1105,Z1105⟩,⟨Z1948,Z7107,Z1948,Z1948⟩,⟨(R Z2866 u52 52),(R Z7713 u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z5070⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5142,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R Z1170 u55 55),(R Z6276 u118 118),(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z2018,(R (R Z7140 u99 99) u118 118),Z2018,Z2018⟩,⟨(R u90 Z2985 90),(R (R (R Z7759 u55 55) u118 118) u119 119),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z383,Z5463,Z383,Z383⟩,⟨Z1375,(R (R Z6478 u55 55) u119 119),Z1375,Z1375⟩,⟨Z2180,Z7359,Z2180,Z2180⟩,(R Z3205 u118 118)⟩,⟨⟨Z654,Z5806,Z654,Z654⟩,⟨Z1513,(R Z6722 u99 99),Z1513,Z1513⟩,⟨Z2337,(R (R Z7534 u99 99) u118 118),Z2337,Z2337⟩,Z3654⟩,⟨⟨(R u90 Z927 90),Z6070,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6950 u99 99),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2480 112),(R Z7653 u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4807⟩⟩,⟨⟨⟨Z186,Z5203,Z186,Z186⟩,⟨(R u32 Z1221 32),Z6320,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),Z7225,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3029,(R (R (R (R Z7787 u55 55) u99 99) u118 118) u119 119),Z3029,Z3029⟩⟩,⟨⟨Z498,Z5557,Z498,Z498⟩,⟨Z1406,Z6532,Z1406,Z1406⟩,⟨Z2219,Z7409,Z2219,Z2219⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z702,Z5862,Z702,Z702⟩,⟨(R u96 (R u90 Z1556 90) 96),Z6777,(R u96 (R u90 Z1556 90) 96),(R u96 (R u90 Z1556 90) 96)⟩,⟨(R u48 Z2361 48),(R Z7573 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3764⟩,⟨⟨Z1017,Z6118,Z1017,Z1017⟩,⟨(R u116 Z1856 116),(R Z7002 u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2558 113),Z7672,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4903⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5265,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u90 Z1281 90),Z6374,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2110,(R (R Z7268 u55 55) u119 119),Z2110,Z2110⟩,⟨(R u116 Z3080 116),(R (R Z7813 u55 55) u119 119),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u67 Z547 67),Z5686,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 (R u90 Z1452 90) 96),(R Z6598 u99 99),(R u96 (R u90 Z1452 90) 96),(R u96 (R u90 Z1452 90) 96)⟩,⟨(R u48 Z2260 48),Z7442,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3433⟩,⟨⟨Z740,Z5980,Z740,Z740⟩,⟨(R u96 Z1601 96),(R Z6830 u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),Z7610,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3875⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6166,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1911,(R (R Z7049 u55 55) u119 119),Z1911,Z1911⟩,⟨(R u113 Z2725 113),(R Z7697 u99 99),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z5042⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5309,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u90 Z1349 90),(R (R Z6434 u55 55) u119 119),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2156,Z7333,Z2156,Z2156⟩,⟨Z3150,(R (R Z7851 u55 55) u119 119),Z3150,Z3150⟩⟩,⟨⟨Z606,Z5730,Z606,Z606⟩,⟨Z1490,Z6642,Z1490,Z1490⟩,⟨Z2313,(R (R Z7485 u55 55) u119 119),Z2313,Z2313⟩,Z3527⟩,⟨⟨Z775,Z6026,Z775,Z775⟩,⟨(R u96 Z1647 96),(R Z6877 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2437 112),Z7635,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4757⟩,⟨⟨Z1121,(R Z6214 u118 118),Z1121,Z1121⟩,⟨Z1955,(R Z7113 u118 118),Z1955,Z1955⟩,⟨(R u113 Z2927 113),(R (R (R Z7723 u55 55) u118 118) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z5083⟩⟩⟩,⟨⟨⟨⟨Z158,Z5146,Z158,Z158⟩,⟨Z1188,Z6284,Z1188,Z1188⟩,⟨(R Z2027 u119 119),(R Z7144 u99 99),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u90 Z2991 90),(R (R Z7764 u55 55) u119 119),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z400,Z5478,Z400,Z400⟩,⟨Z1385,Z6486,Z1385,Z1385⟩,⟨Z2184,(R Z7367 u99 99),Z2184,Z2184⟩,Z3234⟩,⟨⟨(R Z668 u69 69),Z5823,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1517,Z6738,Z1517,Z1517⟩,⟨Z2341,(R (R Z7548 u55 55) u119 119),Z2341,Z2341⟩,Z3677⟩,⟨⟨(R u51 Z954 51),(R Z6084 u118 118),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6966 u118 118),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),(R Z7658 u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4821⟩⟩,⟨⟨⟨Z261,Z5216,Z261,Z261⟩,⟨(R u96 Z1236 96),(R Z6332 u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),(R Z7233 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3037,(R (R (R Z7791 u55 55) u99 99) u119 119),Z3037,Z3037⟩⟩,⟨⟨Z512,Z5579,Z512,Z512⟩,⟨Z1411,(R (R Z6554 u55 55) u119 119),Z1411,Z1411⟩,⟨Z2234,Z7416,Z2234,Z2234⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z706,Z5871,Z706,Z706⟩,⟨(R u96 Z1560 96),Z6803,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),Z7578,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3829⟩,⟨⟨(R u116 Z1024 116),Z6130,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1860 116),(R Z7007 u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2670 116),(R Z7681 u118 118),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z4912⟩⟩,⟨⟨⟨Z300,Z5277,Z300,Z300⟩,⟨(R (R Z1306 u73 73) u81 81),(R (R Z6388 u55 55) u119 119),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7284 u118 118),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u116 Z3092 116),Z7817,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u67 Z558 67),Z5696,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1466,(R (R Z6613 u55 55) u119 119),Z1466,Z1466⟩,⟨(R u112 Z2274 112),(R Z7453 u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3439⟩,⟨⟨Z746,(R Z5995 u99 99),Z746,Z746⟩,⟨(R u96 Z1605 96),(R Z6848 u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),Z7616,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3879⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6176,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),Z7071,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2749,(R Z7702 u99 99),Z2749,Z2749⟩,Z5058⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5389,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u90 Z1354 90),Z6446,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2165,Z7340,Z2165,Z2165⟩,Z3154⟩,⟨⟨Z616,Z5744,Z616,Z616⟩,⟨Z1501,(R (R (R Z6674 u55 55) u118 118) u119 119),Z1501,Z1501⟩,⟨Z2319,Z7494,Z2319,Z2319⟩,Z3536⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6038,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1651 96),Z6883,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),Z7640,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z4762⟩,⟨⟨Z1127,Z6224,Z1127,Z1127⟩,⟨Z1968,Z7117,Z1968,Z1968⟩,⟨(R u113 Z2934 113),(R (R Z7729 u55 55) u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z5095⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z5157,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R Z1199 u119 119),Z6298,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2038 48),(R (R (R Z7163 u55 55) u118 118) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u51 Z3004 51),(R (R (R Z7772 u55 55) u99 99) u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z405,Z5492,Z405,Z405⟩,⟨Z1395,(R Z6498 u99 99),Z1395,Z1395⟩,⟨Z2191,(R (R Z7379 u55 55) u119 119),Z2191,Z2191⟩,Z3256⟩,⟨⟨Z676,Z5830,Z676,Z676⟩,⟨(R u32 Z1523 32),(R (R Z6744 u55 55) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2345,(R (R Z7562 u55 55) u119 119),Z2345,Z2345⟩,Z3715⟩,⟨⟨(R u67 Z979 67),Z6094,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u51 Z1773 51),Z6975,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 Z2508 113),(R (R Z7663 u55 55) u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4868⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5257,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1244 96),Z6340,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),Z7246,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3047 u115 115),(R Z7795 u99 99),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z531,Z5657,Z531,Z531⟩,⟨(R u32 Z1430 32),(R Z6570 u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2239 u99 99),(R Z7425 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3337⟩,⟨⟨Z721,(R Z5919 u99 99),Z721,Z721⟩,⟨(R u32 Z1575 32),Z6819,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),(R Z7592 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3858⟩,⟨⟨(R u116 Z1030 116),Z6142,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1871,(R (R Z7018 u55 55) u119 119),Z1871,Z1871⟩,⟨(R u116 Z2674 116),Z7686,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4931⟩⟩,⟨⟨⟨Z320,Z5286,Z320,Z320⟩,⟨(R u90 Z1338 90),Z6406,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2138,(R (R Z7303 u55 55) u119 119),Z2138,Z2138⟩,⟨Z3109,(R (R Z7828 u55 55) u119 119),Z3109,Z3109⟩⟩,⟨⟨Z569,Z5705,Z569,Z569⟩,⟨Z1477,Z6618,Z1477,Z1477⟩,⟨(R u112 Z2281 112),(R Z7458 u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3455⟩,⟨⟨Z762,(R Z6012 u118 118),Z762,Z762⟩,⟨(R u32 Z1628 32),(R Z6854 u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),(R Z7625 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3886⟩,⟨⟨Z1095,Z6186,Z1095,Z1095⟩,⟨Z1931,Z7083,Z1931,Z1931⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R Z7708 u55 55) u119 119),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z5066⟩⟩,⟨⟨⟨Z360,Z5427,Z360,Z360⟩,⟨(R u90 Z1358 90),(R Z6458 u99 99),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2169,(R Z7344 u99 99),Z2169,Z2169⟩,Z3158⟩,⟨⟨Z622,Z5748,Z622,Z622⟩,⟨Z1505,(R Z6686 u118 118),Z1505,Z1505⟩,⟨Z2329,(R Z7503 u99 99),Z2329,Z2329⟩,Z3591⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6046,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1655 96),Z6891,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),Z7644,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4775⟩,⟨⟨(R Z1143 u118 118),Z6240,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1974 u118 118),Z7126,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2942,(R (R Z7736 u99 99) u118 118),Z2942,Z2942⟩,Z5106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z5138,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1148,(R Z6260 u99 99),Z1148,Z1148⟩,⟨(R Z2001 u55 55),Z7135,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R (R (R (R Z2971 u26 26) u50 50) u57 57) u186 186),(R (R Z7744 u55 55) u119 119),(R (R (R (R Z2971 u26 26) u50 50) u57 57) u186 186),(R (R (R (R Z2971 u26 26) u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z379,Z5460,Z379,Z379⟩,⟨Z1371,(R Z6474 u118 118),Z1371,Z1371⟩,⟨Z2177,Z7351,Z2177,Z2177⟩,Z3181⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5785,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1510,Z6710,Z1510,Z1510⟩,⟨Z2334,(R Z7522 u99 99),Z2334,Z2334⟩,Z3618⟩,⟨⟨(R (R (R (R (R Z908 u2 2) u17 17) u26 26) u50 50) u146 146),Z6058,(R (R (R (R (R Z908 u2 2) u17 17) u26 26) u50 50) u146 146),(R (R (R (R (R Z908 u2 2) u17 17) u26 26) u50 50) u146 146)⟩,⟨Z1723,(R (R Z6913 u55 55) u119 119),Z1723,Z1723⟩,⟨(R u112 Z2477 112),Z7650,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4802⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5186,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u32 Z1216 32),Z6310,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),Z7171,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3018,(R Z7779 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R (R (R (R Z483 u2 2) u9 9) u26 26) u138 138),Z5508,(R (R (R (R Z483 u2 2) u9 9) u26 26) u138 138),(R (R (R (R Z483 u2 2) u9 9) u26 26) u138 138)⟩,⟨Z1403,Z6526,Z1403,Z1403⟩,⟨Z2205,(R (R Z7394 u55 55) u119 119),Z2205,Z2205⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z694,Z5849,Z694,Z694⟩,⟨(R u96 Z1547 96),Z6767,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R Z7569 u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3761⟩,⟨⟨(R Z1014 u52 52),Z6108,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1820,(R (R Z6988 u55 55) u119 119),Z1820,Z1820⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z7669 u55 55) u119 119),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z4878⟩⟩,⟨⟨⟨Z289,Z5262,Z289,Z289⟩,⟨(R (R (R (R (R Z1278 u9 9) u17 17) u26 26) u57 57) u153 153),Z6354,(R (R (R (R (R Z1278 u9 9) u17 17) u26 26) u57 57) u153 153),(R (R (R (R (R Z1278 u9 9) u17 17) u26 26) u57 57) u153 153)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7263 u99 99),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3075,(R Z7809 u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u67 Z543 67),Z5679,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u96 Z1446 96),(R (R (R Z6588 u55 55) u99 99) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),Z7437,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3395⟩,⟨⟨Z737,Z5962,Z737,Z737⟩,⟨(R u32 Z1582 32),Z6826,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),(R Z7603 u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3864⟩,⟨⟨Z1044,Z6158,Z1044,Z1044⟩,⟨Z1899,(R (R Z7033 u55 55) u119 119),Z1899,Z1899⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z7693 u55 55) u119 119),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z5024⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5304,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u90 Z1343 90),Z6418,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2151,(R (R Z7328 u55 55) u119 119),Z2151,Z2151⟩,⟨Z3139,(R Z7848 u118 118),Z3139,Z3139⟩⟩,⟨⟨Z594,Z5723,Z594,Z594⟩,⟨Z1486,(R Z6636 u118 118),Z1486,Z1486⟩,⟨Z2295,(R (R (R Z7479 u55 55) u118 118) u119 119),Z2295,Z2295⟩,Z3512⟩,⟨⟨Z771,Z6020,Z771,Z771⟩,⟨(R u96 Z1644 96),(R (R Z6865 u55 55) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),Z7632,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4745⟩,⟨⟨Z1114,(R Z6200 u99 99),Z1114,Z1114⟩,⟨Z1950,Z7108,Z1950,Z1950⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z7714 u55 55) u119 119),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5143,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1175,(R (R Z6278 u55 55) u119 119),Z1175,Z1175⟩,⟨(R (R Z2024 u99 99) u119 119),(R (R (R Z7141 u55 55) u99 99) u119 119),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u90 Z2988 90),(R Z7760 u118 118),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z391,Z5464,Z391,Z391⟩,⟨Z1376,(R (R Z6479 u55 55) u119 119),Z1376,Z1376⟩,⟨Z2181,(R Z7362 u99 99),Z2181,Z2181⟩,(R Z3206 u118 118)⟩,⟨⟨Z660,Z5813,Z660,Z660⟩,⟨Z1514,(R Z6726 u118 118),Z1514,Z1514⟩,⟨Z2338,(R (R (R Z7535 u55 55) u99 99) u119 119),Z2338,Z2338⟩,Z3660⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6074,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1749,(R (R Z6955 u55 55) u119 119),Z1749,Z1749⟩,⟨(R u112 Z2481 112),(R (R Z7655 u99 99) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4808⟩⟩,⟨⟨⟨Z187,Z5211,Z187,Z187⟩,⟨(R u96 Z1229 96),Z6322,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),Z7227,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3031,(R (R Z7788 u99 99) u118 118),Z3031,Z3031⟩⟩,⟨⟨(R u90 Z501 90),Z5558,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1407,(R Z6534 u99 99),Z1407,Z1407⟩,⟨Z2227,Z7411,Z2227,Z2227⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z703,Z5864,Z703,Z703⟩,⟨(R u96 (R u90 Z1557 90) 96),Z6782,(R u96 (R u90 Z1557 90) 96),(R u96 (R u90 Z1557 90) 96)⟩,⟨(R u48 Z2362 48),(R (R Z7574 u55 55) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3826⟩,⟨⟨Z1018,Z6122,Z1018,Z1018⟩,⟨Z1857,(R (R Z7004 u99 99) u118 118),Z1857,Z1857⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R (R Z7678 u55 55) u118 118) u119 119),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z4904⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5266,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u90 Z1284 90),(R Z6382 u118 118),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2115,(R Z7273 u118 118),Z2115,Z2115⟩,⟨Z3081,(R (R Z7814 u55 55) u119 119),Z3081,Z3081⟩⟩,⟨⟨(R u67 Z555 67),Z5692,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1456 96),Z6602,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),(R Z7444 u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3434⟩,⟨⟨Z741,Z5983,Z741,Z741⟩,⟨(R u96 Z1602 96),Z6832,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),Z7611,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3876⟩,⟨⟨Z1070,Z6168,Z1070,Z1070⟩,⟨(R Z1918 u97 97),(R Z7059 u99 99),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2726 113),(R Z7698 u99 99),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z5053⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5312,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u90 Z1350 90),(R (R Z6436 u55 55) u119 119),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2159,(R Z7334 u99 99),Z2159,Z2159⟩,⟨Z3151,Z7852,Z3151,Z3151⟩⟩,⟨⟨Z607,Z5731,Z607,Z607⟩,⟨Z1497,Z6644,Z1497,Z1497⟩,⟨Z2314,Z7489,Z2314,Z2314⟩,Z3528⟩,⟨⟨Z777,Z6030,Z777,Z777⟩,⟨(R u96 Z1648 96),(R (R Z6879 u55 55) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2453,Z7636,Z2453,Z2453⟩,Z4758⟩,⟨⟨Z1122,(R Z6216 u118 118),Z1122,Z1122⟩,⟨Z1957,(R (R Z7114 u55 55) u119 119),Z1957,Z1957⟩,⟨(R u113 Z2928 113),(R Z7726 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z5092⟩⟩⟩,⟨⟨⟨⟨Z159,Z5147,Z159,Z159⟩,⟨Z1195,Z6288,Z1195,Z1195⟩,⟨(R (R Z2028 u99 99) u119 119),(R (R Z7148 u55 55) u119 119),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R u90 Z2992 90),(R (R Z7765 u55 55) u119 119),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z401,Z5479,Z401,Z401⟩,⟨Z1388,Z6490,Z1388,Z1388⟩,⟨Z2185,(R Z7368 u99 99),Z2185,Z2185⟩,(R Z3236 u55 55)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5825,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1518,Z6740,Z1518,Z1518⟩,⟨Z2342,(R (R (R Z7557 u55 55) u118 118) u119 119),Z2342,Z2342⟩,Z3680⟩,⟨⟨Z967,(R (R Z6086 u55 55) u119 119),Z967,Z967⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6967 u55 55) u119 119),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2485 112),(R Z7659 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4848⟩⟩,⟨⟨⟨Z262,Z5217,Z262,Z262⟩,⟨(R u96 Z1238 96),(R (R Z6334 u55 55) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),(R (R Z7234 u55 55) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3041,(R (R (R Z7792 u55 55) u99 99) u119 119),Z3041,Z3041⟩⟩,⟨⟨Z518,Z5582,Z518,Z518⟩,⟨(R u32 Z1418 32),(R (R Z6556 u55 55) u119 119),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2236 u99 99),(R (R Z7419 u55 55) u119 119),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3331⟩,⟨⟨Z715,Z5872,Z715,Z715⟩,⟨(R u96 Z1561 96),Z6806,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),(R Z7583 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3830⟩,⟨⟨(R u116 Z1025 116),(R Z6134 u99 99),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1863 116),(R Z7008 u99 99),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2671 116),(R (R Z7682 u55 55) u119 119),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z4916⟩⟩,⟨⟨⟨Z308,Z5279,Z308,Z308⟩,⟨(R u90 Z1335 90),Z6398,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7287 u55 55) u119 119),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3101,(R (R (R Z7823 u55 55) u118 118) u119 119),Z3101,Z3101⟩⟩,⟨⟨(R Z561 u73 73),Z5697,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1472,(R (R Z6614 u55 55) u119 119),Z1472,Z1472⟩,⟨(R u112 Z2275 112),(R Z7454 u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3451⟩,⟨⟨Z748,(R Z5996 u99 99),Z748,Z748⟩,⟨(R u96 Z1606 96),(R (R Z6851 u99 99) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),Z7617,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3880⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6178,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7073 u99 99),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2750,(R Z7703 u99 99),Z2750,Z2750⟩,Z5062⟩⟩,⟨⟨⟨Z353,Z5414,Z353,Z353⟩,⟨(R u90 Z1355 90),Z6450,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2166,Z7341,Z2166,Z2166⟩,Z3155⟩,⟨⟨Z617,Z5745,Z617,Z617⟩,⟨Z1502,(R (R (R Z6676 u55 55) u118 118) u119 119),Z1502,Z1502⟩,⟨Z2326,(R Z7496 u118 118),Z2326,Z2326⟩,Z3572⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6040,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1652 96),Z6886,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),Z7641,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z4763⟩,⟨⟨Z1129,Z6226,Z1129,Z1129⟩,⟨(R Z1971 u118 118),Z7118,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 Z2936 113),Z7730,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z5097⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z5164,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u32 Z1209 32),Z6302,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),(R Z7164 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,(R Z7773 u99 99),Z3005,Z3005⟩⟩,⟨⟨Z459,Z5497,Z459,Z459⟩,⟨Z1397,Z6502,Z1397,Z1397⟩,⟨Z2193,(R (R (R Z7388 u55 55) u118 118) u119 119),Z2193,Z2193⟩,Z3260⟩,⟨⟨Z677,Z5831,Z677,Z677⟩,⟨(R u32 Z1533 32),Z6745,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2346,(R (R Z7563 u55 55) u119 119),Z2346,Z2346⟩,Z3733⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6098,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u51 Z1782 51),(R (R Z6978 u55 55) u119 119),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u113 Z2515 113),Z7664,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4870⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5258,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1245 96),Z6342,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),(R Z7252 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3049 u115 115),(R Z7796 u99 99),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5658,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1431 32),(R Z6574 u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2240 u99 99),(R (R Z7430 u55 55) u119 119),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3339⟩,⟨⟨Z723,(R Z5934 u118 118),Z723,Z723⟩,⟨(R u32 Z1576 32),(R Z6820 u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),(R (R Z7593 u55 55) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3859⟩,⟨⟨(R u116 Z1031 116),(R Z6150 u118 118),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1873,(R (R (R Z7027 u55 55) u118 118) u119 119),Z1873,Z1873⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7687,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z4932⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5287,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u90 Z1339 90),Z6408,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2141,(R (R Z7316 u55 55) u119 119),Z2141,Z2141⟩,⟨Z3115,(R (R Z7829 u55 55) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z588,Z5706,Z588,Z588⟩,⟨Z1478,Z6620,Z1478,Z1478⟩,⟨(R u112 Z2285 112),(R Z7459 u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3456⟩,⟨⟨Z763,(R (R Z6014 u55 55) u119 119),Z763,Z763⟩,⟨(R u32 Z1629 32),(R Z6855 u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2430 112),(R (R Z7627 u55 55) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4733⟩,⟨⟨Z1099,Z6188,Z1099,Z1099⟩,⟨Z1934,(R Z7090 u118 118),Z1934,Z1934⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7709,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z5067⟩⟩,⟨⟨⟨Z372,Z5429,Z372,Z372⟩,⟨(R u90 Z1359 90),Z6461,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2170,Z7345,Z2170,Z2170⟩,Z3163⟩,⟨⟨Z628,Z5749,Z628,Z628⟩,⟨Z1506,(R (R Z6692 u55 55) u119 119),Z1506,Z1506⟩,⟨Z2330,Z7504,Z2330,Z2330⟩,Z3614⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6048,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1656 96),(R Z6892 u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),Z7645,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4776⟩,⟨⟨(R Z1144 u118 118),Z6244,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1975 u118 118),(R Z7128 u99 99),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2946,(R (R (R Z7737 u55 55) u99 99) u119 119),Z2946,Z2946⟩,Z5107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5139,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1160,Z6264,Z1160,Z1160⟩,⟨(R Z2002 u55 55),(R Z7137 u99 99),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2978,(R Z7749 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z380,Z5461,Z380,Z380⟩,⟨Z1372,(R Z6476 u118 118),Z1372,Z1372⟩,⟨Z2178,(R Z7353 u99 99),Z2178,Z2178⟩,Z3182⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5795,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1511,Z6718,Z1511,Z1511⟩,⟨Z2335,(R (R Z7527 u55 55) u119 119),Z2335,Z2335⟩,Z3619⟩,⟨⟨(R u90 Z920 90),Z6062,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z6928 u55 55) u119 119),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2478 112),Z7651,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4803⟩⟩,⟨⟨⟨Z184,Z5189,Z184,Z184⟩,⟨(R u32 Z1218 32),(R Z6314 u99 99),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),Z7172,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3026,(R Z7780 u99 99),Z3026,Z3026⟩⟩,⟨⟨(R (R (R (R Z484 u2 2) u9 9) u26 26) u138 138),Z5531,(R (R (R (R Z484 u2 2) u9 9) u26 26) u138 138),(R (R (R (R Z484 u2 2) u9 9) u26 26) u138 138)⟩,⟨Z1404,Z6528,Z1404,Z1404⟩,⟨Z2209,(R Z7402 u99 99),Z2209,Z2209⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z695,Z5857,Z695,Z695⟩,⟨(R u96 Z1548 96),(R Z6770 u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),Z7570,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3762⟩,⟨⟨(R Z1015 u52 52),Z6110,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1822,(R (R Z6997 u55 55) u119 119),Z1822,Z1822⟩,⟨(R u113 Z2556 113),Z7670,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4892⟩⟩,⟨⟨⟨Z293,Z5263,Z293,Z293⟩,⟨(R (R (R (R (R Z1279 u9 9) u17 17) u26 26) u57 57) u153 153),(R Z6366 u99 99),(R (R (R (R (R Z1279 u9 9) u17 17) u26 26) u57 57) u153 153),(R (R (R (R (R Z1279 u9 9) u17 17) u26 26) u57 57) u153 153)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7264 u99 99),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z3077 u52 52),(R Z7810 u118 118),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z544,Z5681,Z544,Z544⟩,⟨(R u96 (R u90 Z1450 90) 96),(R Z6592 u99 99),(R u96 (R u90 Z1450 90) 96),(R u96 (R u90 Z1450 90) 96)⟩,⟨(R u48 Z2255 48),(R (R Z7440 u55 55) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3397⟩,⟨⟨Z738,Z5964,Z738,Z738⟩,⟨(R u96 Z1599 96),Z6827,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),Z7605,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3873⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6160,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1900,(R Z7044 u99 99),Z1900,Z1900⟩,⟨(R u116 Z2680 116),Z7694,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z5028⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5305,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u90 Z1347 90),Z6422,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2153,Z7330,Z2153,Z2153⟩,⟨Z3146,(R (R Z7849 u55 55) u119 119),Z3146,Z3146⟩⟩,⟨⟨Z595,Z5724,Z595,Z595⟩,⟨Z1487,(R (R Z6638 u55 55) u119 119),Z1487,Z1487⟩,⟨Z2308,(R (R Z7483 u55 55) u119 119),Z2308,Z2308⟩,Z3514⟩,⟨⟨Z773,Z6022,Z773,Z773⟩,⟨(R u96 Z1645 96),(R (R (R Z6874 u55 55) u118 118) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2435 112),Z7633,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4751⟩,⟨⟨Z1115,Z6202,Z1115,Z1115⟩,⟨Z1951,(R Z7109 u99 99),Z1951,Z1951⟩,⟨(R u113 Z2921 113),Z7716,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z5072⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z5144,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨Z1177,(R (R Z6280 u55 55) u119 119),Z1177,Z1177⟩,⟨(R Z2025 u99 99),(R Z7142 u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2989,(R Z7761 u118 118),Z2989,Z2989⟩⟩,⟨⟨Z392,Z5471,Z392,Z392⟩,⟨Z1380,(R (R Z6480 u55 55) u119 119),Z1380,Z1380⟩,⟨Z2182,(R (R Z7365 u99 99) u118 118),Z2182,Z2182⟩,(R Z3208 u118 118)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5815,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1515,(R (R Z6727 u55 55) u119 119),Z1515,Z1515⟩,⟨Z2339,(R Z7536 u99 99),Z2339,Z2339⟩,Z3672⟩,⟨⟨Z936,Z6076,Z936,Z936⟩,⟨Z1755,Z6959,Z1755,Z1755⟩,⟨(R u112 Z2482 112),(R (R (R Z7656 u55 55) u99 99) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4811⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5213,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1232 96),Z6324,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),Z7228,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3032,(R (R Z7789 u99 99) u118 118),Z3032,Z3032⟩⟩,⟨⟨(R u90 Z504 90),Z5560,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1408,Z6538,Z1408,Z1408⟩,⟨Z2228,Z7412,Z2228,Z2228⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z704,Z5865,Z704,Z704⟩,⟨(R u96 (R u90 Z1558 90) 96),(R (R Z6789 u55 55) u119 119),(R u96 (R u90 Z1558 90) 96),(R u96 (R u90 Z1558 90) 96)⟩,⟨(R u48 Z2363 48),Z7576,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3827⟩,⟨⟨(R u116 Z1019 116),Z6126,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1858 116),(R (R (R Z7005 u55 55) u99 99) u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7679 u118 118),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z4906⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5267,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u90 Z1287 90),(R Z6384 u118 118),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2130 u97 97),(R (R Z7274 u55 55) u119 119),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u116 Z3086 116),Z7815,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u67 Z556 67),Z5693,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1457 96),(R Z6610 u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),(R (R Z7449 u55 55) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3436⟩,⟨⟨Z742,(R Z5993 u99 99),Z742,Z742⟩,⟨(R u96 Z1603 96),(R (R Z6835 u55 55) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),(R Z7613 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3877⟩,⟨⟨Z1072,Z6172,Z1072,Z1072⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7064 u55 55) u119 119),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2731 u118 118) u119 119),(R (R Z7700 u99 99) u118 118),(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩,Z5056⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5362,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u90 Z1351 90),Z6442,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2162,(R Z7338 u118 118),Z2162,Z2162⟩,Z3152⟩,⟨⟨Z612,Z5733,Z612,Z612⟩,⟨Z1498,Z6646,Z1498,Z1498⟩,⟨Z2315,Z7491,Z2315,Z2315⟩,Z3531⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6032,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1649 96),(R (R Z6880 u55 55) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),(R Z7638 u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z4760⟩,⟨⟨Z1124,(R (R Z6218 u55 55) u119 119),Z1124,Z1124⟩,⟨Z1959,Z7115,Z1959,Z1959⟩,⟨(R u113 Z2930 113),(R (R Z7727 u55 55) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z5093⟩⟩⟩,⟨⟨⟨⟨Z161,Z5148,Z161,Z161⟩,⟨(R Z1196 u119 119),Z6290,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R (R Z2029 u99 99) u119 119),Z7149,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨Z2993,(R Z7769 u99 99),Z2993,Z2993⟩⟩,⟨⟨Z403,Z5480,Z403,Z403⟩,⟨Z1390,Z6492,Z1390,Z1390⟩,⟨Z2188,(R Z7369 u99 99),Z2188,Z2188⟩,Z3249⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5826,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1521 32),Z6741,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2343,(R Z7558 u118 118),Z2343,Z2343⟩,Z3708⟩,⟨⟨(R u67 Z968 67),(R (R Z6088 u55 55) u119 119),(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6969,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2487 112),Z7660,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4854⟩⟩,⟨⟨⟨Z263,Z5230,Z263,Z263⟩,⟨(R u96 Z1241 96),(R (R Z6336 u55 55) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),(R Z7243 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3044,(R (R (R Z7793 u55 55) u99 99) u119 119),Z3044,Z3044⟩⟩,⟨⟨Z519,Z5583,Z519,Z519⟩,⟨(R u32 Z1419 32),Z6560,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2237 u99 99),Z7422,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3333⟩,⟨⟨Z718,Z5879,Z718,Z718⟩,⟨(R u32 Z1573 32),(R (R Z6814 u55 55) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),(R (R Z7584 u55 55) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3831⟩,⟨⟨Z1027,Z6138,Z1027,Z1027⟩,⟨(R u116 Z1864 116),(R Z7011 u118 118),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2672 116),(R (R Z7683 u55 55) u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4926⟩⟩,⟨⟨⟨Z309,Z5280,Z309,Z309⟩,⟨(R u90 Z1336 90),Z6402,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7288 u55 55) u119 119),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3105,(R Z7824 u118 118),Z3105,Z3105⟩⟩,⟨⟨Z567,Z5700,Z567,Z567⟩,⟨Z1473,(R (R Z6615 u55 55) u119 119),Z1473,Z1473⟩,⟨(R u112 Z2279 112),(R (R Z7456 u99 99) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3452⟩,⟨⟨Z749,Z6002,Z749,Z749⟩,⟨(R u96 Z1607 96),(R (R (R Z6852 u55 55) u99 99) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2427 u175 175),(R (R (R Z7623 u55 55) u118 118) u119 119),(R Z2427 u175 175),(R Z2427 u175 175)⟩,Z3881⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6182,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1924,(R (R Z7078 u55 55) u119 119),Z1924,Z1924⟩,⟨Z2754,(R Z7704 u99 99),Z2754,Z2754⟩,Z5064⟩⟩,⟨⟨⟨Z354,Z5420,Z354,Z354⟩,⟨(R u90 Z1356 90),Z6452,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2167,Z7342,Z2167,Z2167⟩,Z3156⟩,⟨⟨Z618,Z5746,Z618,Z618⟩,⟨Z1503,(R Z6680 u118 118),Z1503,Z1503⟩,⟨Z2327,(R (R Z7497 u55 55) u119 119),Z2327,Z2327⟩,Z3579⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6042,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1653 96),Z6887,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2466 48),Z7642,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4769⟩,⟨⟨Z1133,Z6230,Z1133,Z1133⟩,⟨Z1972,(R Z7119 u99 99),Z1972,Z1972⟩,⟨(R u113 Z2937 113),(R Z7733 u99 99),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z5100⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z5183,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u32 Z1210 32),Z6304,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2041 48),(R (R Z7167 u55 55) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3006,(R Z7774 u99 99),Z3006,Z3006⟩⟩,⟨⟨Z472,Z5501,Z472,Z472⟩,⟨Z1399,Z6506,Z1399,Z1399⟩,⟨Z2202,(R Z7389 u118 118),Z2202,Z2202⟩,(R Z3261 u119 119)⟩,⟨⟨Z678,Z5834,Z678,Z678⟩,⟨(R u32 Z1534 32),Z6747,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2347,Z7566,Z2347,Z2347⟩,Z3758⟩,⟨⟨Z989,Z6100,Z989,Z989⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6979,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7665,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z4874⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5259,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1247 96),Z6346,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,(R (R Z7253 u55 55) u119 119),Z2083,Z2083⟩,⟨(R Z3050 u115 115),(R Z7798 u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5660,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1432 32),(R (R Z6582 u99 99) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2241 u99 99),Z7432,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3341⟩,⟨⟨Z724,Z5951,Z724,Z724⟩,⟨(R u32 Z1577 32),Z6822,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),(R Z7598 u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3860⟩,⟨⟨(R u116 Z1035 116),(R Z6152 u118 118),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7030 u118 118),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7688 u99 99),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z4957⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5293,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u90 Z1340 90),Z6410,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2144,(R Z7323 u99 99),Z2144,Z2144⟩,⟨Z3121,(R (R (R Z7843 u55 55) u118 118) u119 119),Z3121,Z3121⟩⟩,⟨⟨Z590,Z5707,Z590,Z590⟩,⟨Z1483,Z6622,Z1483,Z1483⟩,⟨(R u112 Z2286 112),(R Z7460 u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3460⟩,⟨⟨Z764,(R (R Z6016 u55 55) u119 119),Z764,Z764⟩,⟨(R u32 Z1633 32),(R Z6858 u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2431 112),(R (R Z7628 u55 55) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4736⟩,⟨⟨Z1101,Z6190,Z1101,Z1101⟩,⟨Z1943,(R (R Z7091 u55 55) u119 119),Z1943,Z1943⟩,⟨Z2840,Z7710,Z2840,Z2840⟩,Z5068⟩⟩,⟨⟨⟨Z374,Z5453,Z374,Z374⟩,⟨Z1360,Z6462,Z1360,Z1360⟩,⟨Z2171,Z7346,Z2171,Z2171⟩,Z3175⟩,⟨⟨Z634,Z5750,Z634,Z634⟩,⟨Z1507,(R (R Z6696 u55 55) u119 119),Z1507,Z1507⟩,⟨Z2331,(R (R Z7508 u55 55) u119 119),Z2331,Z2331⟩,Z3615⟩,⟨⟨Z883,Z6050,Z883,Z883⟩,⟨(R u96 Z1657 96),(R Z6896 u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),(R Z7647 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4778⟩,⟨⟨(R Z1145 u118 118),Z6246,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R Z1976 u118 118),(R Z7132 u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2958,(R Z7739 u99 99),Z2958,Z2958⟩,Z5127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5141,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1162,(R Z6274 u118 118),Z1162,Z1162⟩,⟨Z2007,(R Z7138 u99 99),Z2007,Z2007⟩,⟨Z2984,(R (R Z7750 u55 55) u119 119),Z2984,Z2984⟩⟩,⟨⟨Z382,Z5462,Z382,Z382⟩,⟨Z1374,(R (R Z6477 u55 55) u119 119),Z1374,Z1374⟩,⟨Z2179,(R (R Z7358 u55 55) u119 119),Z2179,Z2179⟩,Z3184⟩,⟨⟨Z647,Z5801,Z647,Z647⟩,⟨Z1512,Z6719,Z1512,Z1512⟩,⟨Z2336,(R Z7531 u99 99),Z2336,Z2336⟩,Z3620⟩,⟨⟨Z922,(R Z6066 u99 99),Z922,Z922⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R Z6942 u55 55) u119 119),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2479 112),(R Z7652 u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4805⟩⟩,⟨⟨⟨Z185,Z5197,Z185,Z185⟩,⟨(R u32 Z1219 32),Z6318,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),(R (R Z7223 u55 55) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3028,(R Z7781 u99 99),Z3028,Z3028⟩⟩,⟨⟨(R u90 Z497 90),Z5540,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1405,Z6530,Z1405,Z1405⟩,⟨Z2218,(R (R Z7407 u55 55) u119 119),Z2218,Z2218⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z697,Z5859,Z697,Z697⟩,⟨(R u96 Z1549 96),(R (R Z6775 u55 55) u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),Z7571,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3763⟩,⟨⟨Z1016,Z6114,Z1016,Z1016⟩,⟨(R Z1844 u52 52),(R Z7001 u99 99),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2557 113),Z7671,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4900⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5264,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6370,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7267 u118 118),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z3078 u52 52),(R (R Z7812 u55 55) u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u67 Z546 67),Z5684,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 (R u90 Z1451 90) 96),(R Z6594 u99 99),(R u96 (R u90 Z1451 90) 96),(R u96 (R u90 Z1451 90) 96)⟩,⟨(R u48 Z2259 48),Z7441,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3399⟩,⟨⟨Z739,Z5970,Z739,Z739⟩,⟨(R u96 Z1600 96),Z6828,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),(R (R Z7608 u55 55) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3874⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6162,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1905,Z7045,Z1905,Z1905⟩,⟨(R u113 Z2724 113),Z7696,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z5030⟩⟩,⟨⟨⟨Z334,Z5306,Z334,Z334⟩,⟨(R u90 Z1348 90),(R Z6432 u118 118),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2154,Z7332,Z2154,Z2154⟩,⟨Z3147,(R (R Z7850 u55 55) u119 119),Z3147,Z3147⟩⟩,⟨⟨Z605,Z5727,Z605,Z605⟩,⟨Z1488,(R (R Z6640 u55 55) u119 119),Z1488,Z1488⟩,⟨Z2312,(R (R Z7484 u55 55) u119 119),Z2312,Z2312⟩,Z3515⟩,⟨⟨Z774,Z6024,Z774,Z774⟩,⟨(R u96 Z1646 96),(R Z6875 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2436 112),(R Z7634 u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4754⟩,⟨⟨Z1116,Z6206,Z1116,Z1116⟩,⟨Z1954,Z7111,Z1954,Z1954⟩,⟨(R u113 Z2924 113),Z7717,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z5077⟩⟩⟩,⟨⟨⟨⟨Z141,Z5145,Z141,Z141⟩,⟨Z1185,Z6282,Z1185,Z1185⟩,⟨(R (R Z2026 u99 99) u119 119),(R Z7143 u99 99),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R u90 Z2990 90),(R (R Z7763 u55 55) u119 119),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z395,Z5473,Z395,Z395⟩,⟨Z1383,Z6482,Z1383,Z1383⟩,⟨Z2183,(R (R (R Z7366 u55 55) u99 99) u119 119),Z2183,Z2183⟩,(R Z3210 u118 118)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5816,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1516,Z6736,Z1516,Z1516⟩,⟨Z2340,(R (R Z7542 u55 55) u119 119),Z2340,Z2340⟩,Z3675⟩,⟨⟨(R u51 Z945 51),(R Z6082 u118 118),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6962 u99 99),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),(R Z7657 u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4817⟩⟩,⟨⟨⟨Z247,Z5214,Z247,Z247⟩,⟨(R u96 Z1235 96),(R Z6330 u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),(R Z7229 u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3035,(R (R Z7790 u99 99) u118 118),Z3035,Z3035⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5561,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1409,(R Z6552 u118 118),Z1409,Z1409⟩,⟨Z2231,Z7415,Z2231,Z2231⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z705,Z5870,Z705,Z705⟩,⟨(R u96 Z1559 96),(R (R Z6802 u55 55) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),Z7577,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3828⟩,⟨⟨(R u116 Z1022 116),Z6128,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1859,(R Z7006 u99 99),Z1859,Z1859⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7680 u118 118),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z4910⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5272,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1293,(R (R Z6386 u55 55) u119 119),Z1293,Z1293⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z7283 u55 55) u118 118) u119 119),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u116 Z3087 116),Z7816,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z557,Z5694,Z557,Z557⟩,⟨(R u96 Z1458 96),(R Z6612 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z7452,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3437⟩,⟨⟨Z743,(R Z5994 u99 99),Z743,Z743⟩,⟨(R u96 Z1604 96),(R Z6839 u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),(R (R Z7614 u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3878⟩,⟨⟨Z1083,Z6174,Z1083,Z1083⟩,⟨(R (R Z1920 u69 69) u97 97),Z7070,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2748,(R (R (R Z7701 u55 55) u99 99) u119 119),Z2748,Z2748⟩,Z5057⟩⟩,⟨⟨⟨Z346,Z5368,Z346,Z346⟩,⟨(R u90 Z1353 90),Z6444,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2164,(R (R Z7339 u55 55) u119 119),Z2164,Z2164⟩,Z3153⟩,⟨⟨Z614,Z5743,Z614,Z614⟩,⟨Z1500,Z6650,Z1500,Z1500⟩,⟨Z2317,(R Z7492 u99 99),Z2317,Z2317⟩,Z3533⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6034,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1650 96),Z6881,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),(R (R Z7639 u55 55) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4761⟩,⟨⟨Z1126,(R (R Z6220 u55 55) u119 119),Z1126,Z1126⟩,⟨Z1963,Z7116,Z1963,Z1963⟩,⟨(R u113 Z2933 113),(R (R Z7728 u55 55) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z5094⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5152,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R Z1198 u119 119),Z6294,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u48 Z2032 48),(R (R Z7154 u55 55) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2999,(R (R Z7771 u99 99) u118 118),Z2999,Z2999⟩⟩,⟨⟨Z404,Z5486,Z404,Z404⟩,⟨Z1394,Z6494,Z1394,Z1394⟩,⟨Z2189,(R (R Z7373 u55 55) u119 119),Z2189,Z2189⟩,Z3250⟩,⟨⟨Z671,Z5827,Z671,Z671⟩,⟨(R u32 Z1522 32),(R Z6743 u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2344,(R (R Z7561 u55 55) u119 119),Z2344,Z2344⟩,Z3710⟩,⟨⟨(R u67 Z970 67),Z6092,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u51 Z1771 51),(R Z6973 u99 99),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 Z2507 113),(R Z7662 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4859⟩⟩,⟨⟨⟨Z267,Z5253,Z267,Z267⟩,⟨(R u96 Z1242 96),Z6338,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),(R (R Z7244 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3046 u115 115),(R Z7794 u99 99),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z522,Z5586,Z522,Z522⟩,⟨(R u32 Z1420 32),Z6566,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2238,Z7424,Z2238,Z2238⟩,Z3335⟩,⟨⟨Z720,Z5907,Z720,Z720⟩,⟨(R u32 Z1574 32),Z6816,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2378 112),(R Z7588 u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3832⟩,⟨⟨(R u116 Z1028 116),Z6140,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1866 u99 99),(R (R Z7012 u55 55) u119 119),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u116 Z2673 116),(R (R Z7684 u55 55) u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z4929⟩⟩,⟨⟨⟨Z310,Z5284,Z310,Z310⟩,⟨(R u90 Z1337 90),Z6404,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2136,(R (R Z7289 u55 55) u119 119),Z2136,Z2136⟩,⟨Z3108,(R (R Z7827 u55 55) u119 119),Z3108,Z3108⟩⟩,⟨⟨Z568,Z5704,Z568,Z568⟩,⟨Z1474,(R (R Z6616 u55 55) u119 119),Z1474,Z1474⟩,⟨(R u112 Z2280 112),(R (R (R Z7457 u55 55) u99 99) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3454⟩,⟨⟨Z761,Z6004,Z761,Z761⟩,⟨(R u96 Z1608 96),(R Z6853 u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),(R Z7624 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3885⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6184,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1930,Z7080,Z1930,Z1930⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7705,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z5065⟩⟩,⟨⟨⟨Z357,Z5422,Z357,Z357⟩,⟨(R u90 Z1357 90),Z6454,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2168,Z7343,Z2168,Z2168⟩,Z3157⟩,⟨⟨Z621,Z5747,Z621,Z621⟩,⟨Z1504,(R Z6684 u118 118),Z1504,Z1504⟩,⟨Z2328,Z7499,Z2328,Z2328⟩,Z3589⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6044,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1654 96),Z6889,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),(R Z7643 u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4773⟩,⟨⟨Z1138,Z6236,Z1138,Z1138⟩,⟨(R Z1973 u118 118),(R (R Z7124 u55 55) u119 119),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u113 Z2939 113),(R Z7734 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z5104⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z5184,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u32 Z1212 32),Z6306,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2044 48),(R (R Z7168 u55 55) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,(R Z7775 u99 99),Z3009,Z3009⟩⟩,⟨⟨(R (R (R (R Z480 u2 2) u9 9) u26 26) u138 138),Z5502,(R (R (R (R Z480 u2 2) u9 9) u26 26) u138 138),(R (R (R (R Z480 u2 2) u9 9) u26 26) u138 138)⟩,⟨Z1401,(R Z6516 u118 118),Z1401,Z1401⟩,⟨Z2203,(R (R Z7392 u55 55) u119 119),Z2203,Z2203⟩,(R Z3262 u119 119)⟩,⟨⟨Z679,Z5836,Z679,Z679⟩,⟨(R u32 Z1535 32),Z6752,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),Z7567,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3759⟩,⟨⟨Z992,Z6102,Z992,Z992⟩,⟨Z1818,(R Z6983 u99 99),Z1818,Z1818⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7666,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z4875⟩⟩,⟨⟨⟨Z287,Z5260,Z287,Z287⟩,⟨Z1254,Z6348,Z1254,Z1254⟩,⟨Z2084,(R Z7257 u99 99),Z2084,Z2084⟩,⟨(R Z3051 u115 115),(R (R Z7799 u55 55) u119 119),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5661,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 (R u90 Z1440 90) 96),(R (R Z6584 u99 99) u118 118),(R u96 (R u90 Z1440 90) 96),(R u96 (R u90 Z1440 90) 96)⟩,⟨(R u48 Z2248 48),Z7434,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3393⟩,⟨⟨Z735,Z5956,Z735,Z735⟩,⟨(R u32 Z1578 32),(R Z6824 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),(R (R Z7600 u99 99) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3861⟩,⟨⟨Z1036,(R (R Z6154 u55 55) u119 119),Z1036,Z1036⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z7031 u55 55) u119 119),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7689,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z5001⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5298,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u90 Z1341 90),(R Z6414 u99 99),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2145,Z7325,Z2145,Z2145⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z7844 u55 55) u118 118) u119 119),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z591,Z5712,Z591,Z591⟩,⟨Z1484,Z6626,Z1484,Z1484⟩,⟨(R u112 Z2287 112),(R (R Z7464 u55 55) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3462⟩,⟨⟨Z765,Z6017,Z765,Z765⟩,⟨(R u32 Z1642 32),(R (R Z6859 u55 55) u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),(R (R Z7629 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4742⟩,⟨⟨Z1102,Z6192,Z1102,Z1102⟩,⟨Z1946,(R (R Z7103 u55 55) u119 119),Z1946,Z1946⟩,⟨(R (R Z2865 u52 52) u55 55),Z7711,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z5069⟩⟩,⟨⟨⟨Z377,Z5455,Z377,Z377⟩,⟨Z1362,Z6463,Z1362,Z1362⟩,⟨Z2172,(R (R Z7349 u55 55) u119 119),Z2172,Z2172⟩,Z3176⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5760,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1508,(R (R Z6698 u55 55) u119 119),Z1508,Z1508⟩,⟨Z2332,(R Z7517 u118 118),Z2332,Z2332⟩,Z3616⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6052,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1658 96),(R (R Z6897 u55 55) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),(R (R Z7648 u55 55) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4779⟩,⟨⟨(R Z1146 u118 118),Z6252,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1977,(R (R Z7133 u55 55) u119 119),Z1977,Z1977⟩,⟨(R (R (R (R Z2968 u26 26) u50 50) u57 57) u186 186),(R Z7740 u99 99),(R (R (R (R Z2968 u26 26) u50 50) u57 57) u186 186),(R (R (R (R Z2968 u26 26) u50 50) u57 57) u186 186)⟩,Z5133⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29479 ok29479)
