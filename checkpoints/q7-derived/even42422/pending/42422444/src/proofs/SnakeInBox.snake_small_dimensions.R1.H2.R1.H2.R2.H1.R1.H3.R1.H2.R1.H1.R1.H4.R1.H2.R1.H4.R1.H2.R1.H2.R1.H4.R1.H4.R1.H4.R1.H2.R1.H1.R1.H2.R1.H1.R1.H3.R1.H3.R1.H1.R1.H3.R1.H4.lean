import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s37479 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3490077) (lf 111058056986694) (lf 90119)) (node (lf 11879653541) (lf 6420178589958019465240) (lf 11879653541) (lf 11879653541)) (node (lf 8634058123378647646346) (lf 88519813251080) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1777825) (lf 9002956938666584981512) (lf 1777825) (lf 1777825))) (node (node (lf 42332338626571) (lf 3293515) (lf 42332338626571) (lf 42332338626571)) (node (lf 11879702673) (lf 7379481341585722294300) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 88520752775190) (lf 5436448785) (lf 5436448785)) (node (lf 9298240007368015970476) (lf 9076743917160580661260) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 82209907429036952849055752) (lf 3416479) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074925) (lf 6715425585324827770924) (lf 4094074925) (lf 4094074925)) (node (lf 65426780905495) (lf 107762944622660) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310192311) (lf 9076536757075279380502) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14698127507) (lf 7895909104260166680592) (lf 14698127507) (lf 14698127507)) (node (lf 46734412161093) (lf 9372026952319524274228) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810525) (lf 129749754937377) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186097745982) (lf 1062939679395774500) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1006706695) (lf 3457321) (lf 1108019656671526982) (lf 1006706695)) (node (lf 1342104577880981514) (lf 7600833261072361553944) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 100344827939109294114897932) (lf 725157614727577612) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676933) (lf 9002650696090946486284) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787525) (lf 3391835) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852171315) (lf 6420223629252828135454) (lf 7852171315) (lf 7852171315)) (node (lf 1522266157846528083) (lf 90163309215777) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 13577380161132188794928) (lf 9076473702282449567758) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 151736094523416) (lf 878304191582781456) (lf 151736094523416) (lf 151736094523416)) (node (lf 4228341815) (lf 9150422824656682041388) (lf 4228341815) (lf 4228341815)) (node (lf 1108007568553951382) (lf 1157562556342026308) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 9002893895968383074326) (lf 2056315) (lf 2056315))) (node (node (lf 12684861581) (lf 9297870661063897497616) (lf 12684861581) (lf 12684861581)) (node (lf 8412670170696942895236) (lf 9298086856935755857978) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832803997) (lf 630578719320277000) (lf 14832803997) (lf 14832803997)) (node (lf 2105593) (lf 129749620408370) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9740205143287027277830) (lf 3277107) (lf 9224471030620763357266) (lf 9740205143287027277830)) (node (lf 130304007577765) (lf 7896017195049270280216) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 1157540562351046668) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16711753897) (lf 882782497342373900) (lf 16711753897) (lf 16711753897))) (node (node (lf 43431850270731) (lf 3244397) (lf 43431850270731) (lf 43431850270731)) (node (lf 16577405111) (lf 9297933719155262193694) (lf 16577405111) (lf 16577405111)) (node (lf 8929206034056095482002) (lf 1157554857613033508) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1675407239156768852) (lf 882783599672721422) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10256777044238889312262) (lf 954870333990141982) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 17114325167) (lf 9371909854331165917228) (lf 17114325167) (lf 17114325167)) (node (lf 14564368585) (lf 134151224066118) (lf 14564368585) (lf 14564368585)) (node (lf 138005018534075) (lf 9076743922658138800150) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 270365) (lf 9371765723749927010320) (lf 270365) (lf 270365)) (node (lf 44535120453641) (lf 9150666036628746534988) (lf 44535120453641) (lf 44535120453641)) (node (lf 14967070935) (lf 675614715594063880) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 134148204118066) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652559497) (lf 3227973) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11142328850567662002190) (lf 9372026936926361485336) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 100949364644900102929432590) (lf 1157532865903755278) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639378441600868428) (lf 909804095509413900) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 113811198713999) (lf 3375481) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622839) (lf 9297996769550045495326) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206597) (lf 17247551538) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 9002956941965119864846) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 6862873421732043227152) (lf 1253401) (lf 1253401)) (node (lf 2105535) (lf 7896026217641687826484) (lf 2105535) (lf 2105535)) (node (lf 12765696388745191374922) (lf 1157560357721391178) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 139105067245805) (lf 909817289648947236) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99517413499013) (lf 6198808653873847435288) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 9372026973210245202010) (lf 1663051) (lf 1663051)) (node (lf 1056861) (lf 1098953083654127624) (lf 1056861) (lf 1056861)) (node (lf 3522833) (lf 9224281871739832057924) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 1062964968028782662) (lf 1597573)) (node (lf 11879653513) (lf 7526983234382605828120) (lf 11879653513) (lf 11879653513)) (node (lf 59928820162635) (lf 88519813414920) (lf 59928820162635) (lf 59928820162635)) (node (lf 1925349) (lf 9224434961141814099976) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 3490125) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686381) (lf 7822230220953321111580) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 88520752939030) (lf 14027448525) (lf 14027448525)) (node (lf 7584211023) (lf 9076861010750892507148) (lf 7584211023) (lf 7584211023))) (node (node (lf 97316510998665) (lf 3359103) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107757) (lf 7600869300864496861228) (lf 8389107757) (lf 8389107757)) (node (lf 135804250415315) (lf 945863679390810145) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050661371592886) (lf 909809593067388950) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14698143891) (lf 6346391609265000529936) (lf 14698143891) (lf 14698143891)) (node (lf 178126521434181) (lf 9371846809433940754486) (lf 178126521434181) (lf 178126521434181)) (node (lf 6241869853) (lf 1157560360003092588) (lf 6241869853) (lf 6241869853)) (node (lf 1153061709118619870) (lf 1107975676206366756) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 4764852231) (lf 3244331) (lf 945866979804856394) (lf 4764852231)) (node (lf 163831125229578) (lf 8855211858086892765208) (lf 163831125229578) (lf 163831125229578)) (node (lf 121509793849541) (lf 738678858970333196) (lf 121509793849541) (lf 121509793849541)) (node (lf 15369543845) (lf 7231799293808627335180) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 3211615) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702859460773) (lf 7895963155152276619294) (lf 134702859460773) (lf 134702859460773)) (node (lf 120410953392339) (lf 1157532867380150308) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 738668411596603406) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 878296495538143256) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 8855355984270085161004) (lf 4228309039) (lf 4228309039)) (node (lf 8120901719) (lf 141300800766022) (lf 8120901719) (lf 8120901719)) (node (lf 69827243499579) (lf 1062931982679851030) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1302559) (lf 6641602564839673528336) (lf 1302559) (lf 1302559)) (node (lf 43435608825863) (lf 9150666026733141884986) (lf 43435608825863) (lf 43435608825863)) (node (lf 1826911) (lf 9002641686692668473352) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 137447141326898) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92918464454789) (lf 3522871) (lf 9224471044914414518380) (lf 92918464454789)) (node (lf 130303739076749) (lf 7379517368183718068248) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 76973196189708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136354744303784) (lf 1062926485121548300) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 25840603766799) (lf 3375473) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974287310998) (lf 7822203200455068467230) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5704933445) (lf 141298250924068) (lf 5704933445) (lf 5704933445)) (node (lf 139104933028083) (lf 909805195021041678) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118207768879251) (lf 927848737702264884) (lf 118207768879251) (lf 118207768879251)) (node (lf 499769) (lf 9372080991117006307372) (lf 499769) (lf 499769)) (node (lf 14564270233) (lf 141303753916486) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034555501002938) (lf 1107967979624972310) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1319069) (lf 9150485859658302554128) (lf 1319069) (lf 1319069)) (node (lf 12101460473106039095364) (lf 9372081008709192351820) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 14967038159) (lf 9002686722688942260232) (lf 14967038159) (lf 14967038159)) (node (lf 3178765) (lf 909834881834991684) (lf 3178765) (lf 3178765)))) (node (node (node (lf 5033271307) (lf 3162439) (lf 5033271307) (lf 5033271307)) (node (lf 3288719405) (lf 6420178592157042720796) (lf 3288719405) (lf 3288719405)) (node (lf 999913480378728590) (lf 945844441963970574) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104396091627) (lf 1098955282677547020) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 927828394321764490) (lf 3473785) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416524441) (lf 9372026940224896368670) (lf 12416524441) (lf 12416524441)) (node (lf 1098997070630109380) (lf 129753177489458) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121147479) (lf 9224434964440348983310) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155865) (lf 7822104113566684741648) (lf 5973155865) (lf 5973155865)) (node (lf 2105533) (lf 9150422829054728552500) (lf 2105533) (lf 2105533)) (node (lf 14832853195) (lf 115456103563297) (lf 14832853195) (lf 14832853195)) (node (lf 139105067049149) (lf 1098968476817080356) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1026915284316102788) (lf 6862891440528599253016) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1486237360156401674) (lf 9372081028500401651824) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 106390194915959185433296928) (lf 9224254817156718952456) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293461) (lf 9224317900536851087428) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 106662426919044) (lf 3178789) (lf 1126015363751493702) (lf 106662426919044)) (node (lf 1384585) (lf 8043492068447412797464) (lf 1384585) (lf 1384585)) (node (lf 59928551710733) (lf 1157540562082611208) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925315) (lf 9076897037348888281096) (lf 1925315) (lf 1925315))) (node (node (lf 9887797121271134789642) (lf 3195219) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 32439284441139) (lf 9371765730346996776988) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 945844442500841494) (lf 14027432137) (lf 14027432137)) (node (lf 62129856700463) (lf 1125976880844750860) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674638256168252833928) (lf 3473791) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107357) (lf 8855247897879028072492) (lf 12685107357) (lf 12685107357)) (node (lf 122609976631447) (lf 107762944950340) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955258445950812216) (lf 1098960780235522070) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 837756402579685514) (lf 6862900443329807499280) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 112713432342661) (lf 9371873831031705026614) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241755165) (lf 141303753916526) (lf 6241755165) (lf 6241755165)) (node (lf 1153061708849987774) (lf 945863679390810162) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 22541129293831) (lf 3391789) (lf 1098989367538335818) (lf 22541129293831)) (node (lf 3020201997) (lf 7527055291976643887128) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849485) (lf 882794047046451212) (lf 121509793849485) (lf 121509793849485)) (node (lf 196820501119046) (lf 8707538819708075819020) (lf 196820501119046) (lf 196820501119046))) (node (node (lf 6346382602072256233604) (lf 3408225) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134152768102564) (lf 6862963501421172195358) (lf 134152768102564) (lf 134152768102564)) (node (lf 120410819158163) (lf 141298250596388) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880275) (lf 909805195020877838) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238247673863) (lf 963877532842246168) (lf 30238247673863) (lf 30238247673863)) (node (lf 12819325111) (lf 7896134299634698403884) (lf 12819325111) (lf 12819325111)) (node (lf 5973385241) (lf 141301337702470) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140467) (lf 1125982378402562070) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10551960982613844549646) (lf 7895981161854204739600) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 47834057990151) (lf 9372062984415078187066) (lf 47834057990151) (lf 47834057990151)) (node (lf 6376087583) (lf 639585918575034376) (lf 6376087583) (lf 6376087583)) (node (lf 3293443) (lf 1062964968028782642) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92919001391241) (lf 3375425) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062946280693858444) (lf 7527109335172172431384) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 61028331806795) (lf 1157559254048997388) (lf 61028331806795) (lf 61028331806795)) (node (lf 15906726091) (lf 882782497476739084) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863667727) (lf 3482023) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639465) (lf 7600869293167915466782) (lf 3825639465) (lf 3825639465)) (node (lf 64327672045637) (lf 1157560355171254308) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461525) (lf 1098956382189174798) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100615985488019) (lf 1144046259834699888) (lf 100615985488019) (lf 100615985488019)) (node (lf 466977) (lf 8043618181331607306286) (lf 466977) (lf 466977)) (node (lf 51133398278219) (lf 141304022384710) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 909817289648783396) (lf 2072701) (lf 2072701))) (node (node (lf 29140078370853) (lf 9371864802941729341456) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399365) (lf 9372026966613175435342) (lf 14027399365) (lf 14027399365)) (node (lf 14966972575) (lf 738665113061720072) (lf 14966972575) (lf 14966972575)) (node (lf 3211535) (lf 1098986069003124804) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597722763) (lf 3342663) (lf 9597722763) (lf 9597722763)) (node (lf 3288703017) (lf 7895918118056491204636) (lf 3288703017) (lf 3288703017)) (node (lf 122059683872910) (lf 1157554856136638478) (lf 122059683872910) (lf 122059683872910)) (node (lf 139104396091597) (lf 8707773006888699510796) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9346855575561) (lf 3187075) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341811) (lf 9371765736944066543656) (lf 4228341811) (lf 4228341811)) (node (lf 48934106587207) (lf 8657944626) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 9076897040647423164430) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878685320454294) (lf 9371630615761105649680) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1450145) (lf 9371864822732938641460) (lf 1450145) (lf 1450145)) (node (lf 14967070931) (lf 1098993765584617505) (lf 14967070931) (lf 14967070931)) (node (lf 9445872513900345131196) (lf 8707773020082839044132) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12215238824) (lf 7895909108658213191704) (lf 12215238824) (lf 12215238824)) (node (lf 113813212455051) (lf 10805583942) (lf 113813212455051) (lf 113813212455051)) (node (lf 2105567) (lf 74774173237256) (lf 2105567) (lf 2105567)) (node (lf 3277079) (lf 9224434994127162933316) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 11074117765) (lf 3309861) (lf 1126029657402867782) (lf 11074117765)) (node (lf 11342749833) (lf 7379454317788934766616) (lf 11342749833) (lf 11342749833)) (node (lf 51132458639373) (lf 1098966828892192776) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007269) (lf 639588117598289932) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049483) (lf 3342675) (lf 95118293049483) (lf 95118293049483)) (node (lf 168229171806259) (lf 9371864809538799108124) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027399313) (lf 1157559254720086038) (lf 14027399313) (lf 14027399313)) (node (lf 69826438094895) (lf 7231799294908138962958) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3557007385) (lf 878287698908119056) (lf 3557007385) (lf 3557007385)) (node (lf 16980091061) (lf 9371765739143089799212) (lf 16980091061) (lf 16980091061)) (node (lf 999917878962176150) (lf 1157559257807093828) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 136905775554777) (lf 7453367393773962166294) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 981886983818330250) (lf 7822131135164449013776) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 125907840311429) (lf 9372026953419035902006) (lf 125907840311429) (lf 125907840311429)) (node (lf 16980353243) (lf 1157562559697469558) (lf 16980353243) (lf 16980353243)) (node (lf 1056889) (lf 1107993268392067122) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40133852274697) (lf 3408175) (lf 9003074072938827055186) (lf 40133852274697)) (node (lf 59927477723173) (lf 7379508360984463310872) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323533) (lf 141296639983628) (lf 130306155323533) (lf 130306155323533)) (node (lf 16711983273) (lf 7748371178268217606156) (lf 16711983273) (lf 16711983273))) (node (node (lf 7527046286980775231620) (lf 3514795) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638307680279) (lf 7822194193255813709854) (lf 34638307680279) (lf 34638307680279)) (node (lf 8929206034056162730178) (lf 945846092506480676) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 1107963581577969678) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47832447049751) (lf 878297595452440606) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292335) (lf 8855392013067104190508) (lf 12819292335) (lf 12819292335)) (node (lf 14564384981) (lf 7382548513) (lf 14564384981) (lf 14564384981)) (node (lf 139105067229371) (lf 9224281846451064619030) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 14966579343) (lf 7379508356586416799760) (lf 14966579343) (lf 14966579343)) (node (lf 1646665) (lf 9372081006510169096264) (lf 1646665) (lf 1646665)) (node (lf 8523604047) (lf 9002650693891923230728) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 1126015363751493682) (lf 3416479) (lf 3416479)))) (node (node (node (lf 756688309946753156) (lf 3522881) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1433647) (lf 7822338305145354944536) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 738678859104550926) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930637) (lf 882782500161093644) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 87420906365067) (lf 3277173) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120639513) (lf 7896026205547059920926) (lf 8120639513) (lf 8120639513)) (node (lf 121510330785989) (lf 107762944606258) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618382004) (lf 9002920913168100835342) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 963857191877664914) (lf 6198790635077291409424) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564861) (lf 9371864819434403758126) (lf 1564861) (lf 1564861)) (node (lf 67626341195851) (lf 1062960573539254346) (lf 67626341195851) (lf 67626341195851)) (node (lf 114852675792889672658419804) (lf 7748515306650433257508) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 160532187676709) (lf 9372026932528314974224) (lf 160532187676709) (lf 160532187676709)) (node (lf 13490495625) (lf 9372026969911710318676) (lf 13490495625) (lf 13490495625)) (node (lf 778321) (lf 74771488718856) (lf 778321) (lf 778321)) (node (lf 3408145) (lf 8707773037675025088580) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13624270987) (lf 3539273) (lf 13624270987) (lf 13624270987)) (node (lf 7583703081) (lf 7379454319987958022172) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 1157559254183215118) (lf 7583965263) (lf 7583965263)) (node (lf 139104127393965) (lf 9224281840953506480140) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175837705) (lf 3309947) (lf 26939175837705) (lf 26939175837705)) (node (lf 16845889723) (lf 7527055302971760164908) (lf 16845889723) (lf 16845889723)) (node (lf 52232641470487) (lf 135250735710258) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204444672215) (lf 7453223278585886048278) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10671595659) (lf 6862891436130552741904) (lf 10671595659) (lf 10671595659)) (node (lf 1614019) (lf 9150539922645040398388) (lf 1614019) (lf 1614019)) (node (lf 14698569931) (lf 1157560358258262098) (lf 14698569931) (lf 14698569931)) (node (lf 69827243729007) (lf 8707809048879858073636) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1384489) (lf 9297861658262689251352) (lf 1384489) (lf 1384489)) (node (lf 129207314768011) (lf 630578723279699976) (lf 129207314768011) (lf 129207314768011)) (node (lf 2105565) (lf 7748542312855034740744) (lf 2105565) (lf 2105565)) (node (lf 3375389) (lf 9224471022924181962820) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 17314168838) (lf 3522845) (lf 1098989367538040902) (lf 17314168838)) (node (lf 12416524453) (lf 6641539518842936737816) (lf 12416524453) (lf 12416524453)) (node (lf 8634058124478159274122) (lf 882794046778015752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105553) (lf 1062924286232985608) (lf 2105553) (lf 2105553))) (node (node (lf 24740957888523) (lf 3342667) (lf 24740957888523) (lf 24740957888523)) (node (lf 16174686383) (lf 7527055294175667142684) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 882787994900373526) (lf 7583965257) (lf 7583965257)) (node (lf 9298226494919463764140) (lf 9224317869750525509644) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 79724190736521) (lf 3441021) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074909) (lf 6862999537914772619308) (lf 4094074909) (lf 4094074909)) (node (lf 103367511432038939215151174) (lf 141300398080068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050661371822294) (lf 9224110709665224228886) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 12550643851) (lf 8043483056850111528976) (lf 12550643851) (lf 12550643851)) (node (lf 1459212463857270853) (lf 9372080995515052818484) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241869909) (lf 141303082762348) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711701987074490430) (lf 9003074047650059616292) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1543577607) (lf 3506473) (lf 1126034055449444422) (lf 1543577607)) (node (lf 163831125229612) (lf 7822194189957278826520) (lf 163831125229612) (lf 163831125229612)) (node (lf 114912724082885) (lf 725162012774154252) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676901) (lf 9076437672385918910476) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293082253) (lf 3490139) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325524299813) (lf 6862945487022662680606) (lf 64325524299813) (lf 64325524299813)) (node (lf 185823237144659) (lf 90170758414372) (lf 185823237144659) (lf 185823237144659)) (node (lf 16175177937) (lf 7231862345302922264590) (lf 16175177937) (lf 16175177937))) (node (node (lf 151738242007064) (lf 878287699444989976) (lf 151738242007064) (lf 151738242007064)) (node (lf 4228341807) (lf 9297996777246626889772) (lf 4228341807) (lf 4228341807)) (node (lf 1777753) (lf 111055641034785) (lf 1777753) (lf 1777753)) (node (lf 69827377979483) (lf 9224254824853300346902) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14832345229) (lf 6346436645261274316816) (lf 14832345229) (lf 14832345229)) (node (lf 8412670172895966150788) (lf 9371873833230728282170) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980353229) (lf 7453115184498247565320) (lf 16980353229) (lf 16980353229)) (node (lf 2105585) (lf 7382548530) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9740205152083120300038) (lf 3309875) (lf 1099008059236008044) (lf 9740205152083120300038)) (node (lf 130304007577741) (lf 8043591147639215128600) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 1062926485121409036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136355549839560) (lf 76970511974412) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 17043571204103) (lf 3309933) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819292311) (lf 6641611579735509680158) (lf 12819292311) (lf 12819292311)) (node (lf 1744981) (lf 90167335747617) (lf 1744981) (lf 1744981)) (node (lf 1675407239156768820) (lf 9002893891570336563214) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10256777044239291965446) (lf 1135014319085289502) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17114325151) (lf 9298239971626505338924) (lf 17114325151) (lf 17114325151)) (node (lf 16711885013) (lf 141303619682374) (lf 16711885013) (lf 16711885013)) (node (lf 138004481663163) (lf 1062931982814380054) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 270361) (lf 7527109330774125920272) (lf 270361) (lf 270361)) (node (lf 48933166964745) (lf 9298239989218691383372) (lf 48933166964745) (lf 48933166964745)) (node (lf 14967070927) (lf 7453160220494521352200) (lf 14967070927) (lf 14967070927)) (node (lf 3383707) (lf 135247849963570) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 3260741) (lf 1138699) (lf 1138699)) (node (lf 11879702671) (lf 9372080980121890029592) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300559) (lf 78070023462926) (lf 114912858300559) (lf 114912858300559)) (node (lf 1639378441600868396) (lf 945832893065248780) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 113811198697611) (lf 3408249) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416622761) (lf 7600977379558972555294) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834406084) (lf 111061479538738) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523817079) (lf 1062927584767868942) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910025) (lf 7379382255796850196496) (lf 1677910025) (lf 1677910025)) (node (lf 1548473) (lf 9371765743541136310324) (lf 1548473) (lf 1548473)) (node (lf 121510733439179) (lf 1126010968322555978) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245757) (lf 945846087204782116) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 125906229502117) (lf 6346382606463792283672) (lf 125906229502117) (lf 125906229502117)) (node (lf 50033081294923) (lf 9372081016405773746266) (lf 50033081294923) (lf 50033081294923)) (node (lf 761889) (lf 1107960283043086344) (lf 761889) (lf 761889)) (node (lf 3178773) (lf 8707809066472044118084) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 115456103563334) (lf 1204363)) (node (lf 1450153) (lf 7600770210677578252312) (lf 1450153) (lf 1450153)) (node (lf 51132458688581) (lf 74775448305672) (lf 51132458688581) (lf 51132458688581)) (node (lf 1990885) (lf 1098953083654619144) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 3539277) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879653521) (lf 9297969746852769595420) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 82472029700118) (lf 14027448521) (lf 14027448521)) (node (lf 7584210991) (lf 9224434963340837355532) (lf 7584210991) (lf 7584210991))) (node (node (lf 114908697043081) (lf 3383707) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107741) (lf 7822230229749414133804) (lf 8389107741) (lf 8389107741)) (node (lf 119311441748119) (lf 945863684692525124) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050111280234678) (lf 945838390623223830) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12550660235) (lf 6420178585559972954128) (lf 12550660235) (lf 12550660235)) (node (lf 178126521466949) (lf 9371864823832450269238) (lf 178126521466949) (lf 178126521466949)) (node (lf 8389369941) (lf 1157562559026380908) (lf 8389369941) (lf 8389369941)) (node (lf 1153061709118619838) (lf 1125990074984284196) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 4764917767) (lf 3260715) (lf 9002956974950468698186) (lf 4764917767)) (node (lf 1417261) (lf 9150359763266782461976) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 1157515273583230988) (lf 130305886871749) (lf 130305886871749)) (node (lf 974959) (lf 675616914617319436) (lf 974959) (lf 974959))) (node (node (lf 112710479093893) (lf 3318163) (lf 112710479093893) (lf 112710479093893)) (node (lf 103366442524836) (lf 8043537107742221467678) (lf 103366442524836) (lf 103366442524836)) (node (lf 133605092925651) (lf 90164651393057) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 9002749776382260445198) (lf 16846332147) (lf 16846332147))) (node (node (lf 17044108140551) (lf 878297595049787416) (lf 17044108140551) (lf 17044108140551)) (node (lf 4228309023) (lf 9150503889449974857772) (lf 4228309023) (lf 4228309023)) (node (lf 5973401625) (lf 115454224416801) (lf 5973401625) (lf 5973401625)) (node (lf 1702429936701104186) (lf 82470754631702) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 52228882882575) (lf 7527046280379342618640) (lf 52228882882575) (lf 52228882882575)) (node (lf 5839069255) (lf 9298239979323086733370) (lf 5839069255) (lf 5839069255)) (node (lf 6376087639) (lf 9224002615577585745928) (lf 6376087639) (lf 6376087639)) (node (lf 3227907) (lf 1062960569982206002) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110510650499205) (lf 3359035) (lf 9224480052113669275756) (lf 110510650499205)) (node (lf 130304812884109) (lf 7896026202248525037592) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 88520082178060) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136355549610152) (lf 76973196328972) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 43432789811215) (lf 3408241) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655861) (lf 6715425577628246376478) (lf 3825655861) (lf 3825655861)) (node (lf 7852433491) (lf 1098968476816801825) (lf 7852433491) (lf 7852433491)) (node (lf 139104664576213) (lf 945833992576876558) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615985504407) (lf 1144021519950659638) (lf 100615985504407) (lf 100615985504407)) (node (lf 499761) (lf 7379508373079091216430) (lf 499761) (lf 499761)) (node (lf 16711884953) (lf 137447141326881) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034554964132026) (lf 1125982378402889750) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1319065) (lf 9298059812248247402512) (lf 1319065) (lf 1319065)) (node (lf 99135164195684672269221896) (lf 9150548944137946316878) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114587351) (lf 9076473698983914684424) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 945863679390826564) (lf 3244301) (lf 3244301)))) (node (node (node (lf 122891) (lf 3211591) (lf 122891) (lf 122891)) (node (lf 3288719401) (lf 7379409283991684235292) (lf 3288719401) (lf 3288719401)) (node (lf 114363102478478) (lf 1062927584633036814) (lf 114363102478478) (lf 114363102478478)) (node (lf 132507057873069) (lf 1107962482066505740) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 927837190414786698) (lf 3506553) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622809) (lf 9372080983420424912926) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269653364932) (lf 141303082745906) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528440148023) (lf 1098956382189502478) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84628054252200188107210760) (lf 7895891089861657165840) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515697) (lf 9297996781644673400884) (lf 1515697) (lf 1515697)) (node (lf 16846135515) (lf 115459526344786) (lf 16846135515) (lf 16846135515)) (node (lf 139104664527037) (lf 1107975676206039076) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1026919682362613892) (lf 7379400274593406222360) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1486237360290619402) (lf 9372081032898448162936) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1827037) (lf 909801896486158344) (lf 1827037) (lf 1827037)) (node (lf 3326229) (lf 1062957271581818948) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 9463472261) (lf 3195173) (lf 129749754937414) (lf 9463472261)) (node (lf 11879653541) (lf 8855148807692109463576) (lf 11879653541) (lf 11879653541)) (node (lf 59928820162629) (lf 1157554855733985288) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990851) (lf 9224470989938833129480) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720907) (lf 3227987) (lf 86321394720907) (lf 86321394720907)) (node (lf 1378133375436881971) (lf 7527109337371195686940) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948557) (lf 1157554856673509398) (lf 16174948557) (lf 16174948557)) (node (lf 8523735119) (lf 9224470992137856385036) (lf 8523735119) (lf 8523735119))) (node (node (lf 1237139) (lf 3506559) (lf 1237139) (lf 1237139)) (node (lf 16980091067) (lf 9150395803058917769260) (lf 16980091067) (lf 16980091067)) (node (lf 135804116164759) (lf 141300398407748) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710259286072) (lf 1107967979624480790) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 981871590655541386) (lf 7379409277394614468624) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 117111478853765) (lf 7896161326730020814902) (lf 117111478853765) (lf 117111478853765)) (node (lf 8389369885) (lf 141304022384750) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 1062957271447273522) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133315338247) (lf 3457325) (lf 1107996566927294538) (lf 40133315338247)) (node (lf 7315234853) (lf 7822203197156533583896) (lf 7315234853) (lf 7315234853)) (node (lf 130305886871693) (lf 882782501436162060) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712081637) (lf 675616917301673996) (lf 16712081637) (lf 16712081637))) (node (node (lf 7526974222789667537028) (lf 3440993) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134153036538020) (lf 7379472335485979164702) (lf 134153036538020) (lf 134153036538020)) (node (lf 133604958691475) (lf 909817295487451172) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315731) (lf 1062927584633176078) (lf 16846315731) (lf 16846315731))) (node (node (lf 47830433718279) (lf 878288799225069596) (lf 47830433718279) (lf 47830433718279)) (node (lf 12819325103) (lf 8855364991469339918380) (lf 12819325103) (lf 12819325103)) (node (lf 8120901705) (lf 129749620408353) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140459) (lf 7748542320551616135190) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 86441664369572614550765582) (lf 8043555114444149587984) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5302181895) (lf 9372080998813587701818) (lf 5302181895) (lf 5302181895)) (node (lf 6376054863) (lf 7748272096877392019464) (lf 6376054863) (lf 6376054863)) (node (lf 3318163) (lf 115456103563314) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187435657) (lf 3408193) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877965025420) (lf 7822257240352062128152) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 44535523139599) (lf 1107974028415385612) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846250187) (lf 7453367388276404027404) (lf 16846250187) (lf 16846250187))) (node (node (lf 81604190059559036492267526) (lf 3506545) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8120639541) (lf 7822230222052832739358) (lf 8120639541) (lf 8120639541)) (node (lf 7852433477) (lf 1125990074983677985) (lf 7852433477) (lf 7852433477)) (node (lf 139104664330421) (lf 1107963581578133518) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532435) (lf 1144052856904466556) (lf 118208171532435) (lf 118208171532435)) (node (lf 401441) (lf 8855274920576303972398) (lf 401441) (lf 401441)) (node (lf 67626206978131) (lf 945866977925742625) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727732084845) (lf 945846087204618276) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1315079681447624741) (lf 7822347307946563190800) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912455598217) (lf 9372062995410194464846) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114587295) (lf 9002749773083725561864) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 1107993268392083524) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155211) (lf 3424585) (lf 1155211) (lf 1155211)) (node (lf 3288702993) (lf 8855148809891132719132) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 88520216395790) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 909804097925365772) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 26939175854093) (lf 3219847) (lf 26939175854093) (lf 26939175854093)) (node (lf 8254873651) (lf 9372026945722454507560) (lf 8254873651) (lf 8254873651)) (node (lf 65426915254355) (lf 17247879218) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204444672243) (lf 9224470993237368012814) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7969822190145161576584) (lf 5829873768000938803216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105521) (lf 7822347327737772490804) (lf 2105521) (lf 2105521)) (node (lf 14967070923) (lf 1098993768604794962) (lf 14967070923) (lf 14967070923)) (node (lf 9445872513900345000124) (lf 909817292064899108) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1425576) (lf 8043483061248158040088) (lf 1425576) (lf 1425576)) (node (lf 129207314784459) (lf 111061479989322) (lf 129207314784459) (lf 129207314784459)) (node (lf 1826977) (lf 1098953083654291464) (lf 1826977) (lf 1826977)) (node (lf 3408153) (lf 1098986069003452484) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 13221601413) (lf 3326245) (lf 134148204118086) (lf 13221601413)) (node (lf 3959808045) (lf 6641602569237720039448) (lf 3959808045) (lf 3959808045)) (node (lf 59928551661581) (lf 1157559253780561928) (lf 59928551661581) (lf 59928551661581)) (node (lf 1876165) (lf 7453124193896525578252) (lf 1876165) (lf 1876165))) (node (node (lf 112710479093899) (lf 3359063) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 7896134290838605381660) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 1107974029086474262) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 675618014128947214) (lf 1974385) (lf 1974385))) (node (node (lf 5704491033) (lf 878288798419763216) (lf 5704491033) (lf 5704491033)) (node (lf 12684992669) (lf 7527109346167288709164) (lf 12684992669) (lf 12684992669)) (node (lf 9076798002144061571222) (lf 1157560357318737988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130777) (lf 7748515298953851863062) (lf 16712130777) (lf 16712130777))) (node (node (lf 981886983952547978) (lf 7895918111459421437968) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 8412670172896167502018) (lf 9372062982216054931510) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832853149) (lf 5239505895649074839560) (lf 14832853149) (lf 14832853149)) (node (lf 1056881) (lf 1126007667169984562) (lf 1056881) (lf 1056881)))) (node (node (node (lf 40134926016521) (lf 3162419) (lf 1098993765584846930) (lf 40134926016521)) (node (lf 59926403915789) (lf 7527082313574408159256) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 909815644810723340) (lf 121509793800333) (lf 121509793800333)) (node (lf 15369576617) (lf 8707601870102859120652) (lf 15369576617) (lf 15369576617))) (node (node (lf 7527046286980976582788) (lf 3539297) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65424633258007) (lf 7895981169550786134046) (lf 65424633258007) (lf 65424633258007)) (node (lf 8043744303020015894674) (lf 1157540563961659428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867061) (lf 882783596988366862) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47832446984199) (lf 878304192522305566) (lf 47832446984199) (lf 47832446984199)) (node (lf 12819292319) (lf 9150539918246993887276) (lf 12819292319) (lf 12819292319)) (node (lf 14564384969) (lf 10805428294) (lf 14564384969) (lf 14564384969)) (node (lf 139105067163867) (lf 8707809041183276679190) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 8191210140627843072142) (lf 7822230214356251344912) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120453701) (lf 8855365009061525962828) (lf 44535120453701) (lf 44535120453701)) (node (lf 6375989279) (lf 9224011622776840503304) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 129749754937394) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900803498022609028) (lf 3547567) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3288719375) (lf 9371864807339775852568) (lf 3288719375) (lf 3288719375)) (node (lf 61029271330891) (lf 88520215904270) (lf 61029271330891) (lf 61029271330891)) (node (lf 68727060930605) (lf 9002893890470824935436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96216999387275) (lf 3309941) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639157) (lf 7379535385880762466334) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206611) (lf 4698030113) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150688575524852891828) (lf 9076707889463073259534) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 963870386017198226) (lf 6346364587667236257808) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564857) (lf 9372026949020989390894) (lf 1564857) (lf 1564857)) (node (lf 67626072694859) (lf 111061479833674) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658288700) (lf 882795694300626980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99517413531813) (lf 9372062961325334003728) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399305) (lf 9372081013107238862932) (lf 14027399305) (lf 14027399305)) (node (lf 778273) (lf 909801896485994504) (lf 778273) (lf 778273)) (node (lf 3440913) (lf 909834884250943556) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1663115) (lf 3162443) (lf 1663115) (lf 1663115)) (node (lf 7583703057) (lf 6641602571436743295004) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 1107974028549603342) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368016167116) (lf 8707809035685718540300) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 82208726765350394861289480) (lf 3342715) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 137451705696443) (lf 7600842279266732589100) (lf 137451705696443) (lf 137451705696443)) (node (lf 65426781003847) (lf 141303753916466) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672183) (lf 7748371183765775745046) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12550660253) (lf 7379400270195359711248) (lf 12550660253) (lf 12550660253)) (node (lf 1663171) (lf 9298113875234985246772) (lf 1663171) (lf 1663171)) (node (lf 16846119123) (lf 1126015363751493665) (lf 16846119123) (lf 16846119123)) (node (lf 69827243663455) (lf 945846089083928612) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 10920724719606218129416) (lf 9371648634557661675544) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8634058124478226456770) (lf 1157502079175065608) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1810593) (lf 909801898902110216) (lf 1810593) (lf 1810593)) (node (lf 3391773) (lf 9224480030123436720196) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1138821) (lf 3359007) (lf 1107996566926999622) (lf 1138821)) (node (lf 11342749833) (lf 6862900447727854010392) (lf 11342749833) (lf 11342749833)) (node (lf 1679437) (lf 1157532865501102088) (lf 1679437) (lf 1679437)) (node (lf 1712289) (lf 9003074032256896827400) (lf 1712289) (lf 1712289))) (node (node (lf 42333143932939) (lf 3391821) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879686313) (lf 7600842270470639566876) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 882794047717539862) (lf 5436416017) (lf 5436416017)) (node (lf 9298240007367613317292) (lf 1062926485256241164) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 97316511015049) (lf 3473789) (lf 97316511015049) (lf 97316511015049)) (node (lf 8389107765) (lf 7379508371979579588652) (lf 8389107765) (lf 8389107765)) (node (lf 103366625961301253300994070) (lf 909834887673495620) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144050661371822262) (lf 882787994900512790) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 14698127499) (lf 9150287701274697891856) (lf 14698127499) (lf 14698127499)) (node (lf 1459212463857270853) (lf 9297996782744185028662) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241869901) (lf 1157559260491448428) (lf 6241869901) (lf 6241869901)) (node (lf 140204578889919) (lf 9076861023945032040484) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 4764803079) (lf 3522857) (lf 1126035154961088582) (lf 4764803079)) (node (lf 163830319906826) (lf 7895981166252251250712) (lf 163830319906826) (lf 163830319906826)) (node (lf 130306155323595) (lf 1157507577001721868) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443547845) (lf 9224011624975863758860) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479126669) (lf 3539291) (lf 112710479126669) (lf 112710479126669)) (node (lf 7852171301) (lf 7379454321087469649950) (lf 7852171301) (lf 7852171301)) (node (lf 185823505580115) (lf 882795691481792545) (lf 185823505580115) (lf 185823505580115)) (node (lf 16175177905) (lf 738668408912248846) (lf 16175177905) (lf 16175177905))) (node (node (lf 151738242203672) (lf 878288798956634136) (lf 151738242203672) (lf 151738242203672)) (node (lf 4228341791) (lf 9371783753541599313964) (lf 4228341791) (lf 4228341791)) (node (lf 5973401685) (lf 111061479538758) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979451) (lf 909809593067552790) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14832607389) (lf 7822176171160722800656) (lf 14832607389) (lf 14832607389)) (node (lf 47834058006599) (lf 9298113878533520130106) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832738461) (lf 8707493781512778776584) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 134148203790386) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152083657170950) (lf 3326259) (lf 1108015258624966764) (lf 9740205152083657170950)) (node (lf 103915460010125) (lf 8855247886883911794712) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 1062938032141598732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136355549839528) (lf 909804095509250060) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 25839664226311) (lf 3342701) (lf 25839664226311) (lf 25839664226311)) (node (lf 16577454263) (lf 7379481342685233922078) (lf 16577454263) (lf 16577454263)) (node (lf 5973385299) (lf 90170758905892) (lf 5973385299) (lf 5973385299)) (node (lf 1675405039931916340) (lf 9076680867865308987406) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 87421443301523) (lf 878300894926897196) (lf 87421443301523) (lf 87421443301523)) (node (lf 516145) (lf 9372026947921477763116) (lf 516145) (lf 516145)) (node (lf 14564368537) (lf 135247849635873) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034555501134042) (lf 9076861016248450646038) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 270353) (lf 7527172381168909221904) (lf 270353) (lf 270353)) (node (lf 44535120437257) (lf 9372026965513663807564) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114587355) (lf 7748308125674411048968) (lf 17114587355) (lf 17114587355)) (node (lf 3178761) (lf 137447141654578) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006739467) (lf 3293509) (lf 1006739467) (lf 1006739467)) (node (lf 12819226767) (lf 6198817663272125448220) (lf 12819226767) (lf 12819226767)) (node (lf 122609439694991) (lf 88520216068110) (lf 122609439694991) (lf 122609439694991)) (node (lf 1639371844329504812) (lf 1062926485121712140) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 113811198828687) (lf 3424633) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622745) (lf 7822338308443889827870) (lf 12416622745) (lf 12416622745)) (node (lf 990910679573217476) (lf 115459526115378) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827109511255) (lf 9003074035555431710734) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3825410071) (lf 7526956208386795044880) (lf 3825410071) (lf 3825410071)) (node (lf 1548465) (lf 7822257255745224917044) (lf 1548465) (lf 1548465)) (node (lf 138003542139091) (lf 1062964968028782625) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 1062939679261245476) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 810742502202318980) (lf 6420169582758764707864) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 50032947060747) (lf 9298276037806919712880) (lf 50032947060747) (lf 50032947060747)) (node (lf 729121) (lf 882780298453483528) (lf 729121) (lf 729121)) (node (lf 3195157) (lf 945863681269973060) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597579) (lf 3490079) (lf 1098993765584617542) (lf 1597579)) (node (lf 12416524425) (lf 7822131139562495524888) (lf 12416524425) (lf 12416524425)) (node (lf 59928551710789) (lf 909815644542287880) (lf 59928551710789) (lf 59928551710789)) (node (lf 1876163) (lf 1107960283043577864) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 3359055) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686377) (lf 7379517370382741323804) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 909809593067249686) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574799) (lf 1098955282677874700) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107381) (lf 7896017206044386557996) (lf 12685107381) (lf 12685107381)) (node (lf 135804250415255) (lf 1062957275004371012) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 1062931982679687190) (lf 2039929) (lf 2039929))) (node (node (lf 14698143883) (lf 6641539514444890226704) (lf 14698143883) (lf 14698143883)) (node (lf 117111747322053) (lf 7896134305132256542774) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820701) (lf 141303619682414) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099733975230) (lf 107756837699634) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1122313) (lf 3309867) (lf 1062960570116702282) (lf 1122313)) (node (lf 3288703013) (lf 6641611576436974796824) (lf 3288703013) (lf 3288703013)) (node (lf 112713566560397) (lf 88520081686540) (lf 112713566560397) (lf 112713566560397)) (node (lf 909383) (lf 7453160222693544607756) (lf 909383) (lf 909383))) (node (node (lf 112711552835717) (lf 3342687) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675520925860) (lf 9297915704756752678942) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 118211795902611) (lf 90170758578212) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 882783596854001678) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650343447) (lf 878300893584719896) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243487) (lf 9298077842039919706156) (lf 4228243487) (lf 4228243487)) (node (lf 5973385289) (lf 115459526115398) (lf 5973385289) (lf 5973385289)) (node (lf 1702428837122097210) (lf 1098960780235685910) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10551816850933027094542) (lf 7600833256674315042832) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 47833655336967) (lf 9372026955618059157562) (lf 47833655336967) (lf 47833655336967)) (node (lf 6376087631) (lf 5534662808028219293704) (lf 6376087631) (lf 6376087631)) (node (lf 3252619) (lf 111058056986674) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001325701) (lf 3522875) (lf 1108019656671527022) (lf 92919001325701)) (node (lf 846773498580074636) (lf 9371765728147973521432) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 141296640311308) (lf 1695823) (lf 1695823)) (node (lf 1117024664285675688) (lf 1098955282677383180) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 43433863553039) (lf 3441009) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655833) (lf 6862999530218191224862) (lf 3825655833) (lf 3825655833)) (node (lf 64327403610181) (lf 1157559255659610148) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028053) (lf 1062927584633339918) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118208171548823) (lf 954876383787122766) (lf 118208171548823) (lf 118208171548823)) (node (lf 499745) (lf 7822230230848925761582) (lf 499745) (lf 499745)) (node (lf 9150562459341049888920) (lf 137449758998598) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9298289549712696230074) (lf 882795691481907236) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319057) (lf 7600977371862391160848) (lf 1319057) (lf 1319057)) (node (lf 12101460473106039095304) (lf 9371909873022863589454) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 14967038111) (lf 9224047651573859532808) (lf 14967038111) (lf 14967038111)) (node (lf 3293453) (lf 1062957271447289924) (lf 3293453) (lf 3293453)))) (node (node (node (lf 5033287691) (lf 3227975) (lf 5033287691) (lf 5033287691)) (node (lf 3288719377) (lf 7526983236581629083676) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378728590) (lf 1062938032275816462) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104127639757) (lf 1125976880844423180) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 927837191354310794) (lf 3539321) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1531963) (lf 6641602578033813061672) (lf 1531963) (lf 1531963)) (node (lf 1098999269854716100) (lf 7382384673) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 8523800663) (lf 1107963581578461198) (lf 8523800663) (lf 8523800663))) (node (node (lf 119307280507017) (lf 8043465042451602014224) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515681) (lf 9371783757939645825076) (lf 1515681) (lf 1515681)) (node (lf 122610245066955) (lf 115457378861138) (lf 122610245066955) (lf 122610245066955)) (node (lf 139104127525053) (lf 1125990074983956516) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1026919682631049348) (lf 7526974227183351070744) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 120410416455883) (lf 88520082333708) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827033) (lf 945830694041993224) (lf 1827033) (lf 1827033)) (node (lf 3162391) (lf 9003074065242245660740) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 11074084997) (lf 3227941) (lf 1099008059235991622) (lf 11074084997)) (node (lf 101716168319113) (lf 9297870665461944008728) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388872717) (lf 88519813742600) (lf 44535388872717) (lf 44535388872717)) (node (lf 133056612303042) (lf 6051171644292049518604) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 95117487743115) (lf 3277139) (lf 95117487743115) (lf 95117487743115)) (node (lf 168228903354419) (lf 7527172387765978988572) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027432081) (lf 88520753266710) (lf 14027432081) (lf 14027432081)) (node (lf 8523735087) (lf 9224479999337111142412) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 12685058221) (lf 9297969755648862617644) (lf 12685058221) (lf 12685058221)) (node (lf 135804653068439) (lf 1098986069003108385) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872528070710125068344) (lf 1125982378402398230) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 981886983952629906) (lf 7526983229984559317008) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 125908377247941) (lf 9371900852629469298742) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853205) (lf 1157560360539963508) (lf 14832853205) (lf 14832853205)) (node (lf 1056895) (lf 107759522054194) (lf 1056895) (lf 1056895)))) (node (node (node (lf 40133852209159) (lf 3506477) (lf 1126010965705211978) (lf 40133852209159)) (node (lf 4094009357) (lf 6715425574329711493144) (lf 4094009357) (lf 4094009357)) (node (lf 130306155323589) (lf 76970511835148) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175112361) (lf 738667308058443788) (lf 16175112361) (lf 16175112361))) (node (node (lf 7527046280383705464964) (lf 3473761) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098981675520925860) (lf 7527046288075924013086) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133605361377491) (lf 1157536165915082788) (lf 133605361377491) (lf 133605361377491)) (node (lf 1126035163149394130) (lf 78072707956750) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 47832447000599) (lf 878294296917508126) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325087) (lf 9298086849239174463532) (lf 12819325087) (lf 12819325087)) (node (lf 5973286937) (lf 129753177489478) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140443) (lf 8707773012386257649686) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10671546511) (lf 9150359758868735950864) (lf 10671546511) (lf 10671546511)) (node (lf 5839052807) (lf 9298086864632337252424) (lf 5839052807) (lf 5839052807)) (node (lf 8523604055) (lf 8707502788712033533960) (lf 8523604055) (lf 8523604055)) (node (lf 3326211) (lf 1098993765584617522) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261177481) (lf 3440961) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062952877763625100) (lf 7822320290746845429784) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232104534087) (lf 1125988426924900364) (lf 52232104534087) (lf 52232104534087)) (node (lf 137454793089226) (lf 7748515293456293724172) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 81605370723237347941498886) (lf 3539313) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3825541145) (lf 7896017198347805163550) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530437) (lf 1125990077601628196) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298276040563618513108) (lf 1125977980356050958) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 118209782210711) (lf 5756068777307456864272) (lf 118209782210711) (lf 118209782210711)) (node (lf 1056817) (lf 9297996778346138517550) (lf 1056817) (lf 1056817)) (node (lf 52232909905995) (lf 945866983227408458) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727732084829) (lf 90167335862308) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 160531650773029) (lf 7896134284241535614992) (lf 160531650773029) (lf 160531650773029)) (node (lf 14564270277) (lf 9372081009808703979598) (lf 14564270277) (lf 14564270277)) (node (lf 778333) (lf 9076536749378697986056) (lf 778333) (lf 778333)) (node (lf 3260687) (lf 1126007667170000964) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13624254603) (lf 3457353) (lf 13624254603) (lf 13624254603)) (node (lf 7583703085) (lf 9150296715071022415900) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 141296774529038) (lf 5436465229) (lf 5436465229)) (node (lf 132507057627309) (lf 9002920912068589207564) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361898509) (lf 3244411) (lf 44531361898509) (lf 44531361898509)) (node (lf 11585104751533025091634) (lf 9372080988917983051816) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 48934106587159) (lf 134151224066098) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775538391) (lf 738672805616582678) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 972878685320454280) (lf 6198808649475800924176) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105505) (lf 7896161325630509187124) (lf 2105505) (lf 2105505)) (node (lf 16846151899) (lf 1157559258746617938) (lf 16846151899) (lf 16846151899)) (node (lf 9445872513899808129212) (lf 9002920925262728740900) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1491112) (lf 8855139800492854706200) (lf 1491112) (lf 1491112)) (node (lf 129207314800843) (lf 141303082745889) (lf 129207314800843) (lf 129207314800843)) (node (lf 1810649) (lf 1107960283043250184) (lf 1810649) (lf 1810649)) (node (lf 3424537) (lf 1107993268392411204) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 13221798021) (lf 3408169) (lf 135247849963590) (lf 13221798021)) (node (lf 3959791627) (lf 7379472332187444281368) (lf 3959791627) (lf 3959791627)) (node (lf 100344237589254090412032012) (lf 1125988426656464904) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1876133) (lf 8707502790911056789516) (lf 1876133) (lf 1876133))) (node (node (lf 112711552835723) (lf 3424599) (lf 112711552835723) (lf 112711552835723)) (node (lf 3557187621) (lf 9372026939125384740892) (lf 3557187621) (lf 3557187621)) (node (lf 1728595) (lf 1157560354231730198) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242064) (lf 8707538820807587446798) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5704687641) (lf 878296495001272336) (lf 5704687641) (lf 5704687641)) (node (lf 16980091053) (lf 8043618180232095678508) (lf 16980091053) (lf 16980091053)) (node (lf 1108004270019068054) (lf 1126007667169984545) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16712114393) (lf 8707745990788493377558) (lf 16712114393) (lf 16712114393))) (node (node (lf 1286173) (lf 8043492064049366286352) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 9372080996614564446262) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832804045) (lf 5534653800828964536328) (lf 14832804045) (lf 14832804045)) (node (lf 2105599) (lf 111055641034802) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40134926082057) (lf 3195187) (lf 1108000964973805650) (lf 40134926082057)) (node (lf 90673421238059478307602444) (lf 7600869289869380583448) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 945832893064945676) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712081609) (lf 738667312084975628) (lf 16712081609) (lf 16712081609))) (node (node (lf 1171471) (lf 3359079) (lf 1171471) (lf 1171471)) (node (lf 11437512784544570728470) (lf 8043555122140730982430) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 8929188018558074372242) (lf 1062939679260966945) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528305913909) (lf 7748515294555805351950) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10256632915856673923078) (lf 900827138461597726) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 17114325175) (lf 9298113870836938735660) (lf 17114325175) (lf 17114325175)) (node (lf 16711885015) (lf 8657944646) (lf 16711885015) (lf 16711885015)) (node (lf 139105067032763) (lf 945838392502534166) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1318945) (lf 7600878292670588829712) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 9298086866831360507980) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523603999) (lf 675614714251886600) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 1099008059235991602) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900812294115631236) (lf 3178821) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4228243471) (lf 7896134288639582126104) (lf 4228243471) (lf 4228243471)) (node (lf 61028197556239) (lf 882783596853862414) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722466349) (lf 9076680866765797359628) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938927759) (lf 3342709) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639145) (lf 7527109338470707314718) (lf 12416639145) (lf 12416639145)) (node (lf 134704470319301) (lf 10805100594) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298262528114529304756) (lf 8707809036785230168078) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 963870386419859607) (lf 6420151563962208682000) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564849) (lf 9372062977818008420398) (lf 1564849) (lf 1564849)) (node (lf 12765696389844770185298) (lf 141300801060938) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 114852675792889672121417788) (lf 9002893903664964468772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 95119098552453) (lf 9372080975723843518480) (lf 95119098552453) (lf 95119098552453)) (node (lf 14564270217) (lf 9372026971011221946454) (lf 14564270217) (lf 14564270217)) (node (lf 761945) (lf 945830694041829384) (lf 761945) (lf 761945)) (node (lf 3457297) (lf 9002920942854914785348) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1155085) (lf 3244363) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 7600833263271384809500) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 1125988427059118094) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368016167084) (lf 945832894944395276) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 82209907429036952849072140) (lf 3375485) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548349) (lf 8855220876281263800364) (lf 1548349) (lf 1548349)) (node (lf 47834326425623) (lf 141304022384690) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775308983) (lf 8707601875600417259542) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14698143901) (lf 7600761199080276983824) (lf 14698143901) (lf 14698143901)) (node (lf 1728707) (lf 9371900851529957670964) (lf 1728707) (lf 1728707)) (node (lf 16846119115) (lf 1126015366369067090) (lf 16846119115) (lf 16846119115)) (node (lf 69827243663423) (lf 9002956954059747770404) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1333096279248805896) (lf 6198817661073102192664) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 8043708269824413548682) (lf 725157614459142152) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1777873) (lf 9224281838754483224584) (lf 1777873) (lf 1777873)) (node (lf 3440925) (lf 945866977925742662) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 1204357) (lf 3408159) (lf 1126010965704917062) (lf 1204357)) (node (lf 1384613) (lf 7379409281792660979736) (lf 1384613) (lf 1384613)) (node (lf 44535388921925) (lf 74771488579592) (lf 44535388921925) (lf 44535388921925)) (node (lf 9445732885817342951584) (lf 9076861008551869251592) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 24740957921293) (lf 3457357) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 7379508363183486566428) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 82468069974038) (lf 7583965201) (lf 7583965201)) (node (lf 8523751535) (lf 9003074034455920082956) (lf 8523751535) (lf 8523751535))) (node (node (lf 114908697059465) (lf 3506557) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094009373) (lf 7527082324569524437036) (lf 4094009373) (lf 4094009373)) (node (lf 103367511432038939215052822) (lf 1157536168062566468) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1117028513516011702) (lf 82468070113302) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 12550660243) (lf 6198817656675055681552) (lf 12550660243) (lf 12550660243)) (node (lf 178125984563269) (lf 9371783759039157452854) (lf 178125984563269) (lf 178125984563269)) (node (lf 8389369947) (lf 1108015261510713452) (lf 8389369947) (lf 8389369947)) (node (lf 140204578693311) (lf 1098968476817408036) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 1543626759) (lf 3162411) (lf 8707809069770579001418) (lf 1543626759)) (node (lf 163831125213194) (lf 8043555118842196099096) (lf 163831125213194) (lf 163831125213194)) (node (lf 114912724082829) (lf 738667307118895116) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443547813) (lf 675616913275142156) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 3162463) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025317) (lf 7600815249972386922526) (lf 134702591025317) (lf 134702591025317)) (node (lf 185823505596499) (lf 882795697723179044) (lf 185823505596499) (lf 185823505596499)) (node (lf 1153054011597390000) (lf 8707601871202370748430) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 151738242203676) (lf 878294296514854936) (lf 151738242203676) (lf 151738242203676)) (node (lf 8523341883) (lf 7600977387255553949740) (lf 8523341883) (lf 8523341883)) (node (lf 5973401673) (lf 111059332055110) (lf 5973401673) (lf 5973401673)) (node (lf 68727731871803) (lf 945838390623387670) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 990895282853224588) (lf 6420241635954756255760) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 5302198343) (lf 9371900854828492554298) (lf 5302198343) (lf 5302198343)) (node (lf 16980353181) (lf 630578722004631560) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 135247849635890) (lf 3187075) (lf 3187075)))) (node (node (node (lf 84122371432581) (lf 3506487) (lf 1126029657402884204) (lf 84122371432581)) (node (lf 130304812884133) (lf 9297969744653746339864) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 1157554856002420748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131956697792680) (lf 945832893065084940) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 43431850270727) (lf 3285391) (lf 43431850270727) (lf 43431850270727)) (node (lf 16577388695) (lf 7527055295275178770462) (lf 16577388695) (lf 16577388695)) (node (lf 64327135158341) (lf 90168611422244) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407238955171892) (lf 9224254820455253835790) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 100615582834835) (lf 927848737299611694) (lf 100615582834835) (lf 100615582834835)) (node (lf 516129) (lf 9372062976718496792620) (lf 516129) (lf 516129)) (node (lf 16711885001) (lf 135250735710278) (lf 16711885001) (lf 16711885001)) (node (lf 9372081034555501134010) (lf 1098960780236013590) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1319071) (lf 7822320286348798918672) (lf 1319071) (lf 1319071)) (node (lf 48933166948361) (lf 9372062994310682837068) (lf 48933166948361) (lf 48933166948361)) (node (lf 14967070879) (lf 675614718278418440) (lf 14967070879) (lf 14967070879)) (node (lf 3211529) (lf 1126035154961088562) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106507) (lf 3342661) (lf 106507) (lf 106507)) (node (lf 104465417232526) (lf 6346391615862070296604) (lf 104465417232526) (lf 104465417232526)) (node (lf 122059751022794) (lf 909815644944941070) (lf 122059751022794) (lf 122059751022794)) (node (lf 1639378441399271468) (lf 76973196492812) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 783713206245908618) (lf 3449251) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622837) (lf 7896134291938117009438) (lf 16711622837) (lf 16711622837)) (node (lf 1098999269854716114) (lf 141301337702450) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827109511223) (lf 9076861011850404134926) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5972893719) (lf 7600743184681767469072) (lf 5972893719) (lf 5972893719)) (node (lf 1548449) (lf 7896044232040197341236) (lf 1548449) (lf 1548449)) (node (lf 14832853203) (lf 1157554860700041298) (lf 14832853203) (lf 14832853203)) (node (lf 139105067180221) (lf 90167336026148) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1026919682631073957) (lf 6641530511643681980440) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1486230763086635018) (lf 9372063014101892137072) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 663585) (lf 882780301137838088) (lf 663585) (lf 663585)) (node (lf 3277077) (lf 9002956971651933814852) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597587) (lf 3522847) (lf 1108000964973576262) (lf 1597587)) (node (lf 1515689) (lf 7895918115857467949080) (lf 1515689) (lf 1515689)) (node (lf 42336231399437) (lf 945844441561317384) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990891) (lf 1125974681821495304) (lf 1990891) (lf 1990891))) (node (node (lf 9887797121270329483274) (lf 3162451) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686353) (lf 7896026204447548293148) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 945838390623084566) (lf 14027448465) (lf 14027448465)) (node (lf 69826572574767) (lf 1107962482066833420) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674638256168252850312) (lf 3441023) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107373) (lf 8043591158634331406380) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068499) (lf 1157554859760517188) (lf 135804653068499) (lf 135804653068499)) (node (lf 13872528070710259515480) (lf 82470754467862) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14698373267) (lf 6715326490739862650896) (lf 14698373267) (lf 14698373267)) (node (lf 125907840344261) (lf 9150512902146787754038) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369933) (lf 135250735710318) (lf 8389369933) (lf 8389369933)) (node (lf 1153061709118423230) (lf 909834881834975282) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 13745036271623) (lf 3326251) (lf 9003074068540780544074) (lf 13745036271623)) (node (lf 3288702989) (lf 7379481339386699038744) (lf 3288702989) (lf 3288702989)) (node (lf 130306960629963) (lf 882782497342234636) (lf 130306960629963) (lf 130306960629963)) (node (lf 974919) (lf 7748308127873434304524) (lf 974919) (lf 974919))) (node (node (lf 112711552966797) (lf 3375457) (lf 112711552966797) (lf 112711552966797)) (node (lf 134153036562613) (lf 6641602572536254922782) (lf 134153036562613) (lf 134153036562613)) (node (lf 133605361361107) (lf 90168611094564) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846348531) (lf 78070023602190) (lf 16846348531) (lf 16846348531))) (node (node (lf 47830836387863) (lf 878304192119652376) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341855) (lf 9371864818334892130348) (lf 8523341855) (lf 8523341855)) (node (lf 8120901717) (lf 115457378631750) (lf 8120901717) (lf 8120901717)) (node (lf 1702429936633724986) (lf 1107967979624644630) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10551960982613844549654) (lf 7822194185559232315408) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4899528711) (lf 9298276008120105762874) (lf 4899528711) (lf 4899528711)) (node (lf 8523604059) (lf 7231763262812585050120) (lf 8523604059) (lf 8523604059)) (node (lf 3260675) (lf 1107996566926999602) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110511187370117) (lf 3350935) (lf 1126035154961088622) (lf 110511187370117)) (node (lf 1062952877965025444) (lf 7379535382582227583000) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 44535523139655) (lf 1098966829160628236) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846266603) (lf 1125976880844259340) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789794827) (lf 3457393) (lf 43432789794827) (lf 43432789794827)) (node (lf 8120639543) (lf 7379508364282998194206) (lf 8120639543) (lf 8120639543)) (node (lf 5973385285) (lf 1107975679092113444) (lf 5973385285) (lf 5973385285)) (node (lf 136905641074869) (lf 78072708120590) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118209782161559) (lf 1135020368882270286) (lf 118209782161559) (lf 118209782161559)) (node (lf 466993) (lf 7600896323561772761134) (lf 466993) (lf 466993)) (node (lf 1794139) (lf 137447611514950) (lf 1794139) (lf 1794139)) (node (lf 9372076526007534436538) (lf 90164651507748) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1351717) (lf 7896125277042280857616) (lf 1351717) (lf 1351717)) (node (lf 12101460473106039078920) (lf 9298239990318203011150) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17114587343) (lf 738665110377365512) (lf 17114587343) (lf 17114587343)) (node (lf 3326221) (lf 107759522070596) (lf 3326221) (lf 3326221)))) (node (node (node (lf 614411) (lf 3260743) (lf 614411) (lf 614411)) (node (lf 7583703087) (lf 7600770212876601507868) (lf 7583703087) (lf 7583703087)) (node (lf 122059751022734) (lf 1062927586042937358) (lf 122059751022734) (lf 122059751022734)) (node (lf 130307900154029) (lf 7748542315054057996300) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1187857) (lf 3162491) (lf 1187857) (lf 1187857)) (node (lf 4094124083) (lf 7379508369780556333096) (lf 4094124083) (lf 4094124083)) (node (lf 1761367) (lf 10805428274) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 1125977980356378638) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 828750302635278472) (lf 9297843639466133225488) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2105529) (lf 7822320306140008218676) (lf 2105529) (lf 2105529)) (node (lf 138003676356819) (lf 141301337931858) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872513900345131228) (lf 7748542328248197529636) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12282355881) (lf 7600761203478323494936) (lf 12282355881) (lf 12282355881)) (node (lf 129206509478091) (lf 88520216551438) (lf 129206509478091) (lf 129206509478091)) (node (lf 1827025) (lf 1062924286098456584) (lf 1827025) (lf 1827025)) (node (lf 3211543) (lf 9076861041537218084932) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 13221568645) (lf 3260709) (lf 1108015258624950342) (lf 13221568645)) (node (lf 12416524453) (lf 9371657641756916432920) (lf 12416524453) (lf 12416524453)) (node (lf 59929625468997) (lf 141296371875848) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941733) (lf 7231763265011608305676) (lf 1941733) (lf 1941733))) (node (node (lf 112709673787531) (lf 3293523) (lf 112709673787531) (lf 112709673787531)) (node (lf 168229171789875) (lf 7600977378459460927516) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948553) (lf 141297311399958) (lf 16174948553) (lf 16174948553)) (node (lf 7449731119) (lf 675618012786769934) (lf 7449731119) (lf 7449731119))) (node (node (lf 1728659) (lf 878285499884830736) (lf 1728659) (lf 1728659)) (node (lf 12685058205) (lf 9371756731943835041836) (lf 12685058205) (lf 12685058205)) (node (lf 1108007568621101266) (lf 1098986072023400516) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16712130805) (lf 882787995034877974) (lf 16712130805) (lf 16712130805))) (node (node (lf 981886983952629898) (lf 7600770206279531741200) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 117111747289221) (lf 9371909859828724056118) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853197) (lf 1157562559563251828) (lf 14832853197) (lf 14832853197)) (node (lf 1056893) (lf 1098986069003108402) (lf 1056893) (lf 1056893)))) (node (node (node (lf 22541666230281) (lf 3359023) (lf 1062964968163213394) (lf 22541666230281)) (node (lf 7315234829) (lf 6862999526919656341528) (lf 7315234829) (lf 7315234829)) (node (lf 114912724033677) (lf 88520081850380) (lf 114912724033677) (lf 114912724033677)) (node (lf 16711983305) (lf 738667309400621068) (lf 16711983305) (lf 16711983305))) (node (node (lf 7527046286980976582794) (lf 3490145) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499191) (lf 7600833264370896437278) (lf 1499191) (lf 1499191)) (node (lf 120410953375891) (lf 945846087204503585) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 1098956382189010958) (lf 2007157) (lf 2007157))) (node (node (lf 30238650327047) (lf 878296495940796446) (lf 30238650327047) (lf 30238650327047)) (node (lf 17114325179) (lf 9371873825534146887724) (lf 17114325179) (lf 17114325179)) (node (lf 8120901657) (lf 141303082745926) (lf 8120901657) (lf 8120901657)) (node (lf 139105067229403) (lf 909809595483504662) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 12819095695) (lf 7527055287578597376016) (lf 12819095695) (lf 12819095695)) (node (lf 12027664488512367419398) (lf 9372026963314640552008) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 6376054815) (lf 639585921259388936) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 1108000964973576242) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261243017) (lf 3506497) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488437388) (lf 7896107267041817853976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028197556295) (lf 725162012908371982) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 8707745985290935238668) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044522893318) (lf 3178869) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8120639529) (lf 7600878300367170224158) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771155) (lf 1157562554194542628) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040563618513076) (lf 909805197436993550) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 819742003801809042) (lf 5829855753602429288464) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 96718788214909369626001440) (lf 9371783754641110941742) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626341195859) (lf 1062960569982205985) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727329366077) (lf 882795691616272420) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 160532187643941) (lf 7896161305839299887120) (lf 160532187643941) (lf 160532187643941)) (node (lf 119310502109321) (lf 9298239993616737894484) (lf 119310502109321) (lf 119310502109321)) (node (lf 778329) (lf 9224110701968642834440) (lf 778329) (lf 778329)) (node (lf 3375377) (lf 7748542345840383574084) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1171595) (lf 3490121) (lf 1171595) (lf 1171595)) (node (lf 3288670225) (lf 9371657643955939688476) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 1098966829294845966) (lf 5436465225) (lf 5436465225)) (node (lf 130307497500845) (lf 9076707888363561631756) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 26939175854089) (lf 3277179) (lf 26939175854089) (lf 26939175854089)) (node (lf 16845873339) (lf 6641611587432091074604) (lf 16845873339) (lf 16845873339)) (node (lf 65426915254295) (lf 141303619682354) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775538359) (lf 738672806958759958) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10671595667) (lf 6420169578360718196752) (lf 10671595667) (lf 10671595667)) (node (lf 9445588753034933305504) (lf 8855392017465150701620) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003407855819) (lf 1108000967859552338) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872510601273245884) (lf 9076707901557701165092) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1491118) (lf 9150287705672744402968) (lf 1491118) (lf 1491118)) (node (lf 129206509461643) (lf 725156514947497992) (lf 129206509461643) (lf 129206509461643)) (node (lf 1810641) (lf 1125974681821167624) (lf 1810641) (lf 1810641)) (node (lf 3490073) (lf 1126007667170328644) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 882795696314450053) (lf 3424553) (lf 137447141654598) (lf 882795696314450053)) (node (lf 3959808011) (lf 7527046284777389129752) (lf 3959808011) (lf 3959808011)) (node (lf 100344827939109294114947084) (lf 639588115115261964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443613413) (lf 639588120282644492) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321394720901) (lf 3359067) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987412517) (lf 9372080982320913285148) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033618231379) (lf 1125988427595989014) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323012656) (lf 675618016813301774) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 5704687645) (lf 878297594512916496) (lf 5704687645) (lf 5704687645)) (node (lf 16980091037) (lf 8855274919476792344620) (lf 16980091037) (lf 16980091037)) (node (lf 1108007568621101206) (lf 1126007669787672644) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9445854497302812229816) (lf 882787997719232534) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164998020239958028) (lf 8855148803294062952464) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8412634141899923931268) (lf 8855364999165921312826) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353237) (lf 630578717978099720) (lf 16980353237) (lf 16980353237)) (node (lf 2105597) (lf 115454224416818) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9740061028098951421958) (lf 3227955) (lf 1126015363751723090) (lf 9740061028098951421958)) (node (lf 97318390243469) (lf 7822230218754297856024) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 945844441829752844) (lf 130306960629901) (lf 130306960629901)) (node (lf 16712081577) (lf 9002749775282748817420) (lf 16712081577) (lf 16712081577))) (node (node (lf 17043571204107) (lf 3178861) (lf 17043571204107) (lf 17043571204107)) (node (lf 12416639127) (lf 8855211861385427648542) (lf 12416639127) (lf 12416639127)) (node (lf 8929206032956583854226) (lf 1062939682818326564) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329169461) (lf 8707745986390446866446) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256777031044749778950) (lf 918841536971112478) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819226783) (lf 9371900847131911159852) (lf 12819226783) (lf 12819226783)) (node (lf 14564384921) (lf 17247879238) (lf 14564384921) (lf 14564384921)) (node (lf 140204578791643) (lf 9002956946363166375958) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 270367) (lf 7896026197850478526480) (lf 270367) (lf 270367)) (node (lf 40136939708425) (lf 9371873843126332932172) (lf 40136939708425) (lf 40136939708425)) (node (lf 105785658223678075989245982) (lf 7231799291609604079624) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3514795) (lf 1126029657402867762) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652502148) (lf 3195205) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7449468943) (lf 8043744270026546003992) (lf 7449468943) (lf 7449468943)) (node (lf 61028197523471) (lf 882794047180668942) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 9224254819355742208012) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124972175) (lf 3252619) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639129) (lf 7822257243650597011486) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771141) (lf 8657616946) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040562678857908) (lf 945833994456023054) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 963870386419851410) (lf 6641512492847125954576) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564833) (lf 7822239241346715402292) (lf 1564833) (lf 1564833)) (node (lf 12765696389844770185290) (lf 1098989370558283850) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 114852675792886373586534460) (lf 9076680879959936892964) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 99517145063557) (lf 5829873772398985314328) (lf 99517145063557) (lf 99517145063557)) (node (lf 972891882211803272) (lf 9372081014206750490710) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 761937) (lf 74774173073416) (lf 761937) (lf 761937)) (node (lf 3490065) (lf 9076707919149887209540) (lf 3490065) (lf 3490065)))) (node (node (node (lf 15944059559947) (lf 3260747) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879702697) (lf 7895981168451274506268) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 738678859641421846) (lf 7583965261) (lf 7583965261)) (node (lf 8855504637150434525356) (lf 9002956940865608237068) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 82209907429036952849072136) (lf 3391869) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124085) (lf 9371729710346070769708) (lf 4094124085) (lf 4094124085)) (node (lf 65426781003799) (lf 107756837699617) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805995245751) (lf 738672809643114518) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12550643859) (lf 7822122127965194256400) (lf 12550643859) (lf 12550643859)) (node (lf 1613893) (lf 9298239976024551850036) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029675210) (lf 1157562557281550418) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186634616894) (lf 9224317882944665042980) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10920724719606218129416) (lf 6346391613663047041048) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8634004080183119200394) (lf 738678858701897736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105561) (lf 945830695921139720) (lf 2105561) (lf 2105561)) (node (lf 3473693) (lf 1062960569982206022) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p37479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x304c8a983d90f462e648a58b91119a1eec40f91510a6e293402b81fd15e1454e16b82d915e2015c5265151869e304c1ec879d0f462e648a58b91119a1eec47287a117361e4c2ff85f9229f1c548a6c6b709d92e461a7879d0f462e643c986030bf217c4350847f08f2121c5c58b911382112c081846ea29709e413d8af100aa27028a4c34f0f3a1e8c5cc879f173a0e345c5865907b2304a5c3c27b1067121c080434f8c2e20cc3ce87a117361e8c3cf85ff0bf219ec5c3834f0a5e14cc5ca8b89228f0e34272514584f6121c3505141860a1d7a1a7cb870f461e7c419867b0cfa1e742fc837506d245041a79143952202bc0d3434f8cae1e743d08b9b0f462e643cf8b9d0f2617fc1ba836f0b260c2c3af913f11fe0d3c16b82d90f722bc452688cb02ea1a8402b8483171145063ce87a117361e7c5ce85ff0bf21adc35c84e7172944fe18585930e2a1d7c471913d920223fa83cc60306ea0dcc0538110970f2e1c83c5131a0ea0e2a83cc7a10f4619121c1c38320eb219c40d81d898f32064432c8ab10c92e1e3d1879f106619f43ce87a117362e744a5836f06d20d8463c86150d6643245b186bb22662e1a63cc6ad0c2920ce1b4883306de18243d0860f0f3e41d483c48338f3a1e845cd879f173a31e441986b70d7244c45ca86510c121e8c3d0879f0c06191432181db21e21a12419d13d039e195c3ce87a317321e7c5ce879300fa092458c8275061208f441888330f721ef446589050ebe177c350513d98f2194430786090cae1e743d087a317321e7c5ce87930c0617e41ba8369034e2a442c9830b0ebe23fc3dc88cb22721b5489a90f10d0a2e2c0ed847f15e244ee13c86a0a2730da41b782ae98f3183c304879d0f422e6c3cf8b9d0bf20dd41b48b630dae1aec89881a718f2314289bc1db0c8944d63d087a30c852e1e17d8b86a267365c1798cf6a263182403e86570f3a1e845cd87a317321e7c5ce87930bfe17e483c81cf04922c643428275061208f421e883309da1ef45ca89050d72162c3af50798f3a1e845cd879f173a0dbc1b482b516c61aec666d079199944be85688e2a25b36543158d8ca257311c1188cc098f331e454851298bf20dd41b481a698f31e742ff837506de0da408982af02e22d8c08c8a4c98a31e744a585f906ea0dbc1b481a7152231440088c79199a0ad45b19079853a33da63cc79d0bfe0dd41b79079002a2e540ba811b14993146628879d0c060dd41b9836900ee043463c81f513820814043824d163131e663c879d0c060dd41b98c1b021e03c44e0512780da0f9a892cd5108ae364a891c2f32101448603b819aa23f129c44ac003112a231c3d7511d836a064a88dc003008a1f143d25119881e08c407889aa8f8b23c43e251178e0a362288ac117222701dc0085111854a0762887c55b094944361798296a2171e742e78606a2131e6429485ab0bd143d624890f482ff060c0bf8010a20f01cc05a50fd8bd243f445951018f2a160c39485e922021dfa882c68d220717a48579101921222ba87fc35710aa43f63dd88e50e2543ee0e4831106620dda87cc6ab0c2943de13e8252a1eb0e341ef50f380e600420cbc54109cd06560cb800b032943ae1bc848b0b8643bc875860707da15041d150f1871a167422150ef8b2a165c1d150ed87da11a2875c48b08d143a61bc83a0a1cf01cc05850e58d5e1c0a871c2f30531438629490daa1bf1f0445d50dd8f76239286dc5e90ff6240445848b78f7e22dc2f450d9861220d62c7865f047a108441a88899172222286bc357215e2144484c90b12111fbe47987eea1ab186c1d050d38c9e1a0a868c64f0cfd30a66158c2906ed433e142831503b6093266accd519ae0dda866c1cb217217fc1bb50cb8d5e1852864c1db062a0ab2863c64f218b185c30a50c3862a0a141bb416f839605ba860c64f0c2942fe2d18776a127129c84987eea17b231c4155065a0ca089a85dc6210c2905ce0e5854902e542e60e58172a16f0de400850b590fa224a47cc8ab11f11f4e46f87d29097242c42550b387c61072858c40507d11e0e3ca85b90f0542be3ca8782a15b24043fd50ab8f2e1e6c33150a9912623d646f88f4a14f17a444f890b115d429631386148d871b0c3638529093e17a428188af1137242c44d488d9192242c4464897894a1ece44b86c70f66236a45fc8f1117d1fc646387f0a1471e8c3cf879d17aa1a3c5e750a186e60da400e801b04ad427e83683ea8f571eac001509d80de426e1f5906504514266038907a8f6f1edc4175097905a1ec600187b30f611f4647987d0a12b005c008509391e6224243ec8df10f920a642e88f110751eb641481d50f5a205240dc7b71035420e3d1879f210542461bd801b085a0e8a847c811104d423682f888ea0b3000c82c81d88fc723c43f1508b8d761ae4844c29720fe1292843c8ab112d42164638894a10710ac33d5081894e0a6483fc8971156210a83ecd9108ae352283dc01b002141e62ff85f9003a13b283bc83b102323c4408507585561b5a839c29f052d1f2647887c8a0e3231c420506f87d241b6001887d11be1eaa835c06f07d141a63758bd2a0cf41841c35065905a418e4558880a0c321ec82fc8f110b941760eb905b8006416640888f10f49415e1198cc8a0ab01c4008486b91e621aa829c8df1051414624182790d3d) (ReplayFast.packedGroup 6 0x2d123ddc7a30f42180c2ff83df0c8507860f181e10f3a1e8c5e2879f1792293432d87bb165d29360f08ceb03c633043ce8a4d06de0da41554b5987b20e7a58cc38b15e331e40eb4a998f461e84108864495231f043f04a5b86e6078c3ce81e10f3e2f243d18bc506d2095c597865b2255293614e8b7093a31e843cf85ff0bf21b5c1a786ad09c91efe301837506e6015408841e38c3a1e8c3d082070c8907860f087bf0f3e1e8c34087a110ea076c0f1864483c31efc0f088750c46270610381ea90eb1e7c3d188750d01252e1c3888598f207523dfc7a10f3a2f1c3cf8bc90f7e1aec4428b708f7f1e7c3d1868100fa195c3ce8bc50f26180c2f8837306c2185c33d865112962a6405189d1038a09ec24386a111a61efc3ef80fd017a099c2368b59019a2efa4a5c79d0f3e2f243c981c10b260c2c3af89070f7e20040cf48cb8f7a233a442c79f06de1e8c340824906d21a1635b82b483c31e7c3d186810cae1e843ce8bc717921e4c2ff837506de0da40f080a91532004c0ba888514b62dc429b82d9227e1adc00c82b48d031a143048680910b1e843ce8bc705a61e7c5e486bb0cae1e4c2ff837506de07840548a9902ea44fc29b8a5a83c3195c3d0879d178e1e7c5e487930bfe17e41ba836f06d221d400a81e116e205d40d386bb05a6296c54c8537227d21d61b98369049920c61b9836910620784009825690630dcc1b480110f76076c02e809504a51eee1b98369049d1b7e3d187a10c8a015c32146d9822e0042326c8d110e90d3e36f860b0db10d2e30b864284eb0064008423d8f461e843cf879d0f2617fc2fc8b9d17322e6c1a58b89090614cc4428af10c9a2c6413a865b0d4223343dd8873047a2e5c1e7423d847a01f43ce894b149a0d2c5c4860306ea0dcc01680390222270211ec79d0f462e641a58b8909061e845cd879f173a193458c865b0f2609d435088cb0f7220c4578834f1b0a1aec5b1830906de0da411e81cf056919363ce8af10f422e6c1a5879f173a0dbc1b48a910d762d8c15a87a30f42078c0ed864c972f0dfc2764b8b8f822092548c79d0f422e6c4a58a4d05b22bc43d18b9906962e242998483069e1e7c5ce87930c0617e46c287150cb223a45c587bd10ea2e5c1e78a9106fe112a5cbc79d129629341a58b89005a00e483c89c092971e743d18b990f3e2e74578834f2292361432c8b8b172e22144a585ff0bf20dd41b784ed09ce05c4850811500220274628514995e21e743d08b9b0f3e2e741b783690d760abc5b14b9795e222143ce87a317321e845cd834f0f3e2e742ff85f906ea0dbc1b48b190cb6361435d8b6309da0ad40ba861b002e2e5610c81e895e31e8c3d0834b172d2a4603e879d0f462e643d08b9b06962e2429984830f260b6438a88e50f762bc40e187db1522028c4e0827b02012bc603e879d0f462e643d08b9b06962e24299879f173a1e4c89f914b0cb227040538b8a910b1e743d08b9b06961e7c5ce894b172a1ae444290d5000e006c8a18c50910b1e7c3ce8b9d0f422e6c5ca86b90f462e641a58b89069e180c2fc836f06d222145c5844b00fa450c6c2865b1632029c05789c11522455416b82d322922bc28a1c7a30f422e5e30c8642910b19641c08d0e90671e843cf836f06d2189436f83a3003a0aaa1a5d14306fe1e743d18b99172e2e2c23f879f173a19642c787a117361e4c1b78369106601f42108885110e1ee43de88cb120a1a841a5827504f21d7c58c8af10d6e1aec8a4cb6303b60ad2419c79d172e2e2c419802d0c060dd41b98111229227028a1c833005a17fc30183de972f1e8c3d085ff0bf2450c5cb838d0c8a454630c84ec972f1e743d18b9922862bc4419802d0f3e2e742ff837506de2e5c32d8b1920f2270401b9150972f1e7c3ce8b9d0f422e6c5ca86b9069e361430c8b96a2a7044c0085143a2860d3c8a98d850c76455c5cbc34f0f3a1e843cf85ff0be21b5435486ad1b12359c69b851709f62e5a8abc833005a17fc87a51538f3a1e845cd879f173a17fc2fc86b70d722e541c684eca29b01d40085143906600b41a7879d0f462e643cf8b9d0c0617fc2fc865b22a62c6483c89c12286112c03e80af152245545ca9157229a452a8abc833005a1e743d08b9b0bfe0dd41b7853722a1452e3cf879d173a0c2c2c981c50f422e6c3c9914aa2ab1e7c3ce8b9d0616164c0e287a117361e4c35c852f22971c548aa88e2a2871e743d18b990f3e2e7432d8b19106600b42ff85f906ea0dbc1b4838d172a05d4526811b228545263ce87a317321e7c5ce8659069e311c044912915212e4603d801090670d3c3ce87a317321e7c5ce86030bf22e4432d865916322e2c8a9914b2292112c03e80a7015e270454881c504f6164c18588330fb245563dc87fb033d454e3ce87a1173617fc1ba836f05b2454c8a8c1751499452e3ce87a117362e54297879f173a1ae43d18b99172219645c5865b16320d3c3c9837306d21c5447287bb0fb6452c83c8c1b1382186413d86df106644dc12b514b8f3a1e845cd8b950a5e1e7c5ce86b90f261c5447287bb0fb61e8c5cc8b910cb22e2c32d8b19069e180c2fc914b10660f64225483380fa029c4e081c510652e461a7879d0f422e6c3d18b990f3e2e743c98c1307b2452c5c888cd0f7623948a99151172a1ae42978714a2a31e743d08b9b069e)) (q (ReplayFast.packedGroup 6 0x13922ecc7a30f3a2bcc2d58bdd01c604a42ff85f10b5a2f441b083750b622ba40dd8519093a1e7c5f4859307c2176405e80df13b203945ad826d175a1f0c44f85610e42153c08b807b033a06641b482fa975b038c094879d0f4607041b9836f06d20d843eb80ff005a058c8668a6095e71e7c3ce87a317d22bcc5d68727178d2bce579836906c20bea5e3c3e10f3e1e743d18be90616164c3d08be70f260dbc1b4855f113e1f0c47e914b0eb52bce2a780e302521e7c3ce87a30bfe17c41ba836f06c2194c3a286af0d660b2428d823d17ba04d43f94853906a046c530483581c604a48a047f382e22982375c4a909c91a163d1879d002e0e5c07b8bd881c71e7c3ce87a317d20c2c2c987a117ce1e4c1b7836901c61ee447f81e30dd6195c63c875f0d0a2e02375c1e302a61e8c3ce837306de0da41b08257168a1bac3f9823318511fce375879d0f46054c1b4837303c6095c11b8b448dd71e743d181e301c61ee447f879f17d20c2c2c987a117ce1e4c63c875f17021adc8ad43458d6e0aba195c6290741052603b915281ef1e8c3ce85ff06ea0dbc08d817514c1038e3cf879d0f462fa418581c102a61e845f387930c0617fc2fc837506e61fcc47180f71702038c530853705b205ac016811b02222f644ec803700722bcc5db8149039e076c5a28087229e09cc1bf838d03c2120441a41498f260dbc1b4814881c717fc1ba836f02e2054c3ce87a10f46180c1ba837301c62764088805100a6192a071c79d0f421e8c5f3832b17ba038c16b834515e5038e3ce87a301ee2e041958bdd10a607043cf879d0f462fa4185879311c61e845f385290dd60d5c45885ff06ea0dbc1b4817501c600540a4c2b50d6e1c52071c36f0f3a1e843d18be70a5225443c9836901c600440a482af0d6e1c42071c79d0f421e8c5f385290f3e2fa42c981c102a61e4c30185f1178e2ba42db832d0bd22d6c240847b14b62f4407183f108d12f1e3d1879d029608f4190818b17590d161ba836f0bfe05d43ce87a10f462f9c29488b10f3e2fa42c981c112a21e4c02b804d176e12142f491090b6e2f845748145178d0cae3ce87a310a61e7c5f4830b03821e845f38793029a053c574823d059e0cac1ab879d0f4603dc5c087a10bfe0dd41b78175068a1bac4ec80510c951bae0a987a30f3a09dc1398af3219e2d121a2c7a30f3a014c02b89d904ee2bca07bc853100e1e7c3ce87a317d20c2c0e081530f422f9c3c9860306ea0dcc169811914c21bac2eb85290a662f745db9141029a053c574823d06560d5c0d980bd021a276407b87a30f3a17fc1b7834504ee03cc57981b300ae2ba40a690b881ef1e743d187a117ce1bac2998bb70a522f742eb811914c20b4c42988070f3e2fa418581c102a61e4c612814d029e2ba411e832b06ae06cc13b80f715e6015c5fd46eb8f3a1e8c3d08be705a61e7c5f486bb11c6161e3c9871482931e743d087a317ce05240a38bdd0dd608f20a9c79d0f464524530915d170245548ab8ccd0f3a1e8c0a98ae9229229840e1895100e605fc2c38011175a23f40c083250f862f8440285b1035d161e3cf879d0f462fa43d08be722ba2e0435d8305199a25443c9807302fe00445d6818117c2161c393875aa2af1e7c3ce87a30f424574666815315d24524530895106de0d84094812f025a2f7411e82c90dfe01cc00881170956455c31286d690432344410515d86de0da40f182aaa2b31e843cf84dd0d5a1b523fac8e70fe933363ce87a3229229841b783690032006c66686191f7f0aac4e84ccd8f3a1e8c2ff85f906de0da48ac415380e61e8c3ce879f17d225443d08be706de0da41b081531f7e0b240a880110032006c1558b810d76333430c89d09f7f054c039879d0f461e7c5f489510f422f9c30185ff0be20dd41b7836906c20b1c0dd8fbf0022426400c801305562e0435d83df176e1eec30c90a1a142350a8abc7a10f3e17fc2fc84ab09ca0d3a7dfc79d0f461b843d08be72292298416c8537038601f43cf8be90f2605dc08b8a9d0956164c18586b7033e44bc38841538f3a1e8c8a48a610f42054c38286a90d6212ae3ce87a30bfe17e41b78369055e139c8ab4153847a1e8c3ce87a117ce01cc4a88153002245843758bdd06d20dbc00c82ab1702006c8a48a610f3e2fa42ff85f90232047454e8bd9015202ac0bd817d09ca12ac0f08681175a2f843a48a4d0e4e0a447df41538f3a1e843d18be70bfe17c48ae86eb17ba054c08b851aa2bb1e743d1914914c217fc2f88113022e327428d915ca2c333ec3d1879d06de0da400c82ab19a20a745c0515f80e6454a8aec13517b9456e1b783690569456627682b522af2f6408e8b80a2ab046454e5149a282044c8a4484991da0af43e08848a29345243d1879d12a243ca8a5c6b70d760abc5c051498bfe0dd41b7801302e945061ba836f0bfe05c289fc1c10b62436e86d819ea143306c1df8d18a0f301e40084c798d7645021a5c7a30f420d2a3eecc51115d1ef63de87dc98a3242c4024bc7831a00425e2c7a10f3e1e7435487030e0a1b5c27782b705362efe2518b9ba0fe0a52597cc9319d60dbc1b082c91b120aec11e4a4d8f461e7c3ce8a4d165e2fa25ccc55b22452e5e63c83889713183c36a4b718c4e07aa5b1c7a10f3e1e745f586eb17bd2cbe32e8b48949b1e8c3ce86590cbe) (q (ReplayFast.packedGroup 6 0x21e2054c79d0f3e0dd41b785ff02ea298c07b85f90ff5026e07b879f0f3a180c2ff801b00320f7c41890a1177102663cf879d12a6026c3d38aeb013202a400847a78f3e1e744a983750be20d840dd915f0153006c05580a911ca2d2204dc79f0f3a20cc5dc860306e60dd412b810f13ba001c07b879f0f3a254c1ba85ff0bf217c41b7817514c6457c08b81810072139c28c8be318222f6c24f8bde81331e743cf860306e60dd412b810f13ba038c3d185f100ea026404d846916921a045e48bd50cba1e9a419c2570bfe180c1ef801b104b03dc3cf879d12a60dd42ff85f906de0da40ba8a6300e6004408b8197055e2f6c08e8b82900303dc3cf879d06de0da454f811b02322f6c5c1838d056a076c05d47df81ee1e7c3ce83750bf20dbc1b481a7056a2a7c08c8b8284af1e7c3ce87a117d620cc42e883312a20f64526879d0f3e27444ee81c5005a296c45c87df01fe040440088d510b6209446788d111d21e845f5879304ae2bd402b821914c614dc4188714900301f4071879f0f3a1e4c30185f90d3e1a84400865710ea340a12bc1f900fa1e8c3d0879f0f3a180c2fc837306d207fc0e786450c2e112c12b8bc901162d2252dc79d0f3e20cc4a8802d0f422fac411821115ea0b5c0fe49d190660f643cf879d06ea180c1b9810d00a6298c4e88a5b17b623945a480a302362a7a472c79d0f3e2f2407b80e30f4608ac32e86811b0a23946874a5b81ee17fc2fc84ec93a31e7c3ce80f70bfe17e405289d0949b03dc3cf879d01c60dd430185ff0bf20dcc243847f13ba2f240868053014a298c4e8ca9f0ff7046c3fd495181c61e7c3ce827904f62bd402a89dc90031e7c3ce86030be2117c40048e581ee1e7c3ce85ff0bf20dfc26987fa90671e843d182110c9520c607b879f0f3a1e845f585ff0bf20dbc1b482b509da2e0c35e8bda900311bc5ea47fb89da2f6a3fbc8d30dbf22e43ef40fd84f6121c07e40f78c321adc3cf879d0f422fac3d1879306ea17e41b480f70ff6450c40081a7153e1b7c53182d90a6e1c5447288e70fb623343fb87bf0c891fde0e0802d01c61e7c3ce879306e60da44ee805904f6121c8a282190fee040236fc0f70c321b7a400c0f70c321e7c3ce88010dbe298a400c07d01ee00b435b879f0f3a1e845f580e30f26070c16c85370e2a239447387db10022e1c4ee48018f4203dc8a186190f46015432247fb81ee00b430c86b70f3e1e743d08beb12a6038c3d1879306ea17e41b48007002e004c4e881a7153e07043fd8bb90c96120c299804d0092298c4ee82d904f61c5447288e70fb623340809145010e195c4188b488ff71e7c3ce83690bf20dd400981a7153e070400a802d0d6e1e845f580e30f260dcc027804b14c6277416c853704f6121c38a88e511ce1f6c4668101228a1fde043865704ae2d2207bc6030bfe450c1ef879f0f3a1e845f5837506de17fc0ba8a630a6e0b6435b87930e2a23ac45c87f703861fec094816b2286254c30185f906e60da44198801071a2f244a881a702222a7c4ee8119006e02245c18af5219e03da4a8c79f0f3a254c8af48018f3e1e744a9914310660dd41b785ff02ea298c3fd86190bf20da45ed83a302362a7c0d3809b02262002419c391072620ca3fdd1430f3e1e741ba836f0bfe05d4531860307be1fec4a849d98f421e7438149518bfe17c428c87a10f3a1a1435487028d0b1e7c3ce836f06c21a1247fc585216521d620d844b1791217616b82d915ea015c531468585921a12429c0730db11a163428b9c906b1aa4407c6190c2903de3d1879f01ee0782400c7a10f3e0dbc1b48011072e0074155834e8ff718948ac46858f3e1e745b1868517bd1fce3548bc509861b523e1c9070f8322e440047b98d521852342c1351939161e312861489570e3422543458f82203a0a9c61f0cf9038e3d1879d0bf20dd41b4815301c6069c54e40f78d02293462340e381ee038c094879f0f3a1e8c5f4830b0b26054c3d08be70f26180c2ff85f90be212ac5ec883514c214dc16c85870d6e0d1452d84470886195c26e875f11fe1ee447187110dc2146c5ee84ff0a0234c21a2c1c10f3e1e743d18be90b260c2c1a2819f02a60dcc1b4808d168a094c0a9879d0f4607043cf8be90b260c2c1a2819f011a2d14202883514c21e845f3853705b204645c085870d6e038c094879306de0d8432b88750ebe076c47f87b911c61c4437085d9859207d22c3c79d0f4620d4530811922722e021a2c79d0f4620d4530811917020dbc1b483450ff61ee4471879d0f4620d453087a117ce14dc16c858689571e743d1885281ef038c094879d0f4617fc1ba836f01ee2f6408d87f281ef03dc3d1879d0bb22f842bc807b01c617fc2fc84ab09ca1e8c3ce8951212912ae2bc81290f461e742ff85f106ea0dbc0c4817115d22984097851917b903de3d1879d0bb22f842bc807b01c604a40a989510c0617fc2fc837506e60dbc1b48361022243344ec8a6101ee2f643428189095613945748625025a04bc11e8bdd05921bfc30a865107ea0fcc1298bd101d2078452687a7819631c2342c7a30f3a03dc5ec879d0f4601ec4a8801109861e743d1837306c20da41b780e302524334530860306ea054c08889d90bb22f842bc87c3176e00e45fd8c110112129452d888f0d0a1e9c602885d07151f0e2ff85f90726) (ReplayFast.packedGroup 6 0x442698c0230f6133368438818993b1f344164c9980e641ea64bc29d17cd31e626582a1177d309615b8c1b83ee07d43d6c25903f21eb2608cbe703b20adc40a81f720a6096411247ad8f5a0892602c4c911812fee01080f10f561f2c0474beb903220b45ee4be9853e2f9e14a8be3a0ee07625f0c8611166199a5efc7b717bb07541128bdb83f22f6612c81f2968b01cc00d90b68b0f0de4355858692170a74010905892030a6c479c22b03d923c6187825291cf131c25148df916e244a46cc6290745235e314801d0745234626586c4918f00740f648c1894642341c548bd8d56429245dc41107cd1b0e2d586c291730c9c88043a186f20e82455c589227d228e03d8b448fbf1e5c3ef485b85c6430a38ac7990e291c4e3cc87128e1f1e64387419f8382067a3bfc7950efd1e063ca878081f7071407d47118f321c42080c1c502011a763cd869c8d431e6c350416b838605aa3adc7970eb51d7e3cb875e8eb31e5c3ac475d8f2e1d72426c85b1099200e42d880290ef22e4451484f917221da406c8b910191ed642787b4908b213c42247eb909e1faa3e7c84f0f9d1fa645587e88f9b22ac3e6488791a2221a44ec8e7113921ce4738872914324044504631921618c244fc90b113d22d646388d88fcf231c3f348b391be23023e5c8df0f951e9647987a48f8f23cc3e348b191e2235a318c8bd0c6117a645d85e8915f22d42f448ad916617a2454c8b10bd1229e45785e88b7f22b42df4857914e16fa3d2c8a90b7d0d5e42b835680071e9400147b58f6a000a3d4c7a900052f561bc9098835f06fc0d741b1837e06c20d6c1bf035903fe0e280fe836706fc0d94b498ca62d22442c483110920162e688049063170c418485d8f3a2172419c79f106521d60e6887490030734400409b8036026a054c1cb01510cae00e832a8faf0de43eb40f786f603da5e8c30f21ed1e9e1bc87a681fb071407e4bcd8f3645125e5c37921dd2f262a090f4978f12448784bc586f243525ddc79f217d2ee617190c8976f25448514111839a0442087c1cd021d0e7e1bc839e821b073408643ff86f60ffa0ddc1c703751a9e3d186a6873b0de41ce43a386f20e8a25ec37d097912ee1be84ba89730df425c4bb38f3641421cdc379073512fe1be84be89830df426043fb86f60fea201c37b080505d60e5817482e3072c0b843fd86f60ff2200c37b08012eb632890828eef1e7c3bb47918f3a1e4238fc7a10e3d1e3e3ce878e8f1b1e743c6478b8f3a1e2a3c4c79d0f111dd63cf87748ee71e7c3b947718f3e1dc23b7c79f0edd1f761bc87dc829f072c0a7485583fa0d5c42a881f91ce207a5d1c2991082089a42cc7510e9921461ab85e921be2162425c35705ea212c4284b9f90a20d5a5cec2990452210685e8840971f06d40744b8780e2040c05a4a4d822606d4890447180ee2932235c4710bde11aa3ddca990f752bee30b861915f634da5c1c8c9106f242c41b4b8183de191254fc2b7053123e608a82c8847b08f43d0879d153d220639788f911011ebe3d7800296c718b46c94b5b81e203525acc01322bd2d263cf879d0afa1abc3a24ad995b2032c4df423d8f421e745a4906904792d2637286ef171d2d162bc840291ef231c47b4a9f953e2f3257ec57d0e892bd657e8af51a7d2bf622e845f1a512bee3a98d4295eb11646ae4af3822e15fa575cd6f09fa325a574c7790e5d2a7e5c686e717952a7639790a9094d298e08981b502bd29864a887a30f3a2e7c3478ba2905f20bc397884f11f5296e3928723213529360da80ec93bb1ca4393809893a3360c22b8d36936f2bf43468afa92a7313411b8d8292a31a6434880e291cb26dc4e680d11329233e0f087a30f3e2eec368c68d164e196c5de46cb8d961b4430a48858f3644ea0d3c6010bea0c5c0d34875850e043242ec5c50f2120ce18f87749063122487648258922165c303469f8f361a7a402c1cb029a06ea400c49902191fee0e481a68fc30a1c12947df86161d723eec0170c362d620a7c14f05be02a23ebc621073d1e9e31083a28d0b17ac2f78446896714ec2e4848b0c0d0dd62f487dd036503de03a83fc815314fc0b840998fbe02a404c8071017a1e7c3ce895301c603dc0168103002227743d381c504f6121c07f8a9f0fae05fc0bb818112162ecc5758be3100a0c942d881b081ef03dc1b783690f3a1e7c2ff84b30bf213b45ed87a117d60dd435e868486eb1e743cf837506de17fc0ba8a6301ee02a44a98c1b02c6457c64c40a98966004c00c80a88fbf1e7c3ce9129153e1e9e25980f70f3e1e742ff85f906de0da42768bdb023e1a161578b8289670264342807709651a1607b879f0f3a0dd42ff85f906de0da400b801b003a069c15a8175153e2e0c08c8a6289671e7c3ce895300221e7c3ce83750bfe17e41b783690f4e0f640ba8a6309662f6c08d8a9f104a069a259c0f70bfe17e427384b3095a04544ec86848f4f186c89a43a1873a0e84310844684af22141c440a981ee1e7c3ce83750bfe17e41b78369056a05d42768b8314c604745ed40998f3e1e741ba85ff06de095c04c817514c6078c3ef409b885a01d4059409984ae1e743cf860306e60dd408789dd01322a7c05485ff01c61e845f5807d06de05d4531837f0f4e2ee430d809b0f46200432247a78a6e121c13d81c5007204041e787e110b6)))) (q (q (ReplayFast.packedGroup 6 0x19f433d843d03c609323dfc2a503ad08f63d0879d0c1e1e8c65486210c8a1efc0f78705047a41f43c9c62f0c5634fa11ec7a10f3a183c3d18ca90c4219143df837306c207bc38287930c0617c423382670c860f64683823d1a9336443168d489a0f1e843ce87050c0617fc2f8851f0a2e04545ea9068995348d420287a10f46185c32287bf03de078c3c9879f0f3a35846838ca900de306c115867d0c1e1c1491b4d618f421e8c30b86450f7e07bc0f181f90f261e7c3ce9245045619f4307864f0e0a0e1c430905310fa364c91d8d60a48b1e4c3df8259129632d4037822524870e1c82f8826a46b1e843d186170c8a1efc0f781e303f21e7c3ce86810cf608ac30787050f2648d46b0cd610c56357291ac7bf04b201bc11288271022075491a5237a46e346a920c86120a6088a3a5c06f0e9548fe30f86148e971d2c1f3523da0be0e2291dc7bf04b21e8c3cf806f044a08a411589dd21621a0283ec79320fa358291cd097045148d691a8cc8a0eb41d41c3482f905e08a26c9cc391b2548de3158d12a46b18ac6685233898e1282918c6230c293efe03781d510323efc40a522f85e633ca52dc06f14b548b60258110a45744f44544bcd979a1fdc07e50a18ab6129a7dfd06320a60fac4ee82269b3301bc1f34b538d2a1a2c0714b4f969e1e8c3ce8b5316ad326603290a098eb18ac6bc4bfb80ca2fea626cd790ef235fa61cc62b1b312d4e3468b5295eb0dbc1b48fbe93b3019c5d147bf8f2630e43d087a30c2e191432186030be2119c4ec8af518ea32643df807701d5276661c81e31992185c3dd87931aba1e843d1864503f21e7c1b98369189a27641264c4d80de1e8c3cf8681080a10f41f38c4d10f608c440881d498731e4c30185f108ce0dcc1b48c9903c609344db862d196208c461c4c998f46185c3cf87bb13b310f433d860f06f207dc64c85ff0be20dbc1b08113022e0b2428c89d89a5318b469449b78f461e744db522991962442913c20503e52bfe32788bc936f2cdc4db8afe966f25443d1879d16661a3c59b52258ca201d421983fea447019c11247938f2619443d187a10f3e180c2ff837306d2185c321867d0cf619141ef843304320932910c4fd18092eb603382f317451e4e3108bac8ab319441ff44218b1e1e4c391855901c611fc21088b70a6614bc1c4521f850204345ac810ea43b00741cf521b8636094a90cc2830d4d485e02b82e902e9318662f8c610c0d4856359857b2427045c25f5051a0a203b2908c25920f5483e22b83e6a41b058402f520b840e47140fa81eb05b6482619c82c8a40f21f41f352058b9e119a901c1b704ca03b2900c4ff227547fe29f8174a3fb18ac89f51fb89fe128a8fcc40d07160fa4261854f097d44fe8b5913f003a005400c806f0c5e3f3c7338df1238a103411b8259044a20b43e688650f62023c0198386a3ef0adc0fa51f5a12e089a8f9c20703e947c612c91ef856e2e7289fd16b0c5e44fa8f6c1151e1d47ae2f58790a3d315ec08b919091e723cc113485386fa214a88ac37d2229479e18a827d06ed31066208c3f06ed44fe30e8d3b1a7e081c8e281e903d607d413e831505b644fa8f2c54f20d5478e35586d30e99478684b8224a3bf131c3634e418822103472051dd8006417c8d951db8a8a05c28ecc2890d4d475e0ab853f0a2d475686e8714a14f429c2ae51d390fa0fa28e8d1532131473e0ce8090a39b153c25251bf89fe46fa8e5c4ef1809472600c9054a38f08dc04751c5840e07ca8e1c40507451d2e3a58882953f2a7c0fb51c187722f128dfc2bb2275456e1ec915aa37b0a0c8c051bb871646e626184bea36f21941c551b580461eaa8c2c025230946ce206838aa363096411451af853202ee83887ae816f02ec00280b6a35b416c0ea51ab8672099a8d4c5cb0f21469e3a68747067a21723a7c74f0e8a0c4c3bb51a585c21c7a8d1c2bb0531468640a9053044d467e113884190820a5a8cec54f080a41aa8cdc54f097e130c8ccd1530715464e31284dd074515be8c984be8acb15942b78606a32f006c1cf51958c4a0e7a8c9c0070745464635984c0a31f083c0f9518da2a60e1a8c5c20f057e07d28c4c1a10321461e01187aea30b0084752516b8c5645aa8c1c4930d4d460624686a6a2ff0ee41cd517d87d642d4252517ba0e20a628b5d16b0c5e3d9a8bcc021112945ae315916aa2ef10346025175841607ca8b9c1930392068c30351718996128a8b7c6ab101d45b614e9071052d45ae119862f22ce3e8a8b4c2bb192d459e0379165984a325a8b1c3d917891f3e3e788668e971edc11247498e96183c3a4516184be08928adc01717892e0e5c18260a2b3186c00d8bc5073e14e42ce8606a2af0de430d8614a2ab0a7c14a5153a0be000a8a7c23303b1452e081805ca2930adc8a2c1f903e9450e10281e4a28320b4112513f86720dda89dc163004644e60a091358fe21eba894c0210f61442615d91018f62210c14a50f58f6a220c1f350f183ee07cc0db90ef85ba0b22861c2f7218543b6153820316e1437e457864d079943561508294a19b18a446350c9892a043a861c2f906ed42fe2d3831f0ff542f610081f2a16f1b14859c8b11075429621d83a2a14710341c350a181e2023a84dc4fb09fe3bda84cc40d210713241c5507b856e07da834c077036a11c4828c0e904c6) (ReplayFast.packedGroup 6 0x3f43de87fe8843096454f440983c21e843cf87f28733004c429422d8c0617c4233836906e608f40f1824f03c21e8c3d08645045a01bc20489d108420e6411987ad136d1086204823d045a27440f087a30f422a640f1806f0c8a07e469f8c171992009411991ac881307843d187a103c608b41b48373047a093c32281f90f3e10246c18cc904662ccc59a81d50cb21082204c22d047a34dc0f087bb06fe078c3d087a30c8a07e420488150c5a32c411981d4881301bc1b48373047a093c3cf879d20a621f46cc83eb082210242a7888905da27743a48cd5166e0892444c229044e09a45db823321b11bb643583b68dbf08f45bf46d190ca0e22349c077171d198e1798b9c872b196c58541e1872a18ec0f0434b80262e1a0f0c1e10dda08b66948d5c83c30e540fc86ed047a180c2fc861b0c321874220822d03c20da41b9823d049e1e843cf8d8d1992344c2068233165a2bf459541e18c3a0da41b9823d049e08b430186ed0bf2186c220834b081a0782210cd9920c620620f0c1e10f461e7c30185f108ce233c368866307310d2e30d862d1a0508b630e823d06e60da412783950696186c376879f0c0617c41168467176a0844609434b847a2742116c6ed047a360c1ca81f90c3a180c2fc861b088218646c28d0f15f61a4c6608b3f00fa2d4c11e8d8312a2101c0378bf5072a07e430586090696362c7df822d0d42234c36f888913b61aec0eb881910ca418c21083ea93b71e843ce837306c22d745e98267017a038407e89da92a3182c304823d0d1e1a3452d8b288d2708f46c180e3047a1a4c5a9895114b6362a59fc7a30f421e7c0f0868717862bf45e04b298696362a57ec6bb0d722c6257dc23d19821e843cf8c2b188e07542078819165a2cac43286b907152546304860b16a60d2a331c233165119764598662872b2f5c30e86ed15fa182c304879f0f3a2bec3a287470a9e0bb41ca8951073208cc111882d20c634a48358693167d0e6665a845719610e5630e836906e608f412786ed0c0617c42338bd70f461e7c2fc8399166a2f3c32e839517790e6630e836906e608f412786ed0c0617c42338bd715fa17e465d861d06d20dcc11e824f0dda180c2f8846717ae2bf43d185f9166619641cc4afb8dda2bf4694861d06d20dcc11e824f17ae2bf43d1879f17ca115c8928cb104662bec04c868d16852f9630e836906e608f412786ed0c0617c42338bd715fa17e45f28b37176e32ee32f8399919e0e562208399071e0e545e24be58c3a0da41b9823d049e1bb430185f108ce2f5c3d1879f17ca335459a8b330cb21d2a5f2c6ed0c0617c42338bd70c3a2bf41b48373047a093c3168cb10f3e18b457d823316692f5e11e8d3715f92d1e2638388967b41c414a4b3b80de2ce6832906a95fb186c68987a30f42192c1dc861d19921bb46ae823d1b0610341c3886120a601bc1198bd904491bb691a86ed168e2ce457e91510f4217fc2fc861b0c32344c2718d8d098e2cea376cb3915fa1bb45a391510f3e17fc2fc861b0c32187468984e31b1a332426384a3167a223c35d9244968f08f457e8b471b051bb611e8afd1b061bb45a3c2330c3a3322376cafd09de182c3ce87a10e06364437484ef15fa182c3ce87a10e0636443768b4681ab01ac06a4b7f9b1208cc6684b3995fa45446b74afda2a2492457e8b3919ee2dfa59ccafd1672492430587a10f3a186c30c8b7f0cb61d4c32f80e31a321de46ca91cb0e052dfe2fc86190bfe454430d84e30c3a1e8c3cf80990c5a1a1c5eb8d430f3e1e843d18be506de0da435e82ad16fd2ce657e9151249232ec04c875319ae2cfc305879d0f422ce438184ef0c3618646028d1899af18646ba4cbb96722bf4924915119ae32ec343866319ef18643a98d749977454446288450f421e743058705056e339c30c861d052a35d414f8cba99af2ce457e924919ee335c4ee87230cce23143db8b53044533f6459866499af182c3ce87a10e0613bc25388931166335c3334cf795fa182c3ce87a116721c0c27792490c12101461c854f094e224c4598cd70d0e198a66bc7a10f3a182c38282b70e0613bc3a987252102186467b4c3980f6100259ccafd249245443908b39167e31343bc87a30f3e17fc2fc86191b2a1d4c30d8d1b09c6131c3438bd6967f038c32c8098967318ac6bc8b390c32365259cc7530cce230c432861b1a36131c1c54afd847a0dcc1b481e30c36093c3ce879f0c16182457e874522a2078c66a86191a4235fc3d1879d0bfe17e46cb84e3098e2cfc3438b3895fb335c57e8c3899af153c8a8860b0f421e74381870509de0adc5a48d7f19fa129c44c8845052a078c66b8619053e365a924c23d1a6d2bf630586090f3e1e7457e5247847a1e843ce84ef09fe1c0c6c45117847a1e843ce82b70576445a8a8c6090c1617fc2fc8579022e48dc25f839522a1491640881d8a47718ac6c4523780f615e42005235847a0dcc1b4861d049d44ae11991f4969f29845a7507d80ea10b41ff4d378c5a34da609c23d1a6e343c1df8c129b27016431d805a99ab08f41b9836f06d20d846c5823319a930ae8958233046e30aa470c8e112121dfa5cac015172935863bc8d8c9a0f0704183808d21b532a60d783450bd10d2e3cf879d0e8a1d1c2a782ed213908f611e83b9069508f63d1879f06e60da46548621047a)) (q (ReplayFast.packedGroup 6 0x2625d2c62903d52e8616f81f497032e045c7cb8f08ba117c7ce4b8f9f5a11647d14b878b321dd25c2c1df03e52e0675a8eaf08ae3ac25bfc20705c207d25b6c6270f712dae14080e102192da62638a5a96c70d0459748d9803a18a446c8401243a15042e18595091608b21b0c5c106c12d76311868296af156c8be4b55a4561d6a5a9c5a50ff52d4642f8388969f07b417181e8842b005410a81ea96930054102844896871674116444983d20c540f54445889217dc2224b3f802a450a59bc05102e92cd62e7878e96670efc1c34b2f8b9e1e42596c2e902ad2cae0b18044964b156c57d4b238aee4642590c21103e50d8629d8360963f11741f54afb87d642d42534af590c22bc643e912695d7165c2214a9f867605542e681ba9533134c1c44a8b840e1922530c7eb113129760e681cb002a081402c4a5b92a60e2a4edc405071526de03587b492a7423425248cf85f6064242dc1cd038e072c52e896b0196283a423c5a30ee5209629c87a38b9208b23d0c57708011e7e2068d988f3b01e432984008f271bf48d2477d822a144c35884bc8e23052c0b846bb85a61aec38845598856156233cc31d0cf21dd23bdc54b05d605d2391c28f02211b8e2a581708cd719ac35346df80261fea35cc17102ea1f7427484ed022a144c358859509811a1e11b91c7193a488a303c61d03cd17fe1ea86488bf3183432245f1887a465a2b2c5970b3a12fa259c0b901660a1c08743f7841e0b040fa40998132479a1bbc09922b10dce04c917286df02642b243698132430a1b0c09910490af604c84b28567026487542b18132216a11ec09921f508b604c860683c702641bb41e185660d8c15840998f2608b404c8b491a9106ce8a9838881c708cc60d409993b608f43ce837306d20d840d980e301320bec0f08d8303c633ca0f0c36906c20fdc0f082fb0d5206cc04c80e313b608f43ce83730c56362467d81e38cb60bcc0f141e186d20d8417d81e12266276c0d9809903c208f43a982f319d507860d9809901c608f43ce837306d207846c2865b03c726dc59241e18f421e740d98bb101320dbc24e85ff0bf21ae42738ba68367276c11e87a30f3e0da41b082fb0dbe06cc67582f3153e08f40d989db07ee078c67582f306de1aa46c286df06d20d8417d87a30f421c8c8458687175106ce1fb81e30dbe1aa44ed81b30ea62a620d9c1b30dbe2bec4ed41b393b61b7c3be877b06d20d840f182fb06de12740f087a30f421e7c1b98bab0d1e1a345aa8ba104ce02f40728ae117021e7c3d08baf0dc21e742ff85f10e122e1428c82cf02520af40d9880d108d1b7e1b4836107ee078c17d86a906de12744ed823d03c21e8c3d0879d1b063634679875305e6191437186df09de1c2469f82c715d51b8e3cf87a1175e363411681e1047a130c26386bd1a262dac8488bb912a62c8a36fc1e10f461e843cf89db07ee078c67982f306d20d8417d823d1b061aa46c6875306de190c24e860f045a17fc2fc8ba50946138c449838d11ea1cb42a78c3883c7078c6c886e30dbe078c11e8d830f420dcc1b4836105f6233c4db8b208dbf276c91781e393b61de452d81e30dbd296e1b9836113b608f453082f30d0e0da417d87a3136e2c7a1b7c3f713b608f41b78a5b0d5a1ac45788a8b1b061de46c44af19ac23652545c36f07ee296c35889db14c20bcc3a98a8a94c329846794a8b83c60da41b083f714b60bec1b786b113b608f43cf8373049e2c8c11986df0ef2332252dc36f13b608f41fb836906c2359c6b78a5b0d5235d417d8ce705e62bc21b7c3f713b608f404c836f0d521ac46ba87531acd0dbe1b78c751add0dbe04c83f713b608f43d0879d06de0da41b086ad05f62a2c6758d8505e6078c5d882ad0d762db2545c3f70d5a02644ed8753225929863bc8cfa94b731346b7440996f6291c08d8a8a87ef296c1fb8af5047a33ac089811719262cbc6b391170812491c5304af5847a296c4ed8d8307ee33ac3d0879d0ef23624381870509de0adc08b8d670812298663c8d8487ef0fdc11e8a5b1b06276c116837b03c21e843cf85ff0bf20dcc1b7836906c233ac17d82f3169e2984133807900222cac0338c4717aa00641558cc115ea0a746c284ed16d62da435c8b64965708f452d8b2b19d52ca617991ee87ef08f452d8d8306d20d8467582fb16a608b40f0837b0c2a0fdc1fa823d14b6276c179879f0f3a066c596806b18e203945948b54965b296c11e8b2b93b60bcc3d0879d173a0adc382923a96532d5c3918b50963b076457ecccd0949296e116837b03c218544ed8a5b06d20d8417d8afd03c208f43d187a10f3e0dcc67982f316521d4c6c686d7163a2cac58f4b1d94b608b44ed8b290ea6363467982f306d20d8417d8afd0f3a19645968b2516361c8c1f98b1c965b1e840f0879f0dae08f43d1837306d22cae89b824e9653296c4ed8cf305e60da41b082fb15fa08f43cf8373136e2c8a57ec1e320ad296e4ed8a5b06d20d8417d8af115f70bcc3168ce095e31d4c04c87a30f3e2a7e3438baa94b7296c54cc62d1a85296e3d081e10f3e457436b49dd95e20e224edcb631aa1274611b9222936f078c1274951a30e1fc409e48cf8f461e843cf8baf0cb62ea2444c4c711811fce538812d13e11eee08b857b03251eb606580c90e95180e3f48126872b0e545bb40fd833e) (q (ReplayFast.packedGroup 6 0x2a3a543cad9171929e63a984d3054a1b1a52bcd0114ab18b46884a39839a071c0e4800714ad21be43781cd038e0724031806b1472019c5408a7914a92a061b6836706e20d7c2bc8c4094ab18040e681c906ce18141b8809b14aa093c21980b300260f7c0178a810af2342a540c5791a5a0efc6074a55839a071c0e48a55016d29e600c8a57816629561f680e8947321bc50cc57918d1272e037806b18cd2726115829d13732f8c14b4963877e00ba437c06300de071c0e4836706be35543edc1170f76233a3a1c29d052d1b4e38b86d68da301bc0338c3a8b7b34b43168d6a865f0db41b3837106be31042648c30805f18040e681c90bf6072c63a802f12f6258c08d8119138e26e427686cf0da61adc4e489cb05b214dc1858593033e47543fe40c38b7a0cbc0d8403186161d6a017c02f18ea00c40e381c9000e00140c88005000e00640e381c90012064c0e581c913d618042fd80c3023e295427284ed095e186430a81df8e8603ee1b3835f05f5030e1b6836703960aac51c4037838e07240c8402f8062004c00c8c75000e00140ef80c3180600bc0b18c85006e03ec14e8cd881f7072c0e38157056e440466c4037800e072c0e380c318ea00c40098c0302c632140ab8037000a00640ef86010be60db40e683670c0a17ec66c82ab053a2b3c57780bf03de039c63040c3800a001c01880190026077c0e681c910de00dc368811b02320e24433881b03b208ac05b80c314f22862061c1c7006200641b6836701f6030c52b40fb806e09dc16a80fb0fb6207c0fe4a79839a071c0e48a7917fa03a40378c0d07da064a53cc36d038e0d9c05f8a5785562b3a524c6190e2e1922368c005000e00c400c801310de00dc0ef836d03920d9c3688c00943307340e487b5000646344338811080a0e2405b811d04560762437c1df06da071c0e48367039633245358a7910de07bc0ab8a8d025a0aac0e48a87053a3202437c1c9038e29ac0ef836d039a0d9c0738a810192316c368c2ab053a2a1a0efc1cd038e07240e58bff02c600dc63f815703be29ac53c81ef01ce1b4454041df8396071c5ff816318fe055c01b81cd0232077c5778acf03de039c5a586d1819231620efc36d06ce0aaa018cc7506da07340e381c906ce0dc41af8c3100621b444c98a6b14322a9408c8cc9159e077c61446d1800e00c4368812b184607240e6886f12f630b40e581c702ae0adc65d82991086219463a8c3102360e22437c0070396071c01886d10256308c0ab8005039a030c0178c2117ee039c0f780608da3001c00281c7039232d40188c75186207340e4886f12f6295c08d8c2d14921b44421486f8062286463a8c3106da07341b3837106be072c4378bf714ba01846148cc9192521be4378031000e071c0e58c9d02c6295c6118cc102b2210c2778cd090df00c40e681c910de41c46588a1919aa25ea658c86f20e221a40188c7518620db41b3837106be32c4614801517ee327466aca57197633065248c2c9963417c4088389023a075a524c119052528660e681cb03f200dc0308bf6806331d46188007039a071c0e481cb12c627ac5038a57196230b45248a2f03de018450c8bf7006232ec66a82c7184633042778c3709fa30fc35884bd0986335a670d23d10d1335e8bd88630711330689c8141017e1fc4610886f19813356629862f186d32ee0038005038e072465ac2ed03212d46181830717cd295e00381c703960adc0ab8c2316a2451452b4b51838e072c09b8131140d295e00381cb038e0adc0ab8c23197631d46188a57040a077c5fb8163008a28e43e3811f16a1295e00381cb038e0adc0ab8c2318ea30c41b681cd06ce0dc41af8c291992258c5038cb50272295c3758a55023e075c409881910d633463d880bf19823082664c11b02322772660c005039a071c074844d076e30da65dc1c703962a940968a18996300140e681c719611bae30085fb0dd532d60e38007000a07240c94cb184b203240738c20993b07340e481cb12f627ac01b8a791927324c0f781cb039227ac0e38a6b000e055c546812d1845324e0e481c714d607344bd8005192531d60038005039a071c0e481cb002e006c5fb8c7512f629ac4f58163006e308c53c815703de324e0738c9d150131d600b801b17ee324c0fc8c749927005c00d8bf7003a001c002836d039a071c1b381cb1926058c08c8c2302ae0aac4dc8acf15de07bc0738b4b193b03246104c938036007464e4c758036007463a8c93193b0d7c1b8836d06ce30a40e582ab185a0a7451c4c9386da07341b38119006e0aac4dc4c7586da0d9c0e58a1902320aac5774081839a0724040808512f531c61068ba100c12dae2478b6a85c70b8c16d81f4806b1fa443287b1024a00d41c44c4d803209240f64c4780ee06d4526811318730644615c59b0ff509564cd812d12d50946128836504a92bc6014845915e21eaa60bc36b06c60b6c0f581e50c46094a609c27f050617e2290c27b090e1a7a28ec5210bda14725fac407081622b25f2c37906f6168c3b0844097af174c0dd4bd3848e09040f1423f847e09140f14bcf89462f0e84683888e030cf42e587010f212f0689e881c977b194c8654bb9858607da5dbc4fd09452ed62698389024a2ec63f58866975f058c0904bab892648625d4c205002a18748e281eb172a2e9e0fa833905b6) (ReplayFast.packedGroup 6 0x45ce752862d1d514296852838aa2db182c1508b75052a0eac15b8b6f0c6e1c1a8aec89910ce456625183ab0711454e2e7846ea2a320640eb51438b2a16742005137a0be44741c551338dd21b12896c4d31da144960b08044904b134c77844eb8aee1e84412840289d313ac2fa84e8a23b0a9440888b12222197c8ef4eb19d62103475951179daa3b3487fc2f319a143f605d9072a1f71c6c32550eb89de0adc3868706a1b310c411650c389a63b82854c3ff080610142a78a5aa14b153c2028400a103049c888819d045602e2832c8950949343e0e18d0ea0af0cc41644af180da2bc2343c0670d0d1ae62a286b89a0f1644683437380e60dca45cc5af1171342e0e18d0a99cf11dc67348d991b20ffa82ac067238d362e2448d8a9af309bc6bc4c1785ba305a437c42b10dd28e60058a388bff186c2ff48ff88ea23fa6b3c5371acd00c62c9803099ab194466a4c9b8ca2326a614c07518511c4616f87108cd709f433547a18ca61e82545c61d1515228e1be88a28fbf164c3ef4d838c46360a670c31b19c131363118c4c97af0d0c5eb4ba994ba2ea23c9c53d0f251c8e24d87228be318842f846e385d61b8a33cc5a30cf13efe2a492169b2f18a490e48338b4e20ca6cac48f0219364631382a903cd363614e81d69b1717dc2fe848b073e0e7431284e69b130b1c0fb4d858b321dca6c1c019049207a26bfc26f0d3d35e6348869e9aeb17143c74d6f8eee431c3b94d6785b21c4a6b0c0bd08dd357648187f502d535461b8835f04cd35262c9875e9a871acc30a47b3853e1ecc2514d3f838e072c00381589a6f01d42004b2f8e9a1d243578b2e9a53194403a8433080134868b6882a9527021c5494d1b838e07240ca4d19839a072c1ec805a9a2f425c9114d138c321c5c3214d118c321c5c322474b88ba097c3a54d0f85b214dc87f4d0da27a1d72685c79905b214dc87e4d0389f645c2680c21103ea017c32482df0dc533ee08f838a99ef132c2648f5c99eb08c40ea4a6b838207140df897300a629aa679c5c10a3133ae2a2817499cf149c2d985e899c302bc5a94cd789be13841164cd588561002668c233137131ce0368c729993089c84781d899830c541554cbb8d5248fa65ac31d04fa0932658cce1076d329e20084890805327603791dc9937109491b4c938c9e1aac3b0874c9903005c1ce4c7f900a14fc0a6835b02e131d62cb84469673019c11b8411167131ce010845d213d318600380052239315e2648c538712218c8428bfe989f0dec08b88a30af2312e30784c09863006c8524c29885a0ff2611cbff07ca0e2a60ac6530e9d209624486b30aca1acc8c88825097d2ffe26484a486570de41954bf78026415258ec4a521521cb2437c5590b861002017c02f10de2bbe0318ad9839a17cc0e3860508ce03a254ec2070c8d2a560e681c906ce18142fd8371088202dc54a824e94ab001c059486f939600be03381cd039200bc04d8ad710dd030611d81d4805f03041f6886f00ce2b6452a86010c0a2b5c00983df153a00ba56cc1cd0392018c0598ad78c5a312a54ec3bf0c5a305254ac1cd039200640594a87856e47ca437c86f0a3526fe0e481cb1436046c53d486f81820fb443781cd0392018c2a7809b016e02cc11580191a0232b42648cdd053a2c724c7c29d0992422228dc067186d0ab60338c4e818303040e681c906ce0dc4031865107e6271404080b701660064127408180ce01ac610402f810200ba067c4c7178648ca060c37b055a2a5428d898f137e018c1ff840522de21bc2a780c1019e2a1c15d862f19b92a1e3178c88819f17ec2f9886f039a072404d8601038e181403180cf01f6064451c8c6118ae13fc60249bd89fe42024c7c36d06be0b2228dc063022607240e3857d01f60642060c49d038e07240e58063138a31ec67c8a9d0c0217cc1b681cd038e0d7c0e5851b0592326c06789bd131e030412a813512ad26f60e681c7039602fc09c8254931f071c0e58a0b026a2b9a067c1cd038e033c4de80bf15ad033e0e681c70182033c4c749bf839a071c03180e910de127430085f306da07340e3835f0a9e26fc0328c53185a2b6428d82c9184613fc15d8a8695b3071c0e481cb00c62a76089819105da055c0ac82b709de42024dfc86f038e0724031854f184231ec2be8c7d137e044c54e8190937f316c63d849d0c0217cc1b681cd03920d7c28d8c57059213fc15d89be953b0bb46398779153a13ec6324a95855a2b6403183ff06f62a54437849d0afa1ad256cc06307fe101443781cd038e07242a7809b01d22bba156c06307fe10141bd883515b2455c30a861d0c2e21bc2a782ad1a2e2e362648a5a855b17ec1b3877710de127430084e306da07240e5854f16d23434653857d1a3e2e341568753053e1022577caef16d201ac63b4aef8c0217cc30285fb00d6318256cc86f0d5e2b64912860b15dd2e3667a8b6919b12d2e3a9889695df07340e4836d038e0d9c1b8835f00c60bec0c8800701620abc4e0824e95b31abc03181cd038e07241b3835f05f6064408980e915b2019c5778c21189e308c24e86010be607340e381cb025213f428c885b18f2095409680c115cd2bbe61b806518c92b66616806518b52a5630285fb22ae185430b844a951b139c1cd49c5839a071c0744081839a072404089c500fe2a524dfc9bf00fe))))) (q (q (q (ReplayFast.packedGroup 6 0x18b47c38dd1098e0efc62942718c3209c2948c05b00b20ee40fc894aa51f0b1c0fa528d90320762945c62d1e8d4a263168ec09b27001c005860904e2040c7518d9303963ab4201846521b20f74943c21100b92c66264829d16313b6e15081249d5b002c1f6818901d13a8e003800b1a6e06040594271822e01f43048ea31d5a3b44765926d04e210b475d4ead822e044c30d807d250e09c47518ead1d863a642658bb7210e3b6a943c07d04e23af2762c62f1d8923ee42288fa96f71d4c5bd52858466325a8a8c8990949364e0038d929faf34c48a84ccd999a1efa6fcd02b1fae37e2941c3bf15314a062648388a4ff0efc2638854a4fb0efc264885590aa0e2293dc4d320713f5e79982a502c62ed430d8fd6976b0efc5da4a6182c6132c1528bb714c2049293cc5eb0bee119a5d8c2a509a604945d8838aa4ef499402c52758c2e402267eccfd10c13716012802b1b8949ce3168fe4a4e318b481f4bbb97761d32937c28103c549b62658d370a9e129444787e310224206003800b054a4202897d12f1acd49ae115834aa4d318b47bd52678992002c30490a8a29708448a54895805622545db51d3a3a62182751c07d04e2186c751526582de05c42a4805ca4c714e427252618bd617d428c525f8a3233cc2e4840293bb07e44ee525d887e08b2864c0b1219202e2138c1e104e1496e0e481cd01610ece03783b2a4b314e4276525780561ec2910c40d24410ad617182b497872edc1df8bc2a4ab076433388b31029494e2778706a4a32bf40eb524fa0fe128a412c181017109c6138861710493b6e77388191086221c76d524d81760a5a75bc85d0e8d3aae1df918c8bb3220c1d383e684170d741b5820b0bb120967558eb710494836009821102160f6c02e51178bfa147a75bceb721863b9c2619215222e483431682b71dc608cc5f3524b8662078a86cc42721b143be0fb90ef03e544b610881f49d6f134c75b454d8c7608440b7854c904b2094317912c9d57134c75550c38992430a922c3312489492639e83130ee51e8e2018ca70f45491e15f8b2d03e9491619981f6a47b0a5409a8124a47717ac2f684ec96c317dc2fe84ec959708340fa4a3596c22b2c0978a3496cf2d9c566812f146d29069198ad5025a290291ac2df02e148ce09c8135140548be059831b016947be51f812f15a53b6625e8ed9098145ce30581bb17ae0cfc382863903e14476140810e9dcf0a9414e8eb69db7075c6c682a51d6d3b662ca84ec9d730c3c05b4eb190ce0e2a5e6c28104cd2dde11983828cbf0ebc3d84271a2e62ddc138911d1db109c630b8b770cbe09c23c2c1a103c5197e8b982a50cbe3b9c3c28edf1d9218bc76d47859d5e18bc75c465f8c1648748f787210cbe07d40fb820b0c721c143c282668cbf1b8415282b7179a1b1c3628eb1052a2f9c09281271086359c43288e3071644f432f87dea457075c59e8816a3df47bc906521d9d5e485e3168eb4a41b182c0fa81f70c721c1c382850f240f0d043c751ef854a0dfc15b8bcd0d8a045c03982c7058a0fdc152860d0c160044009816f23de12fc26085390a1e2a7c8fbc4ed0bee0dca8f7c70d0dc2182c2b881bb0f1e1c0c2548a3f15a62df46b380c3068a23b25e6c8db11ba21944228bcca3cf182c304831f047a1d1a8e5c5990edd3ac63f387e910c6210c5e6c38b052a3ac25bbcea104e245cc1bf91cb0cae489469485c30ac60a9423785fd091e12342768b77179a26ea8eec24b0486078a8e5d17323963b343168ee2a397472c3049236a3ab172423751cb880a0e2c8e3c867103646b61199110a32f18b43178eec9dcf3b343178ee6876710348d98c9d10c20ecc903519182de058c51f5159903621145b9511d9d6e0a7488e8edfa36610344338edf1631447630b8ee4a1670844906508b853e2dca775c1f50c721c1a76fc845110d09c61388ecb1d6718b476f4e97a1661b1a637c81918d7210c5b9c88703ad21564319085176d1ece14f84a30f66223c408905f03b2197c1c5441f90ca421c8ac4271a2e60dfc27482711d42185c152841f10aa3b247668eaf081a44dc58c883b110f07e48fb829490ab0a94317915d103621143df81f903ea0adc1638854883f0a9430b841f1d923b3474d840d213244dc602886710761fac0928eaf026a0a5220fc2a522ba206c888822b083e221c74b441fa2ba1fac093819d024a18bc60284a3080a164444780b720be22c41c486c5074e11f46858b730b52123c2344271a2e6185c20f82711da23adc317915d053a3bc440d82c7228a075a138c075054a09c4635905f226e0e241d58ecc98d7182441d888f094a153c200840507162c6443181f9116a07d436282b7058e1ba442ac2951d7109c61528609180a128c202888f1a6e1f8c408905f116244742a78127024a1efc888838923be1b146378c6b1d6600f416a8271060e422c63c832110a9107e1bf84e9083e3a867688e9d8c5a3baa20fc6170c160a9420f84ef1d2e3a744438e9b1d5e44dc41d8295056e04d438386e3147d3a7676684fd1d393a5e74b8e9b09fe3b4a74bc62f09fa3a82443c4ef22ba13f4422916d1d2d107e152861707c2182460284a316ea1014447851d1a6e1f8c82f88b1223a1b846798127024a0e243628ecd1d3a148c2c8816507761c4c20f888711d145f620691d1076a30128bdc21100bd) (ReplayFast.packedGroup 6 0x9c47178231259a2f9c0ec80251032205c3f4886520e222d483982f309a60e0c093812507121b1c16683bd1aba1f7a717c1131c5d1f3e3e78090a57f18647da4cfb96ee230408b8cfa9e77044c79d4cfb82264b2a5bbccfb16ee00ac460827125820a949664cfb96ee23049638b7700564afc0338231259a33ec7dec6170c323ef267dc7ab0f961ed4433841b19f54afe5bb82710c32393267dccfb01212dde0158b77053e4afc96681171cab23041388e54a57f2ddc14f802b259a045c95f52cd80ce08c482c52bf96ee0dfc14f86b7039e230413881e109d2134c30b8e7b04a208cc5854b77822e073c46092bf00ce495c40c86170c322dda95fc8c104e24afa1c1c23b08360ebc1c14f0b82263c2a965c6191e7d391e72381151c4d4b263168e7ca58f186c08b8f90a58b20446c64e558c363952961c3b900bd40e630c9038810b0a942698127010a0e2a960c1171c8d4afe30c8e7e9f2f18647cb52b58c364a5a460c61b256a127446092bd8c5a3e5295dc23122214ae61638c1aa56b4ad403392b789924ac295ac271093a2304959c62d1c954ac61da92af8f6a4572956c4c7176d4a9620d9198a4cf044c7864f1182263c428e6c7e310750ed61da83af179d38a603591cc99ef0164400805e920f21dc48348c18c5a38a430e861b1eb638a431682710c3233dc952841b118133de30b861d1f01230630e861b19ee230427e9266a39b182400591990f6a101444c91cd08014a9630e8e3ca0ef18b472c4f5f846226e2790d077052d38a613890a50226421c43281cf04e2182400586170c32186c12881e11c5208c403387b124ae0ed41d784a70a9e1004653840508960e1c9308f21053e2c32714d087254a3d7c9538e28a54b4a9472d52a789962eda952c4c9083d429640c86190c2e429411892a6a14b20647f4914f1d0d3fa614f8c6e9fcf2e2c46a4f5f898e107a7acc8671deb42945ff4ddd89924572138c61b04e12dde7be914f207109c608b8270896f185c7c9427184e22ddc7c88117096d21664218296896f37745bb861904e2182c3048fe70c3a185c25b8f591fc6101414f8cd121fe08cc1768fe924aa15f442c4ddd84e218645bb802900d61ec440c81171fce187430b8f591dea3f8a5bbc1170c3a4a947af861904e2364c25b8fb51ea637742028433054a134c1df8b771f614a9630e82710c323d7c7da802900d61ec440c8f530c2e44441198fb09ebf187408b8f5e9b9300940158dc89ebf18647af84b7086610146c98271255a49a414f92a510ca31ba956cf7d1c0240e459988671036453a7afc1171ebd4aa6014806b1eff1ec48b64f5f84e2186495482a109a6182c3048f5f1086236c8b682970d8e0bb417987511efe15f43a64f5f80523d7a955c3b922f54aa60148f7d053a01ac82c82330c2e40e2953c29d03b14a96269838aa547101484052a1a3321ebc40c84050fce420294fc62d1f654a762be8402a537042c23752998ea249522a6c0250a99494e1198d61853a4162629c82d108610841144beb84662faa530c29d00d62776119905884e3187424e8609000e09c483e842d1b1634dc62985c31ac109c61388a6113b92b4e30c86171fd92986317862d0c16315c7fa8f950c320b1c8b68ff303ea421c265863924a6128a4eec60913ba18a4216907d1a6e170c24e80071b16358462949dd8c3a09c4569925f096e09c462b929b0c3229846c989dc95a709c492f82710c5a2b4c94c525f8c5a3c7a8b9c29d21fd45b614e8c6e9ebb0a9482c4ad3805209c45698f5d10323d7e03587b09ebb18647a691ad1f2d2b4e05e8ad300d6495a569c62f09fa09c424e860900162064421914f1ebe18640f084e919ee3d748b682a118f2497c29f8a3f056e04b42f6917315a5453e14e914ea53718b42168271252f18647f9529382060162138c61d04e149b644c8bfe99df0b1c071427199de09c2933c62d16f547c6108928ea3db08446dec1f523e207ca677c029099226dc8ae47b382263c3a138c6191b7a12dc1388d9324ce11942268433080a18b431787b3070e219c40d884519de47b49499043004a0a7c839926d231947b61c38867108a206c42f886b23da00948c683b709fa4a5c0898f46a52f0a7c839926d843a07628f6ce0b1deb0a7c8a74cef8c1633bc7e08ddf1f864364263927f004a1c6c6588f0f09de4a6a3d9c62d077e0eac7058e030f66377a6dec6191b793a8e0898ef49b7b364c3168f871ba249fc5bdc1131dfd12de30c8c5304e2364c25b8c570c5a002c30b861b1fe63f947ca8feb0f420a7c87f8ff693bb18b494b454d805636f225bc62d0c1234dc30b8b7b24da4a74317862d001618241ff84631a6e170c51c8ea301c215345da84b7022a362481e44b7896e0a7426989dd03e52ed68f68fb28a9b18bc3168129253e12dc14f8bb4896f40ec82684b70962158c1fb81f3045a18e42a6529f9f820a945dac16317694a7608b8dfea4db18b41df83ab1bfe382c6ef84b70962078414f84d316e92dee0058f7b1f0e3d547c087a1096207847c591cb0542134c5bd4c538c32364c629926d18ad4a6e1638706a4db314c316861b0c1249b47f952998c2e3faa94bc61b1bcd4a567ad86211f01315e316861b1eb5314e3048d370a9e314c3168c56a527185c7014c578c1234dc2a79293077e315a949d26d1c151ece26387b298a7)) (q (ReplayFast.packedGroup 6 0x185c79444b78c3a12da897c2a11ed13dc62698f70a14b044c08b8f3ca05f0afc565502785da0a627d8c78f0e153eae18682ae882f045c20b45d9855e079220bc5d902c2105c30e8f629f2f10e492e4f718f624a827a8c1631ea2461a7b7c23304493c6e3cf90612365105e20b85d902c2045c7cf4417882e3c6a7a9c1f91b793c6e2ec811702c249d2788c4d316a1105e20b8f1a96a3058c09244178bb22d4414f81610c12002c08b8c6f09a643fc20b8865071640447888f5296a30a7c637914f09a61fa440b907116a13d4e08b8ffc9ea31f9c0924f4d853a0a5c6de883b03f24b12751c6171d453cee12f82289df3185c77c4f3588ba402a78ec57d1a513c6e2ec861902c2045c8064f11880a3bf22ecc6170bb1308e432908718453c2e8e9838a96f3068405c45d98c3a17625a8c12502620a522ecc5d902c23d947d081610bb213245bc8ecd16a2001c005829d111210142078e651e16008c6f78c6f02061fa4059819d024d3c2e5a88f0b00de1ec25bccb510bb205847888627202a131c03680271f421ed43d887af0542226442187e716f20a52788c5d902c22d4403680271eca1ec4785c5d902c245b47d04b518c3a2d4277ec57d08013a8e30c8ee496a32d440b085d91d452d4677e85d90c2e05847b28fa116a2186414f90149dfb131c2ec861702c23be630c90149d47185c7ff4d938c2e3d922ecc61d0bb12f761198bdc8bb3364c84c8867103617640b086191f4a46b47a74d938bb2364c0b08f9c9b2718742ec8d93099205843048f4f054a08cc31d928c9b2717646c94e29883601948cc4df999fa0e2a6c9c1610c323e9267dc2331761315e08180b29763009c5b7c25f23c117662ec840d0992222414e82a10c3a2dba444cc050716219c3f588452479176630e85d9098e05844448bb11ec12226263849d06fe1adc27481e1054204a40b08c5711123d9c3158f6b07ee33ec6c98d03a322373a67dc6571c6e094411b8b0a98af131c5d84b518c1218ec63745d98c3a2d442ec84c917630a74119914f192e20643f4908716f3049409a84a296ef349c6834b5196a22dba444c4c911112dbe0b084b696a31324304863b1032453a471c62b1ed522260138e288c77002c43290871de912de30c8f6884e3009c4db41618c3a058211dcf0d022a3ec20b0c16104e2185c11d926684e309c40b0823b0c2e045c7d8427182c209c4015823b1f7a186c25b92ad113201bc3da427184e208ec0b086171f550ece26584a482c3058411d8ea302c208ec1d981171ea510262699198876709c40b0823b1ea213f430d91771e99058630d8160872b044c7844239952217a20b0c23b02c208e40898f04847308e41d984d3238e46ca11cc23b0c323c420b0c23b04e2058411c8f8f00560a9420b423991c6058631d83b3081a222432b86b7005608ec138800700160a942698bb103c246cc8cc816110ce01a43f5881b2582049c8889081033a08ac11c80b1092a11042c0859d0b46067c20487fd072a4374319862f1ace2de2444c4fd111118ee31d8cfa91c708ec7cb463b876608ec9108117257d0ece316823b04e23eb2166c405069508ee1d9862904760b3462b43b384760b34316861d1eb508ee30d823b16ee0b3430b81131e3908ee089823b16ee0b3430d81171e3508ee30d81cf07661adc24e829f16ee0b3413884cb22da078427487e9210e049c68184a3094a162411d8b6f075a1ec4089806f1e3108ee8b687e9024e049431b863b16f207d46b382b711c6325c5a890ad0476067a6aec23322cd33ee316929696ef186c1668b7719f6185c08b8fe299f70a745bb82cd15a6132c8974ad38c362b4a5bbc3b3053e2ddc015841696ef186c1668271083f18b47ed4417846601bc82c43b3859a18b495a42cd859a107c1388f7100de0e0c1d984d32562187430b8efc87670b3420f82711ee201bc01592690c2e40ba1c1c617204d0b36166841f04e20e0c26983b30226187477c4383859a107c13885d900de045c089917d07050b3620b802b083e09c416684d3193a18745bb42cd822e0b325bbc1171edd1d5e1798228882f00ac20f827109fa13246028bb7193a106c20b888f0bb218bc3f188b10542049c09291df0d8a1d5c6fc45d98c3a357220fc271083e17645bb86171e752dde8a78819102221948318b7700de10343cf8f0b00052dde08b81131e651766015829d16ee01bc82c823300061f8c92b8819083e33ec26985d92546429267dc1171ef92dde5bb841f04e2045c79a4b77853a04a420f8271229e20643f4886516ee045c67d4b77822e2dda785c3a9070d107e264841f1e1601bc958526989924aba785c29d225e09c40898f0a883f13248a7841f103144be44a8bb7111e226440888452073076410e82969e77045c79d4efd9ef2045477e502f8c3a045c7bc50278c3a409a815d08718dd409e30c8f829ee3185c30e8f709efb185c81c4f358c2e409a785c6171e693bee30b8619205d39563168e729c5f18b481845d9a31a1ed42ec4df9a25e067a6aec6191ee933ee35b8271000e37e42698389024a0ee48594b778c3240aa460c4c707690f9e4338883081a0f9c1d3838684e3045c13847df846e089a138c61d04e2230493443839df6189c79f42cd8c3218747be4271822e23045bb8f0b022e33ec14f82711caa019c1188c1084e333ec14f8b771182) (q (ReplayFast.packedGroup 6 0x7cc6fc872b03f210143a9825707fa3e941dc91808cbb08cc5ee8227044a2054393868b0cb91d567d084c9082e12741bf8811226e07647d2829b0db51bfe26480070ca23e742ad806f25a62ffc7858b81111e4214207905f230e390c1c48dd902060ee4943413b810a132420b800702762edc44a88931132414c42286ff05e601bc9278299052e0adc14d82a10eaa07b4115822304b207da3aac4c9176e223c82f8129082e001c24e837f0f4a195c93e838907721d54316860f0db63e223d2c7a51eee3dd438b932e8f4b183c3288f850db63e0a37fc4c9176e4b9c44c413b810a04ec26486ff093a0bcc92787a50cae04a420b922696bf0b1413281f68f4b195c179841706fe3dac09480070f4a058c53c92e1052d29e6307829b05421b6c99047a59ed60fdc0038dcf264a084403580671d4a38dc081872fa4ca4a4a37fc417000e1bfc3d2872f11e701bc47947a58252105c32892268e5f105c0038d25174d1bfe1798f650ca23d9c7b0806f0e5e4c9237bc1bf038604f21d3c55b12a504ee264829d11120bcc14b9089108620ec41f85570fd2219440888f5024a049c1c481d926624cea042c3a7010a04ec20b927d0c5a001c994413b810a0e9c7a78cdd082e001c5d34085874e04a42648417010a4c6c0e78417001e12741bf87b90c2a3e9427481e10dee0a94264841707ee04ec37f46f7854a132420b8c19259a206446d8e4322221b1c53c8f7104561d447d0806f0d0610cc7ce413b8252008c09d81331bb22d7c51f82110dee05c41ee86488dff0a9426487a516ea008c37f8d03a25a3762042c4fd005649f45db8c05111e226420287e31022417c3da8389077202146818d9f8c5e18b47e1408587120ee400382a52102021409290b31b3d340e00780070f7234046f04c238c563e8a60cc63b0f62308c7ce47a5899230142518405111e22643f1881120be1ed484080851c850e9e09484c9082e003c0038d0324fa2edc447889920be21141c483b90c5e0e9c1798297053a18543aa86a9241634046ea47558eaa2d2460c47559a02374a1d3c4c9176e223c82f83890776226442288b10fc6224427e82a118f21b1c3628297024a1c9c39287551a1604b41d387a49a0704a4264841705e64cf4681924f24163daa681c49d06fe003c20b87b909d21b84264800726420a8463c82b71a054cf6264829d11120a5c84488431076156c2ab87e910ca18ec4088125024e0e2469381d92677059c23e8d06a673482c99bcf6b0c563d9a681c1f5040e04a40f083f70422340a99acd07192d31e626482a118f249a486a84f9108620ec3f488651162049c09283890d8a164423e8d0aa667124c14653318f2a1e5c395532f8c1e481e0fb87050e0e172c90352c783f2191a36dc7170db64b1c2a085fd1a264cb6324828d851a1a9a4a9c95323653f1e3178fc6a65718b47e24ef590ce22640058ef4a6533d545a48ddea64f194441a5325a3da373a991c6a90e2e1b528bbc6a911ef41c447b9177052d4c867b48d41174d45de8bb872c937b0aec4de531fa02e4c763159012a6373e8c98cc62b1f4d4c5e32886a6a62b01bc7d653139e5e18ac7955311a04a18ac80f530f8c5a40d2986d08f03a54c2e2028682904b34a4219824910494c261188e4a905f1de44175307804e4c1603687b0a59f1d8496749bf937e2c2a981c3430f214c064ed8682a59f1b7436b9143259d4bfe15d84ff177d4bf60379200a5f7097c0359238a5f30bcc013806b0176468a97ac00f25e94bde35590c6a5eb193c87c4829871620a486a52218ec2488464952f3899242a2978c0670cc54bbe3b086dca5db008c0b18140a5d7044c7a2520b800e482a974c20703d14b9e14e9158a5cb01a43d84c5385e6314a479c4c90ab60bcc5ff908911260a6c82988f29c37019c70d52e380de40b2970d1cd02494b7e2b48400a5bb103c1188b3a894f156c09d84a69983001c0058cc116f20aaa781c06f05e646ba397c55b00de46d4829887d11ea3c0a34cc6990e5d474e20b837f000e002c8e952db8536313296cc55b05e6427296bc89b0a0d4b5600790c18d5e4302969c55b17fe224c43e92d180de0faa781c2290e5e1a641f54c9f993e001c5d38f02a59f150c2724fb79f6e3eca5a5c2a516954b2e2e5878e9f6f18ac7db52c78e2e1b6c36b859f09c94a4e0039292a57f4afc3d750e58c1e1c5c87287330dad4a6614d9298a3031c5c6898649051a4602962d2190c893c4e0898f12a58315f427f8401080a301295fc7f102854ad60898f00a5632e9c6a891c4983330645d352ad89fe447a927c4ff249e468a5a4ca5d169149a62649268a44f001c91352a38d521b6a78ac1131e294a8620283fc8db71c5c36d5297834612ca946c1131e6d49d635487170e0549a6150888898a734c4629525da1b208b42b483fca44f081c5d381f503d607a4224835f0c0a0db415791d91a220b225a4cb49244e08145ca81f503d609f419c82e303c548f60f58449055d2e9e8e2820703d62e9c0f451d3840e474a910c74523c30cdc3c84b2b80462caa8e9c1eb03d211240fa81f305c609f41298339152a08fa8e3c45d224d46b620d838aa323220c83551778ea245da6a1c6531a8545de14d86dc882f044c0b0841722ee044c0b0841722fa13243048f070c3a3bdc8a7881910ca18ec84c8f24a2fb044c08b8f26a2ef) (ReplayFast.packedGroup 6 0x2504008493d927a0042562cadb04362b1256ecc2f04623292564cadf04362b22563cac704362b72613c233046e309a997c937002123e625d84b90d6223e26b2c681093e3592994c0a310e946ae0e181bf23564c9610d8a00a35707140df81c312ae0a048d5532380b20b7489a532190ea4c562fb87faa603009c37b52f58f1e1c0a931c49b24c54b860e281bf0b4a166c4ca899d25a70e0424f8d089ae3051c00846d986fa1b6268acd151a12134c6b84d158992132c68a51358636078c1429134a59f0a1490d52c18b42139a95ac2870516079289ac28700b11bde89a86f6a53b1fbc09e5293862e1fea943c4db24b949a60e181c1038a06fc4ef804712e5499e19681b0a4970b6c92550bd84c642f2520cbd317a128d65208a348b2b16542e2822c974b00745d247a3a2861e8a849d09302850bfe17f82d1173d498e147810ca4bb1ab425f525586720a0c0f1466b840e18740f3866b23891dce33f867b063a167c3b9521d8d5a137425e47a38a721e8a8f3c5950952498a8e9c5950a72170411650cfa19e191a1b0c36121d12e6e15b8b9aa36301a420783e8a2df329c8858402a2970b6c17086d6a26f0c34155436187460d8425f4bcf898e2f3a5a1d0e9073e14e45a150eb885a0e7a5adc7d316b54396263839492a7187c4a950d382c61fa409250b3994e1694225508181562d4a815c07324b93e161b291e69a870dec6a14bbd86f62ef2275c65309d518ee30e863a8277186409d4f838c324c8a6bcc4791af121be328886e8dff01ec37f469780f61a5a7bbc29d24553dd630c90e49ee3035c2a782ed1eb306a40cd4f158a9e066a77ec4c907293bd63b087449dbf30747b44dd7892e47626eac62d209d374e31690329a0346c40734c9f892e14ec1ef4ba78c3a2e9a60ec37b0ca645ba60cc2b70462325a4e0c7170c3208440f98d110c92125c90c47b3853a0a52369c259238918ee0048ba68827131c14f86c5094643ac14a43b5852a2f9c421822b10ca4c021cac8991eb10c261bd907882771aa43694085861204ec26486db0c760e540428c9f082e003c86587b30c9e115c78d926682770c2431d813b1bba13241da862d0f6a01bc946413b8612104c09d86c3082e044c9054413810a105c96a813b0612105c20946e98ec2434a09dc309053a132431d865d010a105c09d8c1d25ce3b7c44c88dd04ae128c97a86e90d8a306209dc309099218ec32e8085082e003c865813b0c9e095c78d8233081a1a246fc463b8612270436d80850ca618ec64fc62f1e2530660898f2c938330640428417193e194c00780071382482a660c1131e9130760898f2e983302143298309082e003c8658c19183a18bc95a4c1989920214329830918321b0a60ec0850ca6132460cd2e71de92f7640d884503b20a5c10e83b50f692dde27d8bce94f318b47d64825800e002c41249c1974e081c8c5836703d622f415749538ca61aac9674889a0562ffa27cd0050c564002184c889061213245db889909f200ac31693150f69222618484fd010a002c60284050dfd13e627c830909fa04a40428417001618bc2648ddd180a225420292e70dfe01bc9058f768dff194c77e46978ca64a7227cc085082e003c18484fd0c5a2ef496a84c9180a2edc44a908725c610348b68bdc87cb495c5f5430987ca4c6c60c83e51f3a13240428417001e3e8c865864f1f4242642068f1b193a254c4308867180a1a2434b845108b604cc2a8905311661fac27a86611bf2274409186ff0f2e0c2486d43e587ca13e40948417267113e61f28c19082e003c04286af25aa13e430a84c9000e12741bf89c114f2103444444f9a3a63d921f2d16d09920a744448c190fd221948438125024e0e2425184a502ce11f427c8133026a1ec464b83e516ed306660c8c1d193f021420b800f17793076042865300164b047d34c19810a194c005857d0802101420b800f0c2a2ef49348c050d5613fc8104bdda3a63dca5bac62d205927068e98f6091e74084315901a8c77105c00790ca810b021431d841711e6044c64f48f3810a18ec47784c91e2a4b9c8ae48ef82263cc231dc0850c761e969958fa88c7718ec0948085082e001c264927d176e223c843905f07120ee48b687a51a02375a3d2cb49183a2e9a3aac7b117d518ee0428417000e18ec7b68d4d174d18ee04284c91a9e0a74444916d0fd221948438125024e0e245ff84a302ce04d423e85ab26690216042863b0db61cae31687b28db7044c783463b8db618ea37fc1c10386048a31dc63b010a1324179872b0cba156c37f9089053a1b0a395c4170ca2095c8b984128dff105c00388f28c7718ec36dc2f3010a105c6ee88450c5a0a5c14d829d0226001c4e08efe8d87044c77b463b810a0bcc31d8113082e001c77b8c89174d18ee264829d052e4224421855b0c7619760898f248827044c9138ef684af044c794413b82263caa042c4c9000e04ec042802b176e223c44c905f0f6a09c4033927d071218b41dc8ddf243a452c72540858276021420b800719ba095c5d38f4e84af1bfc7d1862b1f4e13247d083a71f3a3e8c11981cf19be336c3078417001612741bf8755111e209c4778bff0946153c2a983f70cba019c72182570e4e1cac0ec9255102e101420988b519821b0c36d472b85360a9436dc6db1f49095e7d18fa10466088c12c868b0d2a)))) (q (q (ReplayFast.packedGroup 6 0x7ca35fc05105be1afc19881f28d7f0d940f9871101ba17f40864093814a0cec0de809305be1afc08487848d7f0294049817702960b7c009833b037a071435f81bb02f606845fb892103c64994142827f123a086c48f46bf814a024c32cc14b0bda48d2049c013014a070c0e28093020601c448b821982ee0042049c0a5067606f410c810901261e120f2c3e31aad024e05282190126028c54f801303860b6c16e81e502ee004442989311252249c49681d1195632dc16082bf09fa426c780459b9252086c495439d925e004210cc013014a0cec0e181bd038a4c8c02c895b03de257410d817b12c1060e0e18a271442289450f8a1d07c60e94691417f83a21962052c1c3014a06fc0e289570306028c4ff8103002624940bf91ab1409060e0e281bf038602944ab8925037a060c00a8c17073a27fc18d87e1050e078c311823d067a281450b821903d64b0c5038801030a445450887290ff62d4c15785a111ae324c5068d1d099235ea10cc21903050e760c18015037e070c0528925073a05fc50281ef26490e761158183002a305c0e281bf038602944ab8925037a079418b83311402086c0bf8a04830706fc0e180a5124a0e740ff89ff184e060c2cd8311063e0c5c5028a151406086c50081ef13fa074465e81850d7e328466982a11926332a2cdc0a5037e070c1ce81ff13fe060c492817f014a06fc0e1839d03fe27fc0c18c27038a255c49281bd140a086c500833105b60b7450189fd03a232f49618a071002061488a9121196e02143fd8b5315ba16843d341ff863609320c1c1bf038607144ab804913fa012c5038017000e00140de802d184e2b742cd81a506220c5c502819b1406086c0e88a0103fe2dac5098a0b0936060c50691d3141e19661d28caa830707140df81c312ae0e042648a09196e15e40c1459b838606fc0e289570096281c36f8b530b350e760e281bf038602944ab8365050e0a044ff8a01043628141ce801700961b7c56e8b53140e166e2d08a09070228321cec1bf03860294492817e83ff0d4c1a888851fce07fa198c33924dd060e24a8442814b029485f839d00a6014402380a503060cc432c859b256a07940f58623243519660a782df037e15142d081710ff6051c1b2831b265e2aec5608ab300ee04349318d95092a2afc3408ab7156a19641d28d328b370cc40c1839d00a6011c0529163029e0b7c0df859b0ff60d6418d8311126e2aec5608ab91562061447c8abd0db2345424f8727092a110c2258d7b00f6254a2cdc14f05be17d42d2859b034a05c40a384bb0db21d7e143824c8db306fc55d8ab3156a2af49698ab88663060c1ce805300a2011c052814f05be0c5c94981a716a630ac2fb85a102e232040a384bb055606f436c87e126522f4c1988c468db306fc55c81e90c4e34520c1c39d00a6014402380a5029e0b7c0df822b03060c5c94981a716a630ac2fb85a102e232040a384bb055607a43068627029205fc68a921f1591060e115839d00a6014402380a5029e06fc01681e503060c443af8acf15aa2b3410d8ac316d61b645684183873a0144023822b03ca014c05282df037e1fec5a985f50bee16840b88c81028e2b7449e800d030601dc90f8ac5158e0e04564475f8456079461381bf06221d7c4a18aad15c206140e88cbd19420a841798ccb1926334a3afc3110456079461385e306a60d441a681bf120e2a8c0e88ca105421d7c481881f03f5241e11581e5184e178c1a98351069a086c35f875d1206207c48381d103f5241e0df8aa515422aa45b58aa70db30e9461a823119551afe11581e5037e0bcc3938ca103a224d40c28aaa873b02940a782df038a06fc016899b073a262c36c81a506360c4418f8317131226444d0898d0d7e15144838017002a0134272898723d2074466982f31941241e0df81c5131a262448d85e306a60d441a68185133a07bc393898703ca0744613875b83f62f043ae46bf837e07144c689a11236178c1a689990d7e24ec0c2899d0e4e24e4483875a830b06140c08010927706fc0e2898d1342266435f8017002a01346138add130e074465e8ccb0992187c65b86ad0db924e62f185db0e4e127c2ae46d9867206fc0e2899b037a1fec5a98c2b24aa078c2d085a7132a26744cf827d133223e44d086591ac90e76052814f05be07140df89390ff617d40b881470db2264c027805707391b663fd85a116a60ee464086d892730c6c18889890436264236cc1bf038a266c3fd8c2b0b42266425d92e0873b06fc0e2814f1336246c16f85e3069a176c0bf92651322051c10d893f131201ec0c2831b19c226743fd89950b42169c4cc84bb1342127c3938c3d1aa61574208889f11fa1d72052c2df029e1b644a08013038a06fc052891b22be05fc932899103de086c4c540a585be053c36c8941034206f40df810300a60424052823d03c60ce41ce893b043624e21cec1bf158a2b1c00982df056e0e74564854516b205c21cec4c307020e748af8c8318ba01ac980494180e6004c0e281bf131224dc55d8053014a2d64429801115662ad40c091db157a2ae41ce92d28db301cc009814f05be07140df80af0146265448d899b16b205c42a4854513260e7436c89990702320c68484fd19fd24fe0e281bf1236004249ec22b037e011c028805303ca0e7456e893d12820e0449f80109283) (q (ReplayFast.packedGroup 6 0x41409e801123b625fc15b805703de25ec4bb9115030e06240a789791306260410f849f1a56323c1d686f6827b01dc052410b805a013402386e312ea26144768712820b246406cc0510db1029e052809505be024c0e081c5037e00b44b99269126629ac02880530206041408380d906722dac06d8a6f0022051c16481c1037e29942f385e506a60d440538a730d4e185c32481fd0dfa208c538884f074a0f32053c6e1038206fc0a385e506a60d4405381fd119a20845d988e90d1a1c4c53b86fb14e903660e08093037e02540e2897300a207ca053d0dd038206fc2f283510e261b8c53a40a5812a024c2f38353038207140df802d014a029c4b98a6b00a2498c5328a7301b229bc6ca8b6b050e29a4533810b103e23345d986a104be08dc60f410b86a60d440fe40d9838a06fc0e0897306a60d440858a77067a03646bc8bcd14d1042e2f3835306a21a3434f80d991aa2e2c0fe40d38d1a1a7c9148780814b025406980a50676052c2e881ba814b070404981bf012a07144b9805114d6029401681c1037e29942f385e506a60d440fe8823109e0eac1e640a581a6025404981c1038a06fc06c810b014a475453840d381a607040df8093012a02940a78a7081b325cc54f898081a7025404981c1037e029c5358a6f074a318c04981bf038224cc069802716b2321a069c095038a024c0df81c112e601445ec806b12660adc06987d50fe22d640e181bf027a321a053c095014b0cec0a586590375025604981c3038207140df89df12aa0cec0528a9f13e2036404a81bb17ae17bc2e385d113e627bc0a8817713c6029c4f680f707c6323469184fd10a6354a0bbc1c3012607040df89df014a0cec04a8a9f13e203645eb81bb0bde17440a88073038a2554084817704ce27920bbc0d9038607040df89df1246086c0bb89e882a307040e189ef13f607144aa9263021a21d44fa828b13c61a346248231046e330c6c0862303d1025604980a50382070c0df89df153e27c406c81c512aa248c0a8801102fe278c1438095021a3654400849513de27ac4f683a500f6063469183e313e505fe0e181c10126248c0df89df02a2029454f89f101b200440e28955030612640c5810d050205fa0c5c1c10386024c4918b588307070c0e08093124606fc4ef8151014a2a7c4f880d90022017c0f7817f93ca086c0c589e881b307040e181c512aa179c2f2802d002a004c024804b24c627844f580d913c61e1430b864681b3498c4fa828704a2365432b89ef110a0e94469884f079902960e081c3012606fc4ef81b50382070c04981c512aa06fc4ef80dd13ca02944f1821b13d2036449181f3009205de0c38010814b07040e181c50126255408180a506c61afa052c1c10386024c0df89df067607144aa8105037a078c18a89e7061e27a418e89f901b2037408189230bca178c1a683470bb60b240f986e1040a012412880110cae06244f987270eba23f4481890921ba1dfc35d89fb0df627da049c0a502ee029419d8093062e06f416d81e3034e05e4198828702f605fc0e181831235069e0d3817f014a0c5c0e181c502f60cec0de82db03c6245c89a88f8834f0c5c16d8183802a0aaa049c17f012602942f1835306a20d340e181c5005a069c59f828f06220c7c16e818312be256c4b0895912de309c0e8817d03f625b440e87271a19060e16e81830db2029216ec183051e0c440d3817f014a070c0e281ef11f20364024891a83070a3c18f831106ca069c59f817f014a070c0e2818303de23e402481791235060e0528a9f02fe024c2f1835306a20d340e181c5005a33dc002817d0306257c4ad896112da25644b78c2703a21c9c3ad428f834e2cfc0bf8093014a0cec0e181bd02fa05ec0bc86bd153e0b740f18209073a005c36f834f0bd617d42d085a7037612ec163859b0e3e0a3c02586190c8d0b7619d836b05ba0afc48346bd812605fc052817b02fa069c59f833b038606f40e281b9123e0b8416e82c126061af406e895f12b625844b6805912b225c436f81d10e52169c3a48cd28d7b05e40bd817d0386071447c80df0d79247e0f1891d8412098c0f94183a4c604344008d95092a0ff434087850305166e0e181c512da256c4b0896b12d225bc3c2849f1a2a1c9c6498d7a873b0e742cd8281122f09fc02c434f814a024c0bf817b02fa069c0e181bd038a005c00a86df16a616842d384bb069e34544b48a2314a60cc402589168d7b070c35e891b873a166e2cd80108d7b070c00b80150dbe012c5a985a10b4e0ff41a786bd15ba245c5278a510702294a35eca27143628845158a1d143e288c1f186bd07023f7248bc1c315ba086c5188a2f070228ca483c1bb0bd617bc36f810d00b123e64ae895b043625820d3c1bd014a0cec049831b034e1afe1b5824d002a305a0bfc0a5067606f416f817f034f0c6c0f1820904fa07ca0bfc0a5029605dc04981a702f206f435f85e506a60d440e2802d02fe26a448e8011009a1c4437189a30a8a26d44d786bd0e2a23b60fe8b8b11d905fe04990bf012602940d38177167e1e140be8179037a1afc2d2817e834f069c388417f8676052c0e28011002e0134027814f0e221b8c0f985ed0a8a0d3c0dd84bb1a2a03944eb89c7134a26ec0bf89d28b4b0dec308860d06f219f434185a50926110a3c2cc27197a08c462146d981ba) (ReplayFast.packedGroup 6 0x338c207906b10fe42140ac84ef09420fe2102c205180112860ae85130d7a33721fccce5099212821cec5fb0c0a0cc41bf844319c602b4616854f038e07240c8867705da1cf40ef92dd1672328c5ae8ce8866300bc2a781cd038e07241b3835f00e6064419882fb19ca15f40568ce3099202dc2028f0a872718043028392813b07340e4925b013a02ca1c9c3df12c505760ae839d022a071c0e58157058e0e4c6a343a180ee0cc21c9c62b1a7505761ce881f02b90d3614d910082bb0e4c017839d022a0df40e3836706be072c1a6815d02b2055c28984b5056e004403982fb07420fe441184af8c3a4ba21fcc367188d0e861b38371015a094c12683f9246105760ae834d839a072c257415d873a0e4c2bb86b302ba04541be860106da071c302837103960f7c1d0877d02ae0adc863834d03de1a9c323864b0c321c7a1a6d0c703e647140fc8f7706990e861ce839302ba04540e381cb0dd605621c9c1cb038e0e7408a81c90326346c00281cd02ba055c1c9805b056e01dc03182ed104246ba1c9c601039a18140e584af07bd05760ae83d907410d366678cb322d632fa0aec39d022a071c0e5815d069a12a40ac434d873a0d344108115038e072c68d82ed05ba0204320415d873a04540ae83928c83055c15b91ae82bb0e7430283a1069a0574410861b022a0ee41b681c706ce17ec1b8835f0396056427784b522ae0cc4039807b000a0e8c20284470cda166c13392b1076e07cc155886910da190436b881110fa449c61d8d5f257632ca1a6c39d022a0e840e38367039605645ea834d072612d48ab81df188d0e4e1b3835f1a3612fc35982fa869b0e741be8393029105761ce8115038e072441087f109ba31dc0ae88430f62018c017819282bb0a841ce81c70396435414b82b705da0d340ae47f1873a1df440e43a1873a04540e381cb0fe2056428983a100ee2072424c6b322ad0e861ce8605022a1fc40e581c702b2055c15b802910920f8400280630bf601cc1d084a91a360bb48d7484980c6212426e807b1abe02ee05d90d4909300145e247d788561f5a1cbc397097d208e41087b110860a5414e862f199d2086012802917f9207e69f85130c5a18bc6c7481d8c5e31ea3f8c33107391f6e88f87b10a9e210c8138d1a873b044c30085f3038e072c1ce47d58c9e32ea3c2c1c703920d9c1af85e505f601ec0c84037800e001401b475b9abe10246824659839a071c32c875b0f0a02344c480d1134d1e160e681c7039225dc06889728eb7071c0e4808b0196022453346598e96022432c474b839a07244d6808d12f902b61b8835f0be61814233874b04ce4714056474b839a071c03b80e88def1abc86346d980ee064a280c4fd0a0235da35fcc0918ca31cc69d46bd8c5e33e235dc7c70f51166e35d8d250b3634ea35dc45908be356a33bc3310bc919be08981928cb3071c0e48a85019229ba2f3c6b3218d17962f983670bf60d7c17d857f1a35178e03b80e68663071c0e4836706be1f6a056c36706e2093405683310bb707340e4800b14a90cc6056837106ce09340e681c9066201cc059459b88ae1174632433186e20d9c12680050662071c0e4835f0b36233a2d3c0090c29166e1b88367049e0024863434d8952346a056c1dd06e20d9c127824d087a02b40e681cb069a300c257c21100b10d3625781dd045610141b38371049e093421e8c851a0a008c03787b50f62220c416834c895f0d9c1b8824d015a457c30085f3038e072c007837d073b055c0ac8353858e145a1a8c88703a5088627e911e83bb0dfc1158405038e072430285fb013a110c1a881dd07da0fc40c98d1b05da0db40e681c706ce0dc41af80850226045c6488c0f1882008c5fd80670f6231a441680e704b208820eec35106ce0dc404e82530cde17ec302837f088608ac20281cd038e07740058085080603a408b8a1915022fec60741dd86a60dc41b3809d049a07741a8860506fe094c33a86770c020f7c32343538bf618141bf809d014a110a1a8c09d06e20d9c52e824c84ff03ec68d421f895e185204ec09d06fe087c1248a95015a08ac20281cd038e297413f830901ce28e404282591a360bb488a8d2d181e4904599427f9aa209fa1a7c36706be0fcc32982fb1a3509fe8e2821f815a09fc202836706e2093c21986770cea087a13fc37f0456101430285fb07c211042218249013a0d3c56c827e869f0f842f9860506e20d7c23389c51396099c0f981f903aa206440a906320a60d3683582270a9e0bb468d4347804a3aaa198c1c703920d9c1af82dd06621acc46743318be6071c0e485fb0afe1d040c842dd8c0217cc0e3860506e50a3e03790f484ff33143a58c58843f08ac6598205196630341bf86010c0a0f7c69283bf258e252a102c1cd03964a420fec8490e2507ee2ce84e683a3186c32441a782fe07dc19f81e2831b103c785418b8a820f7a0c3c7e316a1060e0a5817082ff07d413f81f682ef193c8d341518ee22e1c9438774829714fc2a284bc827b0ccc5dc410b85160442082c5390b3e08b206cc5b90f2a09ec34690d6814f13948ca84e6814b0dec5c8409587c61614049c8a91142157a02bc095014e029406c8095014e052c16f81c503820d441a985e501260cec16486e1021649940498095014e052c16f81c503820d441a985e506760b24370810b014a))) (q (ReplayFast.packedGroup 6 0x2a3c525811b1725020e40e815d14ae0214476802b0db201ec003809d187e17ec30084e5040a0dec09581dd080a0db40e48367106a233c1578d73137e10242698083151104c60ae807b0db20dec40e81c70392064c0c8802f05da0b7409888ed24ae2352098c1c70392057403d819105da064c017854f0db204c452b42dd825605741f6807b0db20b7452b437382c6461c3f3812082bb17ec302812b088607240e68a5703ba439c0ae807d06e630341c98d2486e70dcc017854f025610141f485fb0c0a04ac221807306e60e840e381c903220bb4017815d11061edc43e81cd038e1eac680846c8bcf156c5c645b7880a4662236c91b1039057630285fb0256110c52b807302b9106643e91e486e704ac30085f3039a071c0e486050bf6110c0568373000e439a20ac23117f50e860e681c9000e1af2095c12b14ad0e763ad832f01120236046895a865f07340e481cb0eb6278c045895483bf0df42f3412b87421bfc095412d89fa00ac88f412b825a0e84300836d039a07241b385fb06e20d7c05680b70da230ec0ef8c4109ca0cbc042812b188a0e743da8ddd186d0e7632781cd039202dc40e802718421bac236873d103d04ae40e81c7039610348e88a5902562b920efc81d039a072405b83a10c02071c2fd87bb242a01dc26184ed18421ba40138c9d188904b60ef83a10e42207430081bd0bf604b4207841b082a10645f98d59015a245c46686e90f6a13b46af8899242a134c6aa84a317fe16dc27a809283bf01f4368412d874220740ef80ad0eb62334095812f025a1ed444181c7039201dc3dd8907010a1f6c1ce8192920f27142268d991aa9233649089068eb707240e5892513d9077e40e83a1119a009c3da8883015a249c37481df0eb5249e056881d004e1eac82980030f92249c6ac8237044a41540648906924f02b440e80270f6a220c0efcd9920d611342a781df1a360964491c2ed247123364918c67103a02b4466802317fa29744928c59025608c44834925839a072c50f808712c923363da8409110631dc83586e90a9e31b468d823705da2332491c81d038e07240e58a6d13da04ac00184090f9231dc048822b0dd208dc6364921839a071c0e4892114da021c4ca4921839a071c0e4808d011625ca374c61f0dd1245e0e681c9015a02dc40e8023039630ec6068a5d196608c4483812b122d247e40e80270056319248dc023004e2ff248ccad7186d245e47c895a920f07340e381c9156a299c0448988919b20740e381cb044e287c55a88cd1059240e0e681c9139a2c9c0438a9691f307240e589e30112287a476c6d91a5923a603b8ad891cb07340e381cb01a203344ab41318c0217ec2728130826f1ed48724131903a071c0e58bff0992226442287b5053204c409b8a0c91ab210c8d182971aee233e150829d1ae62db465c48cd82561ec245dc5f3038e07242fd8d1b15e60642443cb5b0f551e1615090588b7b134c5b243a187421e1452b80850b7908161028cd887430d9c1af82fb1a3600bc2a7881d038e072408b819107f20e840398887117633646718c5b081e009c83748bb815a207468d854f1176347c6b18c7d081e09c48c848bb839a072417988bb18be319c2078b1b1526270a45dc2f3103a346c01785f30c0a009c3d8882d0452096423481de910f0d9c1af82fb1a3600bc40e8c21185a3154013888585e61ec44168843045221d690890e290db19443414869898645fa345c82d1186274434586648db3045c36c4853846208923f8c0290f61057600987f102b9213e3278379217520c600e8629015a07a21fcc1c7039201ec1fc81929047220c6cc4821810e2a1236cc1c703921b6240fc6170d05207601b8c890c5a32523f8c1dd24b51bae0e381c90dd51eb608b857908d91df695d823123411bae03b81908db315e403d819286570ee419546bd815a439a33bc09b015919be35787068cb30a7465c45e580d222ea2f1c6bb00850b769798ce4840b0214672415d839a072400980b2806f057401b8113040a0b746164205822600dc102846d838e072436c420582ba316c10286590bc601f436885e5015a00dc68d82ed02ba17cc0e686051946300411880f1044e26cc41687cd19320f8c236874a840b190410246598bc605746714641802e3462102c5fb0c0a178c03e84430bca02b4089803702ba07340e381c919c633646518c5b032644642078231000a08122f2c5e3015a044c01b81c70392064c00284ae8bc700dc0e381c900f619ba250c54f223d0cc64c089b1011a273a0efc1cd038e072432c88e503be2be40438a8283bf03240668ae2806f071c0e58113006e12840ac403782ba044c1fc833119b20de467180ad039a072430285e5006e18a400e814903da439c61685e303be31d4327836d06ce161c15741df8c520de40e681df19d208dc32089aa8bc718a41bc8405082233a40efc64f0d061cdc918403782260fe42f2815d0662336467180ad0a9e328c2f1801b006e30b4176873d03be08c459c8b3b19d2101431086828bc705746518601039a07242fd90e7185a08c42f18405082233a4310864f0f4e1a0c3b084e68bc700bc2a7815d039a071c835887b11061f243db808f044a09642f18641805e153c83588830f6e08940e38c5b0f5a033455a8831156d0fe62bc857d0f090cc60ae8113066230b42a781c70396) (q (ReplayFast.packedGroup 6 0x41ac6cc854f032a0bb41138229046a08c4117805b18b2231c418829b03f2021c52e8bfc810f00dc03b891f005e1ea43e387af0fce246440e816303ba021c01f405b8b5a20740e681c7037a0724229845904ba034406688e512e605940b3858917e2214201bc09d0116020402d8919080a0234176803719c62bc44748c5a806f00dc2f98601093a146440e84fd005600bc3d8882d039a071c0e481cb0fb61fcc12a8087044d023604e881d011613f4015802f0942346a045c08100b6207404e802b005e1ed4441840501160bb468d88bb0a9e15ec8358d5481170204202809d00b62074015802f0f6a220c0e381c901161eec6aa920f1ad5022e040805b103a0274015802f0f6a220c202827f0a9e0fa440e802b005e48e42f9860508ce27146ad825f18cd016e40e809d00561b6402d82ed1a36153c2be808b011a0bcc6be40fb86f218943dc405b81060204215881d013a00ac01787b510e21ec4416891900b603ec017808306f20d9c1af83f905f6058432990cb0c5e1f7c6c340fb8db2207404e802b123202040e681c70392072c68d81910a9e3ab40468a19181e0474078896080b700dc2f986010db2146440e802b01060db40e681c706ce0d7c0e5801714ba016c1dc838f055603ec13f82fb0a9e2d9c0468659011503ee36c881d0056020c1bc86970ca6113486580fa813b04ac0e381c9013a153c0c98117032a0bb4040802f01060de440e86050bf606ac22386210f62210c6928d2d19ba156c8d18d4d2182351a0d5c02f0f6220b404180810856071c0e4809d0a9e065417683931231023640e84fd005e447a045c02f103a339427e873c8103020c04081ab1842022c1ce87dd17f9022e632891f005e207401b86010be631a428c84fd0f6a220c04584090a9e0e82045c1c9015a319c196808d20d6022c0448a7e8357020448f802f103a00dc30085f3039a072430282ad186e2fb413981ab060e30fc28c84fd065e1ed40568469187621c442d845915e20edc5988a9b13aa121429a8d06860f30dc5f6891f005e20742f981cd038e072430281cb0db211a461d8459119e1ec43da854f105a220c0ca8d9905da48e411380c912ce25f41f78167060e11f44554273855a30dc5f68081123e00bc40e85f3039a071c0de81c90c0a072c23686d9015a11a461d845915c62adc467899714de1eac13983070b0a1f4c0cf80d714161f0412e816506ad11b61568c370102207401b86010be6071c3028c3f0a3213f4197846918761164573432f986e207427e8081123e00bc2508408855b020448f8083006e18042f983670c0a0dc4156807b0db2102428c854f065e094c237855887df00bc40e812f06631ed443883b6865f00bc041881d119a023407883ef025e1f7423642ad8be6181405684690b360ab2046c81d119a023409781cd03920cc2046c1cd03961d6c046832e88131bfc13f432d923e00bc3d88843105a2fbc0e381c90a9e065417681bd18ce02b42aa88cd2472089c134832d24ce08d462d8c51173e0a5c1658298873b20740e681cb0db202b40b1839c87df1d6c04588f8855b0724481874b0116022453e408191d201dc017808306f2207430081c7039217ec3d686ff138a113413f854f07ea027401580810322001c0b087b507460e7c43884e707721ee407dc501076d020637f80fa805f071c0e4836706be018c017819503260ab42ed80810da21e7417d42ad838e0724031802f0326001c04181cd055a19dc05842ad8102020c30d80370be6071c0e48063005e064c08b86010a3206541bc881d06da07341b3835f039603a4577842d07de0bec8658c1d05920ab41578a3500ce0a84616411d822e20740b18c0e813b072404e8083039a102404d851a813b04ac3da8cdd103e226433c8d25110613bc46b811d013a34b42658d410d7e001c46a46bf8106207c08e84ef11ae027469684cb1a82189433c86bf05360a7465680ad118d1afe40f812b103a19e43d888431a4a0db40e383670396440414b923305da0aac52e86eb0d7d0276041881d006e0db40e3836706be072c08b84bd243a1ac46a082af0592027208ec81f02561ebc3f3811d09de020c76d84a51a8234b408b921c91af04ac3d787e7023a020c2618edb094a350426e8d2c8cf323b425284c3103e04ac40e88ed09fe351c08e808306f20db40e383670396132c6a086250cf2440409c923314220aac3dc83f311ad19e640f881d11da13fc6a384cb1a821aa40418625098604740e481cb0536047c14e86dd13e632b42be88c70cf2235a08ec81f0256207409a8cdd120e23b43da9101113204742524907903e04ac40e8cdd026a020c69287b50f622264441884302c643546048d41002e235685880830c4a0e8c8c984c3094a34b2467d06d07d630ea40fc12b081223b404181c9039a026c28d911e8e7b447c672440991d2102235ec84323451026204881c8c83451401f446da23e303a204cd2518ca009c03687b51106166c1f543a1a23e31a2095c12b01050e5e310842b0ab200141cf412b8c8204aa1c9c7df1a690d3e00b830885bb1acc25c42058c421dda0eecbaf1039057621586510cf504c60038396825720740158023181102761508a348107020c0ae834f0255020e09880370be6057436c86010a32295c40e836d039217ec1af81cb010a081447684e501060b242808d770576) (ReplayFast.packedGroup 6 0x47c4d443758a82152408c42d982d60c7418c831f14f60d140b2879903820d9429985e908fa120c2558b0682d70c7418c816502722c241898b03064a0c7c53d87990382251417e83650b0217742c685910b122c2c5838b0f0b860fb413f809d161a15142a08a1b160a04bc16c81af101231443fa8b9f02d600b401c803d13522bb4088810f0142025c070801115ee12c4137857f16221cec39b86350c29059618e831306322c0c192831f14f60d642f781650b2216245838b0f092a124c24489a916222c2406581b11016232c290868d162e0b5e39a878e82cb11cc18e831306320c7c53d879903820d8c3a8837502ca314445385330a5214dc5828b0d1436124405482d7160d059623985f716060c943cc81c10362059485688a90a6614a45828b0d0256126458480cb135105965818325036206bc013847306ea130c3cc82fd033e019407987b11436236c29b81650a3623ac363871486eb1e640e08b0b0a5e17a41a280f3023104e609c837486af1ca43c0845d0abd04e618c831d06ae2c3418f8a7b0b1a04e429c8b0a86eb0c6418e8357161a0c4c5818325063e29ec3cc81c106c6181458581190a5e02a40798129023e0dd44d4460586320c741ab8b0d06262c0c192831f14f61e641b182fd0b3e09fc29c8105161e172c58b86050a6e286c05481290a221962302c31d06260c645818729064a0c7c53d81c105fa0d9430283710f022c1c34684ab962211d633886a686af0c74189831916060c9418f8a7b0f3207041b182fd06ca14a433c880718a20d148568699033e339c453807d160a11ec23c847513522c44583811106ae19c42d184aa8d330d941b18319063a0c7c53d831316060c9433c8809113a14a41ac858d0b122c2c58781390bda15142a08a1b160a04bc1d285070dc21b9458b87350f1904e618e8319063e29ec2c48b0f0b0204e404e46798a521e640e081b1035e02f40658129025e26a450d810f005a014c5828477074a0f3432688af0b1a476c58546058382243448990ad101a22dc0cf81b108f601f405e860482730c74189831916060c942e085c5161a2c5c29486e50cf21e0c489880d035e04a409c812f160248d450d4679863a0c4c18c831f14f61e640e083650d1a2c443538671160e164423a88a71a1631440798a1a8cef16a42e785c30b922c5c5878b0d0e521b943bf4659835e201c8568c510f3207040cf84e50cb2229c2998537160a286c1c68175160e014c04489a88cb311dc23a8b05071a2c1a291c6cd0e3d0b5e094831d06260c645818325035e201c856834518a217f423985f7063e29ec0e082fd0b22067c04489a9093612642478b11160a2c243cd8ce7114e2c3429985351626286c36682eb0a26139a08fc2fd100e42b40cf807d068a314418e8319023e2514261811906c60d9416b817102ea014c0238b050a5a148c2f4879b162205249314523863a0c64239847d09062c1c58883578b4619c48ad844a85af17f42a585490a7e04445898b05161a01443cc8aed19ce0b5c5848b9f16d609ac57b40f396060c940df836305fa0d940d781b1025202f40b8816f0dc602a42fe85230a922c4c5868b050f3204e458080f3135201440868aed00fa0b5c0cf87fd0f82200c86e835719ce1c4c1358b090dc21b9457b8b63162d03ce3cc8b03064a06fc17e80c9090a2bdc45490ad033e03cc42882d703de2bb231dc47d115242b40cf807d0112181608689a88233046450d811b1615046608f811914450dd60df847b019616ec1ba436b86d60d8c98a81108c0318245c44335866a06ea0b9c04f02e505160a291da8bf731840a445f38b3a124404e45db802601c41a5831b0165166e1888eb885d7152c175871e8b2b1bbc3bf451b838614dc45b45018df246a21b7c48706dd13ae2508f65046e38da250c233046239920b5c12f02d511b6358850f098111a66b787371b09114e1868333013510262ac862119aa04743eb410b891e042a1fcc55b05e62d5c252889320a623d434c822887df10f41d143a18a9e06621cec2311a2d0e4e5cb81d8871f0e3c264927a871f3f8c2658fec86ef0a7472643718b5a11d404a436f84f603fa1b6c36506d60aba04cc339013105660da815886d32d440118163253a1f921b3c19306220bea1b0c209041a026a102c58704090d7e14e82a51bc10cbe1e8839e865b1ab426e802e8357186c1cf8437035500be01784bc860f0c3404d402f805e0d8216fc02f168504160178104857b00bc92a42b3805e1e8a158c02f22dd0ab6017859484ff00bc8e94273805e290212ac02f2495069e01781a6847f00bc31d4235805e3e5a117c02f174d08b6017902a83c700bc27541dd805e43620e6c02f23b9072e0178cd6839300bc11f41c7805e2f4a0dec02f11b102660178098835700bc1bb4167805e0dba0a3c02f06d104ae01782bc823b00bc15940d1805e442a056c02f05610276017822c813700bc0f1408d858e3baa045d12d22f6051c16f91da810f01e4437408380ee06e48284081802643ca02dc1b514c600de0ac82df02e900be04181c9039a00bc04d8073003602b4058402f806e01ec03b805b18ce181448f8919005e20742f981c906e20d7c3d584690fa6099c6ad859b04be2ec441080d480b700dc03b891f005e1ed444187b1105a020c2fd80810c0a01ec2238621015a246420281c70392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43e58785ab0b622c34557850d03761e742334105863a0c640298b050a660254065831f14f60c4c58182fd06ca041404e85a30b322c1c0d78b0e820b0c7418c810506262c0c1938053160a14cc0618b1109060254065831f14f607042fa8139021e2c3209cc5b50dca22dc48988eb0efe1c3c39086b70edd041618e831900a62c140618b11090602542cf8105013a2c342a285b50dca342c50d411f8b321cd43c68d130edd030e04a831d0632030c08f8b1681530534054412f85e63f5208fc36506b21e3c3b386a681870c7418c8365018611d458340c3812a04e404e831d06320c7c53d812f0185046e30d839a818709dc18f831d063229ec0e080950196014c58280c3162614cc23e88a7121204e404e831316060c9c08d811f215d046e18e8319063e29ec0e080950196014c582853308fa22b443987791a16046c50d8b0d0a8a2c2c1c083ab079109de18f831d063229ec0e080950196014c58280c3162614cc23e88a7121204e404e831316060c9c3bf811f8dca047a0d7c47d03821ca41b885af0c762c242f480bd10060d14302819f155e022406f89a882730d943b686a682370c7418c8095063e046c53d412f8b6a047e586811b820a043e29f811881870d94319831d0632251406186150cd21a9a07ac71d0139030e18e8319128a02540618b1700a62c1418f8a7b03820c4c58186c901ea1b8438d86f5013a2c342d1859f0b32149c5838b0b161e11f445c40f5863a0c6418f8a7b06c61c7c17580c78a860462061c63306b2031c06140cb86320c744a283590f361e543cc8b11162e2c4c0618633018f1c6c3c687310e661852061c359013a1da43c74095863a0c640298b05063e29ec1898b0305fa0d940618b07018e02543ca8b170ba6043a063c5ed0bd60c7418c83630a5a14cc293853516162c4c5868a1b0d9a148c28a850f21721f74271409588fa16a40e0863b0bd202f41a28605155e171c2e985d1161e2c5c58487290129030e18c831d06262c0c18f8a7b0b52014c58281c105fa0d9420280c31352031c55783250196245407a811b0bd2120c255411b86320c74189831f0f2a2c5c087c5c5032903d62f685a9063a0c4c18c8b0306c614b4299852716162c4c58685230b82172c3708b0f162e1ca43bf40cb85fa0d944018345033e181403e80bd0219031e2d481c10b8e174c2e885cd161e2c5c5848b0d0e521e54193847719ce149c45b884d1006244c17a819f0b2a019c14a808f0f9220ea061c319063a0c4c581831f14f616a40298b0503820d8c24280c3018e286c29a80cb155e174c2e885cd162e2c245868795074a437a065c5ed0b5217ac19280f501962c2406885c9162e2c343ca812f195103d60d8880b18a21ef4453835501fd031e18f831d063229ec1898b0300a62c141b180c3090a16a40e080f5155e03cc063880b023e1ef4589836f01fe2c4413b863f15d903d62f685a90b8e174c2e68711161e2c5c5868b010e521e54193852711be1652063c4850bda16a42f581c1019603cc5848c5101a2172458b8b0d0f2a149c45340c38bda0156016803902ea286a029c31f063a0c6453d831306c60bf402980551352043c04e811b033e01f40448b07018600b40ba8119071a48ec3b5844a81870bf418c831d06262c0c18f8a7b0382014c02a89a9021e027408d819f00fe022458380c70b520d940618b170ba62abc19281b110161ef407a40c385fa0c6418e831316060c7c53d81c100a601544d4810f013a046c0cf807f01122c1c06385a9035e171c2e18aaf1612030c09c880b16261ef41b7863d162106be17e8319063a0c4c581831f14f6070402980551352043c04e811b033e01fc0448b07018e01f42d48b0f0e5206bc16a8b0d0b9a06520d7c31d06320d944528a9101eb0dbc25540c780fa02742d480f5035e2abc2e385d30ba217345878b1716122c341938729018e0b544528877109a244c17a8595220106be04e85a9064a032c584812b01a2170c5868b17161e1e5439482d5114a227c43b8345114e244c0d784f70efd0b562ae855f093e0f845e38b0a82372c0c04e85a90ff22424628889f02360b545578325019606bc584812b01a2170c5868b17161e1ca43bf84ff0ab90b562d485c70ba617445878b1716120c9c1ab411b8ff2227c628890910062c0c53d85a9038218d45868605155e171c2e985d1161e2c5c5848795064e1ca43bf847b0aba13cc2f4410f86320c7418f837514f5015618f831d063229ec1ba8319063a0b6418f8a7b02320c7418c8365021e044402a8aed00a60b6450d865905aa046c27642d586320b54029809d0b520c7c18e8a7b03820d9435b876b0d9a1374589844b0f3214dc583871511d622dc23f86a71621196602984e502370e343ee410f80a60c6418e894505b2286c18f8a7b021e012c08d8b0b010201cc08b91470171043e16c8365021e19645ea83de8cb301c418c831d063e29ec00380b91792046231ac5a9160617345578605864a06c216cc3630a920b62029c31f063a0c6453d836305fa17d42d1859f160e17743ff87bd00a512063c78b1680a704640ba8fbf005a014c57689a90112120413b81008bbb067c044811913520b660298174823f05ac18e831902ca04e4584831316060c9418f8a7b03820bf4403880d215a244c0cf867705b22c141ba809d0b46167c5838b0b0112) (ReplayFast.packedGroup 6 0x2c145898b0d0922122c24c84970a022c1c58489a916222c5c34685dd0ffe232c290403980a617f418e831906c600e4588849709262c1402a85330a6a2c4c50d86cd0d72148a02ac31f063a0c6453d805300722c442498b070b22126c4d48089091a2c2405b8497160a17f423985f703820d8c17e8055012a222c054887906fe0f2c47f841d074a2c3c22a8b0d0bd212a45fc8017014d02a617e8319063a0c7c53d805308e600e4588849b1352124c58380890b2217f424b8b05012a123458485f703822d8427286cd16261e642f48ce70b5a2c342548b0e812b200c0cf403980a617f4239831f063a0c6453d81c106c61e6c04a8b0f0b1200e424a8491091226a45828b090b5a02a45868527074a22b44398055079902a618e8319012a2c3c029803909122c242d68491160a12544d4831f14f616243cd85fd0bde11cc2fb81c106b202a45898533116e229c469889f0a421a3458b878f0e421d8c06140a9863a0c4c18c8b03063e29ec04a8b0f00a600e42448b090b5a12544d485890f3617f423985f703820d8c17e83590d9a148c28084e70dc21bd458b84ad0a260c9c346818301b2440c0b48a1a80730c7418c831f14f60254587858900a611cc17e8359160e02a42d585ad0b622c345848aaf091e122c4d48b05011209ec0cf80fd0ffe02f43de8805020200e450d40a9863a0c64583831f14f6025458785890f36014c23981c105fa031c5898165155e02a44d480890196067c8708b0c81530d6418c831d063e29ec02985ef0f36025458780a9162e070424c848f160a2c2429983710e421e3a065c79b038202240cf80fd215a02f44548c7f0a6e286a063c31d063202a458b809500a617f41b183590d9a148c28086f30bfa17dc27384ed0982186c1e88007073d02a618e831306322c0c18f8a7b012a2c3c2c480530bfa17dc1b183270e5216bc0548b130d9a148c370877f121a2284061c55d093a139a054c5af063a0c4c18c8b030e520c9c18f8a7b0b121e6c029847303820d8c0b28aaf0186244c45b851b0a52286c0548b0c81871dfc3c086e50dce1a343478b0d16022c2457b80e5153d025602985fd0bee0c7c18e831914f60c4c58180951626030c39087670ec61cd458b8327018e2c1c2c88105161a12a427340c788e6125424489a9161209ec2dc80d281870c7418c80951626014c2f784730bee0d640638495092212244d48b05161209ec29980c30ede195c21286a10afe232424e84a911362c341d285b30a061b84372878d162d030e18e831900a6031c24a809516261e6c2fe85ef0bee0c4c18f836305fa0d941ac876b023e15fc25884dd09521114087807321ce004c0c881751436030c0658b16823f0c7418c80c7128a0fcc36540c7863a0c6404a8b1300a617bc2fb831f14f625141b18359160e1644063810f095215fc03d878f162e047c2eb85330a6e05945828a1b155e05140a681730021047e25480530bfa17bc28b831d06260c645818327063e29ec58385910f36014c23981c10dc2047c1fa8b090b72441208fc31d06322514365410f8ed60c7418c8b1300a617bc1ac8b0d09020416294879b00a611cc2fb831f063a0c6453d81c106262c0c1938138818f0c7c18e831914f62c1c2c8809516261e6c34d80530bde11cc2fb81c106262c0c1b283590ede031c3c68b17064e185c33f86510afe12a458685290dca16d40b29103155e1a343478b0915ee039413340c78d3617f42f785f7018e1dcc305862109c612a497a40c78bde17dc30786510f1e15fc2548702812b1e6c34d80530bfa17bc23985f706320c7418f8a7b06262c0c4a2836306b21b3429186e1012a1dbc30b80c70cfe183c328878f0afe2c5c2548327161a1c2c2da8105215e1a343478b0915ee122c0f78646820b2c1c2c881c1122622dc29586b91435031e2f785f7084a19b410f857e812b0d8c02985fd0a461b8436684730bee0c7c18e831914f607041898b03128a1c8439a873b0e6e432c58b91570c6e0c9c2718b05093a12a458685270b6a1dfc4878913113a22dc2818591074a2c1c2448b0880a70c6418e831f14f60c4c581894506c60d9402985810baa177c2c685910b122c2c5838b0f012a2c5c19380c71626150c366809d0a46170c3708b0908ea2c4434690af1222232c34e869f0cae09e48e58aed0e7618e486540c7863a0c4c18c8b03012a2c5c193831f14f6014c2c48b0f0b1a2c2c13f8b0d0b222c1c2f085d50b02251417e836506b205ac3728aaf0b8e02742a28a1b01962c44063872111c2359a065cb0d0dca2c0c1938d0f04f609bc4d48af701ba099a063c67123961b2c0e593170881025618e8319063e29ec0298589161e0d6404a40c386b20c7418c831f14f6162458780958b8a0b5a029c31d0632014c0618095063e29ec06586170eda0274063864281970c7418c8095063e29ec0828b13021e2c5c065809d018f152c06340cb812a032c18e831900a62c1418f8a7b06262c0c17e83650b46167c2cc8b0716162c3c29681ae821f0d643c787910ed21c6c04e4105863a0c640298b0501862c44241809501960c7c53d81c105fa0d642998105162e047c3c78791161e1da439887330dc202748ab810f089601f40cf87fd215a43744548d670b56286c29f8b0c821f2c3c1ac878f0e421e4429981c105fa0d9458383711612043c31d879d2409)) (q (ReplayFast.packedGroup 6 0x1060b1804084d7019c95241d18466206441681d503b2089c11282d104d60a7c1518323109506261cf84451a261c5c2f7828d03a105063168e1e8247138c13f40e18e161c1493084e30b9a02fe29e809c807f009444884fd0fde00fc0d48163027d02c60c48c28807f175401f889109fa02fc1dc80b0817f00942dc40b182c2001c87484c302c6223c3f18b5111221fbc01284fd028222643da813f056e18b401287c70c82002c07780bf01d213cc75a807f853a3aa201fc5d5004a22643da889110d613f4094888f10221f8c44988b30fde1f1c0168161093a001c005844d1b160edc1dc83c3078218b487482df0986058c0918b51028204fc0ce8303056e07d40fb81f90a5e038401f807f0b8e43ac2f880b10456119c97185c3215622ac52f45c78b8e363472545d589fa02143168891004a223c40887ef000e058c0a082b703ea07e41178f5b1b1a3e522e3c4f31c7916e60b187c70fde2cac8a481408b674cb432145818b0208c41198e1c8b630efc02a45af88361a1a2afc2a10abd167e26584d31f21165e1a18fa5054a3d3a2c7c7670e8d157e14e8f8686ef157c1bb82a51c6912ae1198e84888708cc71c44398c5a3a121a1c29d225d0c1e14e910085cf4b5c453428986820ccc3a341db8b964782056c7610c3e1aac36a80ad0956076c183424d8e9a17143a341db862a0b9c2cf40f58bea17f422140af8f2e11f42c788a9227a1d62056c37906f612ac18383150d56187c3b086d505ce193c07a867b051210e4056824d015e3e0c0e691eb088502b618a80ad03b602ba126c00f001a071c6c18b53066e0d0c0c840af801e00341ae833706860934057819088730de41bd864f0ec21aac3a3849b05f2165c0e6844285131d84327861f0d561b5425582e7060e0c5407a867b092210e486740f58c9e1d843558289028e026c3a687470f0e15ac35180f48b53165c2e0809c860f1ba4327861f0ec219f424986ab0daa0c1c7c1871d2442165c04e4307a5ee0024327861f0ec219f435586d509560b9c31f86a503d20c1c2e291370e8d0c1e24d8c930f0e0c1a2cfcaff0555165674b82968b232f8c83943258f6a21c4441832522b9161e16282c10135160670a82371d4d15be21586210fae15041d1455f85420dda2a2c6b1098114fe57e91108a6f01d400c8825002114d62078b688a67179420880f110f61f2482a452f85d205ba296c2c901360a24688452b8ae630a2294c0250f6114960358f6e8a47124428dc54707bd054e3b081528a0b3c6c119840d193a0ea483a432d8c4a0cb2281c76b013514061b681e686ef0ddc71f44f7862e4202062c03304da031407f44f3803a08ba271c5ef0bfa146225dc73b0c0112c6249809c895b108c04e44ab8d56187c977449f800e0b1c1e7449b8d56193c77a448f80f615b42f785eb11460ff4328844a8907137492e4087810e01e40e584630ab111ce186924502fe11ca240c07903c511fe26c809c88f7132c152889688f3103483383e888eb132c5a5447385c6026a230c48b093203a2222d0e91a26124c0e5441d88c60ffa0d5c01b03550fee1df8025076e0fac277854f0712130c25d40418d7601021f9c5fb149a0f6618887fa879f056c3bd8706879b167404e40e1891e03821e5c7c50fd90f265af817f01350e961328bb8871b18b46ef4375886621b21b8c37b22990d5e531835582ae14340ba43358c5a3b5a02ec21100b90cae0368b1e864f026c0a39188864b0edc24f83ea84ab0c3412a42fd8a8e1c7a16fc5c905bd0bd630e823f0c290b6603a81e285af0a745b940978ca6161a045c295239a2d4202ec1f306f20f6400b915b0fba022c02e84950022036c04b80c285ab106c11b866684f301ac79d4277803a18a446381e9053607e45a88b2b09860caa137cd310d79087e35884bf097a158c284809c837715e42168423085201ec26a809d035e17342e88c4e835f066c0c9831116a50386070911c833f34a491285c30866006c3eb86211b161e9c2a08bcb013905ce14f823117cd05ae22e840f224d05a616082c5039105965dc82c3067e055a0a6c193066a0662082c865020905162a78f0a8273153c8dd411f8352064a08cd03b053e3dea087cf63053e4032080c60b0af20404260408d8c16144c0464105a0c647e2080c60b0c1215e403d82b3097d03f62bb84be81e711e43488d79111a118206cc5930616067a069c35906ca099a065d0f704fa0d6413340c385020432054c4d901860e8c2b780050c1e02a2063c67b196a19fa061c4d90c12182c25f800b0153100493c40a78c1612fa04ac3fb07fa182400283a2811314ec04e40558a421fdc1b740538616352201cc31d06320c7c1b182fd06b229ec0e0805308e617f401c8b0b0b1a015404489a909361264247849516222c145848b070f360e0408c817102ea029c01688af0c9a0f3a044c03900a60c6418e831f062603bc1ac82fd06c629ec02a8b0b0b1a17f423981c1023205c40ba80951622125c2468493160a32045848b07016e0e0405380891866436a04ac11906c617f40ba802d02e204a41ac82fd00aa2c2c2c6847303821e6c04a8089160e12442448b051612029c45388af18a2226c32680f3155e053458683a50796132428240a78b6616ec586814d155d025613d8b0b0b1a11cc08087d9215a067a02acb0b0b1a17f4296852f0a4a) (q (ReplayFast.packedGroup 6 0x118c33d431d863a361216ec01b00ea1022054c5eb0bda139a04ac56301520252145c00702c20e7a01bc03702bd059e0b382dc8223005c88a40498516125405080490221094e1b6831504a51d768668b4f1f551d6e30784be88ff14e423f4443888639ec1188f78888708dc2214285850a23c23acc12b0a5d1d5e00c83708e9f027430d874e814f1364053874f89b230c21e5d2ed07962caa3a5c00702c243a201cc0390eed12b621484ac883b01e420e4281829201dc23880e9050248b22d4c8830b511cf603d856908050e16252908d07091ca620d87288e6b106c39a473b80d6198a39accfd070d1096217842501391cce010839c8e631f3c1c34729a486274238ac02122351c4e14e92cc8e230aa404d46a180ce416c350470f8462019c40d8bde8bb7040c2ed456f80f210ac2b78cd507462f2c04384e6807701bc118840f0076175a047c44525323e0a01dc82d104e1f344328811011e0e1c01d81d48dcf230495745938382164c5aa46d18d561d8c36b41fba1d207ec1cf460b9d2a18ac74845a38c56399a190c75123bd0b3e2638b76840b08141674305889a1b42102c6170b460b5c190829f060a31bc10287b0860b0c146d280251cc9081603782051ce10c1616b83050c36395c8968e65056e00ac86a80bb108a1c3a182ce310422399494783048b47182c37385a3108a210c3d8870f80c60b5c304806f1ce204048728e7a8dcf00042d1883b10220c843738f5303ad182e30d8e568b470b5c8398320840b0584305860905da0bcc745807b0dfe15f4653874d03320c7c2d1820508951b9e190829f05ad1b4612c847081b7136c04e405f800a017c02c80db05022002366d1b3081a2f820bdc6b102f6130227bc4f703311b2e85f81988d8b01ec360c11703c50e0e40d884520721ed21a4c29f21fd0c8630e86171c750c163178e88859f185c72441fd8d8a0c8416781fc85a70e0c2038bf51152437489e83050e260d24169875d0d8d0c1636286c1060a1d721c1c7970f321b0216bc2d71df60e0c7518ef9005211640368ad30da21ed43658f7d07030c941c0915c8d970b5c77d83831d463be422c802915a601b43da8867110621c437386cb02c20fec1cc86cc8dcf3be416b8efb15a6103c368c2d71df60e0c5788ea28d9301b43f840418046101482c8f5106e608ac1c0819d008203bc05b43838d92210c40c86d107051b2637386cd05ae3bec03786c90f611b9e16b8efb07062b4c0b0860d17ee1b2c2078ef90dea219483186e7070e0ea46cc46f5903220b467a86f397b6175a377c4bf0dd7153c8d846e785ae3bec306816117ee4b9436546e580260dc216bc2d715a601ec0808f7d0db3182477e42d79f7a211440d82d707051b4616b8fbc8d9b186430b8e048d97185c30c8e868d93009477c46bf8f561ed443e85a990ce47e229ec53d092a16a22ddc2e9166d01460288156836316ec0d840ed80ee03b224cc04b0932044235ec0731b1218140da91888a7714ec28c46bb858247ca35cc61f0dba1a0c26189da8d430e745ed8cf48d3f18746c9469d88ba097c84e46998c1618243a7468d994e1004217809c8d03058400590910a5e41f48a185410cf7119404e467989ae142425c41618c36058233bc65902dd19b643a81be8cd300e43b8465ba1a6206210ac2150f7d19661748ba08c9b008431b464380423dfa320c42d0dfd0c3e14e80e3a29e038c40b82b71679065618781948c7b132c844463b853a3c846c64639837e0bcc420463780061ec44088c6a8c6b3c5c9008fd28c6715ac04e4417999a0eca10bc1330249071630e8f5682c3085c0e2841702c23e321b5d07b21c508660e6834a842f105c0b081e582263c5a0e2c417038a185c20b81611f9a079415d82b70c32105c0b08fd1082e0584304829f1fa6038c1198cd105e60fdc0fb806b00de0bb47ea8ebb1f920994302857d0d2e00e459742159032421c8b841e583ca105c0b08617250a3f320f2c417038b18740b08f56837f01bc3ab417d8c924ccc321417b8e2e49d4383833d1ae905e6151810d842e084c04d40dd8f1e1abc3c840c38a820ab2051c1bf0382280c4f38179014607044f381c512be06fc50180c306ca0c6c18f8a1b148e03749318d95021a291451e84950cb628ec340817d14860ff40f240c3838a257c0e089e7014603740618a2d02f628dc10d93211435030e98a80c281bb07044f381c512be06fc501892d013e0862051c1c512be07044f380dd1436028c0df8a0306360a1c3af87e10c4608540db809a842b08541b540dd838a257c0df8a0301ba28b40bd821b146d05ee0df8a03038205ec4f3460584c6161c1e44601858e057a2ccc2f30ea616521efc7170c323444324849707bd0fe603783f8873b019c1ce44698b3211a2102c609040917ce0358bb08083008c020405b8226016a041c5ef01051786033877c8633193c18c45df8c32460229fc4cb0a7d17760378f6e8377045c0dd45d780d2214a139c33304e5175630e920a8a6f0d8c7c2448586f614da062c485018903f635980fc8ba701ac8b04159822605620aec62102b9171e03782248a5f006c87544e3802a2d22222c6192545040608b8100878715042f943c18b3249221dbc5d326050c6635592208607187491342df8e2e1aa430c86d506324a8a168c7070b961c12151c2a90ed604ea13fc06f213d) (ReplayFast.packedGroup 6 0x3e2c7bd89370ff63bfc15b8bb720fe438a1b5c3d5097108a641682f304520dac3d747df80ce1f7a49cc6250bfa0f5438e85b286a706d40ba803706a6119428b4353836a016c041835302ad24de16387fa926b38f4499c067046e47d2493c067124d24c608b8579090524be2a78cd4925b0adc976492b8c5a24a63178f888a5711942954927a12e2742204c007001615bc20449259ba20d3c75441bb837624821b8c01b06e1109632880790cf610941ff49218cf60ff2077c01b01de441a21dc01b00e610ec94b435f86be0a5a48fd1c307d101a6034890e9237491417d4919880a105248bd0bf076e1d2248ac231121123c603b8a4d11e11cce12f87329227008498246dd90661b72488c259165109e6037832b08ba097c7b88278921f08c48b244438466110c5ea8edc921b1c3c20d886721052426612817290ff45dc43f49078462089a138c02704e24c1c0018883105a1f244634903a16e0a5a37ac6f520c617920c6c4c9031914d682685351d1d23fe033913a816f037c05b4495892a112a47cc06f0cc509de115827683b71acc8f4857b242a193c92c876503b5237e08b91e90af648540cc85a124b1211e03388de818f031c423867c91e30b240db819a854b134c15248ed80de019c73b48eb8bb60d82474cd310f8523968d8840f20cd20c68f4857b106121d691c884310e92386358861485fb0bf432248df8462306c15b8bac91b70bcc97d48d99fb618ac7ef48d7a5b63d4246ac1eb259e07b23ddc40d0f75233e985906a919b0a6c7a848c78bca10444e880cd20a91eee57a83868f3b00843dd459397521e72185c30b0b251d76314875c8d7b044c35e459b8342166a05ac01b016921de1bf887682bb10ac0ae456f8c4215ba25dc4d709751a36328868c891b15e424640d98026036204ac429012919e6358867882a7193c0a941238952048a460c61d1539070e0b092d48147070c05145b9804616e20c4c619031122ee0358cfa91730aec0138306915f4c148b6436b84b241c41b548aba252210a454c2bb0ee5229e0378f7e914b045c2b392868b3701cc2cd819891371a8472540b5887a02d244bc57b10d64852448cf1f17aa38ca447ce4317ee3762446c07710811f567a38f430faa3d22445c22b05da2132440cf9f022a3c1a412c3b9104921e65248dd71a2121de2cf84c91f6921ce5ea886a90db01a442c486b8bf616841f9485b880a212a140c1b50501214e42981d88b3b01dc2ba81b9032513962ce84e48e8b473c0cc41db8e8a076c3a648598f6a220c207919b2361164614f8590896717c421e83d10965214e0498818823f153c08f409390ca421c049485183523c52049cbff09460e2c1c485ab0b0a149c23e8092909b324c8ce86e8900f0de440344d199da33c47dd8f951f82102e26384d085a7102c169484b9b3241841c5484186f24252418cc9303b6126a144c64f0d561d84144482589861d2a410d0130d7e3f3a40fc5430e0520762078eb0897318841cd42b18c5e3eba095c6b30aee194c005800702c21e8420182b1085212e409590e89037186c1ea852e9017202c240480d85b2202e0b08d429013052405585fa823b006c08e852e900f044c84a420984123052340c3dd21f5172e79f88351e8102d60e680b4884718bc7cc42b18d66108c2ce842b0aee172c00582b08b9715dc2418b2308fe172c60a441d885a10743404805803610b483e8d370c3604741cf4803810e0e6a400c4c3099602b47e847ff802e1022104c79106b20cdc5dd41678412147c0b347fda0c64b42110c02504411fee3548717240d1fe601290fc8fef34c442c47e385e61f8a152c2a51ea11fd611881d88fe70ec485047ed84c645d23f2c3bf0649193614f864c8fc7008c3ec47e1a4ae45b23eec06f23d90a4e14e82928fb70bcc3ecc06f1e06484491c47d7a4ae31ba3e1c06f17d504160828bea8d930a7c3648c6e85270bcc3e182b7052620ec41f881120a61f3e0eb8bdb037d1f0e0fa81f703f209640eb908f037d1e7e15d802722011dd644092d08e33008c88046e785e623da25dc6b10cf21c6425d46cd86c61dd48a545ad898e1b9a268d1b310ca1f0a266c233011d11de20687c310ca418c8d983870f3e41ac26684d108ee16b4853408f881a023c26186cd22621d443e2c29b02751db6014876c81e716b407947c380de07423e0c06f0d7d1efe0ad81f922491eee179806b21f9061e0c3888e85470a742648bbe82f30a8c0bc809b0d4a3442167c3bf059d1eb61df83888f47189c271820709e60f7a3cec2070c8a327c54540db8c32344432482bd07b6036c16f444585be0aac222479b8542134c045444786f64c9a1e6c1f324323442158c6b30896111c26e84d50ca60ac460a420989120f3206cc10904120162029c0d90f86014a3ccd1731dc51e3614e878985e6493205fc5c1017d17162e2870a8f0f1c1496587068113170404447838bda05d21b3c36703351e061ae836505f51dfe18682fa8efb019c11891f48ef730e40cd4777987244823b9c2311759173e2e787888ee308cc1188e488edf115c13f42b38d6212fc15985448edb01b422c83308633126c2e783188ed701bc11447698c4a137c848475b8eb648da10fc6b1043e15b425f475f866e1e3a246c117189648da18ec48d092e0e5a0aec6210ca2057466a831d0cfd034624580d08cf7)))) (q (q (ReplayFast.packedGroup 6 0x6c42a782b715d223ec87140898086022425c85598d86008c02e8dce897302240898161000e010c7b684b90a5642442978f4f1ec61b0c261853b05e6493c7b58b5f0f1e1c0c385870d056e438c4219087094a153c6148d8b03963da42cb890289731024197408980ee010c5ea8089097200047b685139e9e3d8c7b4859705e6132c8cf9089125e13aa25ccf6d086e153c7a78f631ed2165c179863c8113223403b80430a26157c66a85590856021c6e7856908c619ec25c8023011215240ac8ef68abf010c7b68bd5111a157c2b98f4f1b9e38dc27582f30046276477b82b7126e06c22afcf6d0c4a2f54446837900023d3c6e784eb05e6008c8cf8ef7053617ec43586dc8a2718945ea8f6d086e153c7a78e37065e0bcc04388f700ce1eba21bcbd500ee3354197cf4f05e63d944998e36835715e4694416d82da0182017c6b10036045c01784d5035615142b8874f057310dc19741ab8a1e0ae40d54445822e15e415943fb8bda17242e88036873f0f54198c71b02f90c762ac886f02ba0c74237432980ca221a192c5c10afe17d428b413fa2ae24e435a40438086045c021813f0c5a3d6c0428f7a8603040c003821107ee1cba165c3f70889010e316813f064a010c1988ea91eb600a41658f7306fa0ca42dd8300866324a41be83290b763d6c2408f7306fa0c04015839f1dfd0c06359830083b720c40ed43299eb6374401283291d5201ac1658f7308b209a63da8268859703f416c84c31c7a38a41654329804a1acc2408f7300de0c0635f82cb83be3e02134c8711106219c1fd40438c5a3e2c09f8f5504d23aa402181f180d604d617991ec80873d6c6e883bf0c5e3e24035802905e61fc43d4923910861f1c12c90e31b120adc77f81f103f21c540218135019a0cc2134c62d1f163d541798269000200948f68dd084d302f43168f8b1eaa04fc19285131ee6330c663806f05e63c0c3d89239065220b44218227052e09a41658301173e20dc13045139eb60df449486b10a26019c2dd8e3d1ba215e41df854508da12fc277850903ba130c07b844d1961144e49485131dfe495c114451386fa013483c439f809a05221abc37d20f20e7c2af404d8a260b1c947804d093d0cfe2898d89251e180419f83568b07103c425413d86fa29342fd8311027a0bea247c579097e130429c851f0b92123a248c579020201e445287170cf602741fe849102f9056e1be889681af3d6406b404d809a056a2afc07906fa15e40da81af10d61d6a199c1b500e229342fd8311013e0bec19980e6873f0df42bc839f18c1127e3588513093d0f9e23681dc873f20240d1848d01ee142c33d4325827e0c943168f7b0abe3bfc2c18f551eb601bc01587b50f62225444183e7105a131c5908f811f0e09641cf4583864a18b409f8f7b0abe160a2ddc06b00ce3aa45fb8e3c8b073bfc7ad8f730dca38f426480671129157e19291f1125514ce89682e11642084463886490c96041c30b9218898b1a5c072844e82ff10148684165858e362494784c502fe01340b281b504cd1316163928f009a055a227c07b0dfe15f40d7435781a60d82192c13f0c5a3d6c7bd8dd1004a0efc1ab806f089e3bfc192834707c604b2227cdd1077e00947aa806f0f561ed4829887d10ce0f9c3178b471f023e247c3839f04b236221cfc1bf0ed6171c4458f8a86af04fc3168f5b1ba23dec1ab927d1dfd0d5e3168f730c5a04fc7ad8dd1077e0e7c226862f1f120b1c8c5844f00d63aa40da8356889f00943d483310f8e13bc1a2439f8c5a3d546e880250d2e3e2c179862f1f120b1c6c4928f04b248e40358ea9036a1a4c53181570a1a16ea1a2c2c70f7e4a3a0d8c1b523ae298a09fc13f022e0174316813f1ba200944248f7303624454754845900de1ed444191270c5e427c2028f890a9e1ac430d84bf0a8a11b41cf82b987a211fa0d8c62d027e3d540d88eff1ba200944248f7300de0de400d87af1c7a058c31787db1f12186c7c590c107ee0ae490a8f8104a233ac0f0855f046e286a15cc4dd0d5a120c90a854f0dce3e2a0d8c62d027e0f3c494413f8c5a21247b9813f1ef601bc49e802516f613f401f84a309861d2c3d483b90b7104fe3168f5500ba18b44248f7312823dec77f84fd1ba20094037813f164a3e2c0d88ea90c5e3e24357884f1f0214cc71e801b09fa225419884c3238106c66e8802506fe0de45ea8e3d10ea18bc7c0929521823e2209fc4fd004a330c663845908aa113c44a87a9025a058c89d84c50b061fbc09f82b90bd20d140d849418c5a374442480251ee601bc5a28e3d0a5220b43178f891b121f6c12c8f8b13a21abc4278f80927f144c2a2493b8246147c2e68192879f1ac41638513079d24d6829887d04f11dd617987790ee9249600d909f0a9e0a06089837910d606d403b81af07e60e6c2fb9279050121d6208828e909318b47aa88491f021944215923706fe18b47aa8849252a3e041bc862f1f1243043168f5510923e042048925033e38f47c5893d05e6019c2948874924b00a40128924909324ec49a8f8b0ca6212249ac935127b01746e8493585e624ec012893d0c4a137484889349277017449d83791ba224f47c586530c5e3e2430d90ca927b00947c382f3126638f430d90910986157c2cc493b983a01747c582f30c4a374401289331c7a4244261862f1f12) (q (ReplayFast.packedGroup 6 0x4fa1e7c079079e119433d84ad25bd0f3e03c8083095a0ffa1e4c3f501ca0c421cfc02b07390e468968211164214cc17083db25890dde012839c86631824328838500f2020c3c7833107fa15a41bb43858bfa1c6c1ea85b286ef33cc04e927507a22a32198c6510c120e4419884ac86ab01e41fa831102db06dc07290ee818319443048017072212b48c189390c8e07e4060837703ad011e2b48079164208440b6869307fe0d5424c80470c2e056429e864882db19ec5b583dd02d90d5603c8693092a0ffa1a9c0a120d217f41a94329a1e203b2192d317013a1c6c32240eb805613f4849404981d601240f943118336064c188891a847b066c11e819285df0bec3bb405b864a15fc2f6805a82ff06d403b8a4d07b2064a0bac5eb0bea145c01b40db89fe4afc42892ac809f1524027817481ab008497d40459ed645ac7b24017808a010c0bf80db1d4a035400b86c51ec211740218f57242a0e6426185831c6d05fe02e80d481b70114021801701aa01740bf8f6103be3d948b58f6b07ee2c84131912d0422045c2bd91e900ee051c23686fd0a12036c46f417f86fa120432981612196238a06ac043008a005c6e780d51eae05fc75291850d6601ac4db87ab022e414c2e981df1eca13ac2d482d91ec105fe022804301aa3d5c0bf8016830704541e7417f83be3d944058f6100de1acc8b58f6b022e373c1e786bf00463bda06ac0431b9e005c0bf8ea5230a01ac4db87a90f56220c3e8905301aa174a0bfc0450086005c0ef8f650c3605fc7b0916b1ed60fdc01780450086005c0ef825109d6045c0228043002e077c7b28f611c6e104430d8dcf0d660f3c0c18ef70046058c4938875143e1a442b28685073e12c4514417f8902194c20e812a808b010c00b804506520d547b18f571e9e010c03784c905de3a9422e8f1b1eca0844590912d23da185c19c82ed04ce0e14352827d02fd0bbe037804304222c8489691ed04ca098c15b82ed05de0f247b28385080a103c71b80130206176c1e6c0590cb2026a1c2c2b70992010c1c288291ed10e1632786ab0ec2324c8d3854f14920ee41c243c9899232bc655872122d642642068f1b1ed621844338a5b180a114422d8689251e22cc42285511dee198486a84f516a90d567b18f571ec202143728e3709920d5475283f31eca185c5de88e286ab0214372832f898a2c82194c05d008909be1508f50827b03940d74045802e010c7b180450086373c8c28ea500d626dc3d887a9110620b43e885d301aa3d5c04280ef1ec205ac13c80731c6d03be03d865321ca3b7a06ac22b04be04d47b0845d238e0ca406a840501de38da09ac57d00f61bfc66a842d09d501160218f4f002e010c7b18dcf00ee01147ab8085099204d40508ef702c604f40378f61177a1b643f58edb096d04f601184c91ea20a6c1a1813b183a1d847b091d11ec902860da82c70c02491c1aa404580863d8c6e783790142001c0b086c30046058c09e8f6100de1ea48df91870f8e3dac3f390c1008a3da42658eda808b06241dc83d1008a07e41e6413d82c20de432990cb083a3dac71b8067237d02861bc80431ec6373c5ea8e3700ce028477b8023237e3dac357884f1eca249c12c81f70c36432c15b913b220213bc14d8f75068502865ea81b501420bdc09a928f058e2cb41e441358086238a050c1b5089e01dc0c8819b188e42fc2ba836301420b1c1aa860081430c6c1ac80431ec23dac0d8879122d614dc7b2864f0cfa1a0c391849308ce1a4a00bc0a10086005c7528f6d03e23d3a00bc0170142010c7a78f6d06fa045c5fb8e3700ce04d2050c017008609bc7a78f6d1b9e0cbc08b9115003e10dc7b087e31dee013409e8f6b0a9e028221bc017022e010c7a78f6d0af234a47b2862b1ed61ac42a2846d097e142426184911ed2165c2cc426f8086005c7a78f6d1b9e09bc197cea5230a236a137c1171b9e3d3c7b68bd51c6e019c21b8f610906153c1378f6b079e0cba137c2f3014209bc77b4483822e2f5471b80671e9e3db4179813d09063bdc2cb87f6886f045c1ab85791dee008c21b43f39c5218ac0138f6b23e23bda199c4c316a10c1601083288113170c2bf4017808602241828f4f1eda3d8c2ad82f307f21a7426184c909963a947ab8f6900ee005c403862507463bdc20289bd20d621fc7b540a185e601bc05043058112010c7a780431ec63db41fc84cb1ed2373c182832f8fc63bda182c0431eda0bcc7b1855b0d3a3a9403789371ed602863ba8305105d022604480431e9e3db475282f300d6097c46d8b9d00420adc8968dce811302240218f6100863db41bd8f4f1ec63d5c04282f301422fdc71b806723d902860218f571ec602141848f6d1e9e0bcc264837b003e02843288d290a9e2ffc8448893068623d430f87b915d23daa050c0431eae3d8c0428309003e373c7b68f4f05e613241bd832f0a9e0ccc77b8163249e3dac5af83f702de02842318b3508ca12e41e6828d07e512e60f0859709d228fa1f9cd130a7649d2050c085099201dc85483fd0c1e101421380a101563014074819909de06e43af87030e3608b2197c62b21122c747b5829b06861d4409d408980863d8402180890c1e3db41f984090ab2107419743f39e9e0bcc7b1837900ee22345ea8dcf1c6e019c28986a91ed646fc77b81b5248e0d4c2fa85ed07e6) (ReplayFast.packedGroup 6 0x50c89181a90a9e08f2194c1711e31036e18880db05fb37f479c927d1fc1022604482fd0ab601bc096832906c715343b78f0e865301bc17987db174600941188d9c85fb0bf47848ddb1c8a13f447f42fda1c620f442187ef02ea019c6d181a51c5905d63d89257004a370a044c3110112036e0378307265502261888dfd1cf23ce40b1806709fa44e202dc0470112099412c804300ee016c28e81751082084489682b705920d8c32c82fb00b20ca406d83690ab60ac202cc1030026016206dc2fd1fc23fec791806f0056036a0bac25902ea0dac1e083c90a9a0ac42ad806f07b309fc09684571e1d0f261e4855b00de0f3e96c87db025a0fb21e4c62f02e23f7a1e0c2fd07823fec7cd82bb1e450dae33b8bd506d60f2417983cf07b20ddc96c87db07db115c1eec0251b8d0f6601582bb11da48e21bbcdc306ee38b21e7cb9d00de23b403384fb1b4638b40b18a4a87930c441ce83978c5a3a42188c025005637320bac259056e0e5c1e0831102ea156c46c43c185fa3f847fd8de925fa3c8a1cbcbd506d60da41c2c62f1ba90dae2a6839d25650da61798b9d0c5e23b2198c62d1e95016e04482590fda01dc0da918b00b6210489682b7047a153c194c175062305c4158806f256d0bf60b88fc682eb05d421182f322462e7427d806f1fbd05d67f08ffb1fee115c03784fb15f5016e0da805b03621e0c0ab40898fda07dc8c78b2100b60ca482b9279011223c202dc077036a05d402d823c85cf11342388328847334c478341ef804a377a0d2c4fd25d9062e033890682db45cc809415d8c5a04fa08dd00f0c56402a00bc0171ecd041e316836881d718bc7a440a385fa191a043c02b0d41015e01286a080970594050404980f20c440b68402808f012402b8b5f07ee011c7b38fa3203e0bcc8b99013088e028c80d85e11ccd011e02b83f716be012403c804b0ca2185c22380a3008e08e40838cd510de10ac0ae83cf0a9e1e3c39183d50e36046c324812303f21c2415b81ef01ce06a40438f0f01d63eca043cf770085012e021805700920dec043813f00962fdc050818b016e05c614e91591bb902de7fb91731fd5012e0248309008604fc043805707ee007c11c8b21042244b48f889c1123a182430282b700c20bbc35386470772012c0b880b71e1e3e5443b885482e301e41e440b780f203a40dc809d0ad206941fe8199080a0bb414c8843107e219482983871cb21f7c7f5408780ae2234050861b17aa2d7c024830900f2010c05b83850c1e0cc433d83f5166a4984188870b01ca0adc0f981f91eee153444d405780920c2403c805720163d9c7d1901f05e645cc14e82972026211432886170b4e1ad40438efd1f9d015e024830906f6015c32886170b4e1ad4043823917ee4894219846502e20b9c1b4c62f20790b9e3178ff51c1a49f47a44171a31606c4161817084730c240238107003d021e3288bd5111a10ac1e7808706d5062e7878ddf24fa3e5202bc0490086015c0b7c62f1f8504fe7d9903722e640fa02bc62f00ad02de09f83ce80af41148b9904e809308e45af805707ee0124051c07906f6194491284331a52185c22381cd0d060f0423481a1016e0642024c62d04722d7c1bd805717ee02845ea80170182028c024854f0ae61e3c192859702de3ea47d084751f4905be8ac926d06a9028e00b80c107ee05bc5af86e108c62cd40c584e903c2165c0518dd91e0e3e3443b81630971028e05191591132219c1aa84c9094612941c5838916fa149c2d5858508fa1e5434a82e7169a03948f743559faa43fc7e643258596479c93a418b8596062c2ef40e189860b2a024cb5f00f20c2420183fd0c12183c0558427086201240c9826303720c943c781ef01c108e602b8bd5002e18b41a782391a52153c1aa862b201d0d563158fa7204a0d4e179898e869f18ac7e9428d8c5a08e6315820b9f4e40948b9901682e3073430b86830cfe169c35285030d69015e02b862d002e0c2403c837b008e041c00f83cf22ae186c1ea813f072e3354215854f0736130c26f85430246165c35a815d0bfe1b845af8723166a07e438482b703de039c0d492511f3e398c0b98368808f01e418481b5062205c41a7891d008d05c68c58309003e02841a983cf22ae186c1f683d5027e200c35a40c19f3e40448b9900880af18b432884eb04a2182400b8309017a0304016834f123a0e445908211225a099402b820b05de018416481710d4e2704323864509d2165c0f0804b0f261bec3348b17143626a45868b1516222c2c3ca85b50a620dbc243858b0471082e89682b723e218ac64b8fa6818318b432884eb04a2182403c8309003e0f64060846508c60fd41aa831116be0e14072878f0a3207cc93a828d0b2e078458b8b110d1e2bda060c01f01822d7c19840c18106007c32880790652096413283dd0ca213ac060881520a618ac4e88e6a8183005c10586510c1e18240ea81d9018207e42cb83fd03ea15a436682c887bb18ac80b43d980f206d48c5831107ea0d4a083c079020e185c17783d908ca19ec2b4868c87b301e439e84030ae61092177cb2104ca44b410883dd0a66192438d82c8820f08448968061164209941a780792432041c072831105de15a41b1867b0d020b22083c73d08960ffa030c5fd07b6041c91a806086d3172c7008fb5053a0da209fc61b070a))) (q (ReplayFast.packedGroup 6 0x210c2619063123d072e1798161000e002c7929173053a3ffc7af82971cc2210c21e87e90746130c5a881271bd6067462b40b9816e014c02d804701721cac27e802b14f201bc2ad911e8173014c05c82f303960a7414b88430c5e421c5db92a7098618b481882cb206502e6029804705e602e40e5c06f030b156c14e82971086418c84387b10fe60faa05cc62d251902de029805b008e02dc7d4900700de058400388ef053a243c736830f203210f41d184c31ea237dc1a5822b22c902de029805b008e4cac05b802b0c5a229c81a40b782260cc2058c02b0d420e5a029c05300b6011c18080b1010a0f04089808502c2003c17980b71e2e45cc14e8fcd052e34a432888430a9e421c4de83b31fa61ee47e840b785e6003c003800b016e34a42198185139202e205bc0850c5a02da058c0530162011a0cac62d1f7502c60b0852f2122150421680070ade002c29580b12582139c05c80b30bee15a4143822d049e037c0ca40b18a56058429790910a82002c27081cb0cf602c42304301808e02141d887a5008e014c003856f00b60c0480c8233203e058420e860f0a5e044c295853b0c56325c81282b716be3ec2180c04702c2014c29783b9000e15bc02d81130c5e0f3c3168f4b208e0c048a784fd1c1e0f662dc8812879f0a348274053808e016c04283cf00a60ffc42383c080a70f641e7804700b6001c2b7805307e6390c8b98e6487e718b41fc405380a60fd404388471f45014e033862d00ba014a1e7c3cf00b50fb6033890e879f0f3c1cb8e6c879f019c11883ed0c5a0f3a1f6c23100ce45947d443d9808e0f6402d808507da0fcc1ffd0771ca10fce04283f3108e3e621f9c113010a18ac7ca88a91e3d0fb6023800b07da0f6402d80070ade09441f9828d07f3392c8b98e8487e70fcc10580871e2645cc97543f38462044c28e83f316821de41fa862f11523e8a1fac1131e1e45cc7a143f389f613fc36d917304ad0fb62e792030f150f66023811300b602141ec8f9b1faa397c7fd8f23053a019c015910887b3001c2b7860b00ce08c414683cfa2ca3f121e6d27120210f2e350860a80a708c442386a11836014c6ec418b85e6062a1e4c4c303190f067ca862d1f190ec67ea83a78c5a3fda1cfce670c5639aa1b5c02306d337c43158df486c718bc3168e8e869f0d3c7e74361a53e3e7a194c10702350c460218f628433106c033918c826704cc316931881cf08640da80e6843307dc877833b01cd085e1b083cc837f07dc8c7905711e1042e7e48fd51e2e1f8c6f240ed831a048c93a40e780ee03b4073810b03e506365af87ed07ee0b7c04d413382de3e8a02dc043002d012e011816312a1011e023805b00963d8c8088ffd05263e7a090c29d1111014e16380231e0d012e023805b037e005c025805303ee07d412c81f9024201bc10b855b082e04cc194818d1f4a0a8c681418d853a18e2099c18d073a175c099882d053a421c2538f06842f01bc0fa81f903ee09647d48f31053a04cc7368bd51faa132458c8c1b1ea21014115834b1bed04ce118930d0bad0486803836b1f39014e5af82b705820c4403782170ab60634194836317aa014c2648bff074e296c44c9085080a21148c387b31bb208647d040538ab63e347e7829d22e60bcc3ed87b317320fe4421883f0266132c3f488f50242014c39643639cce390c1fc87e3099236844468e5086533c1c7958e2b07f22f542648f16831b156c03782310ee614fc7838fa505463764446818d1f190a8e8c3908501c2443a10bcfa91e620a743d991011086008c3f48df7111a3f54264821705450c468038d271f3a3c9414e87b3108620ec3f48865210e20443b98e6117aa3f2426482a303b20e2c1c4812709ea11f468385ab17fd06fe02d81bf02350b9e7358bd51fa506fe023805b002e0c4498d829d05e60a5c421883f20c6414c27c806f0ab606fc1f5825905cd0c4602d9310860f18ac81242fd804a383211ec62f1ba505d63178dca80b7010c023805b02ea0bf40bf8307005608f4037903f1f72115c14e828f0e264164202926b1d050c1e3168f3c85fb05d402d80471b8a05fc938823d8fb64a7a10ac2311eb905fe316902882eb016c023804b020d014614e910c80972d7c03b81b501420b1c947804b0c020d84028851501d2119c93c84890afe48bc0bf4143805604b43da855b113218b45db84c91fed03ae3168f36811318b4075405b80b60fdc023804300ee02244208b21042244b48f88259056e036c08f806f02864cac2ad812d256e3c120a1c06f047a0cc40158306823f047c784839f1c89047e194839f06d1036e081801324ed022602d8047008602840ba8259023e01bc04480db0a9a4cac2ad83d881b70adc0fa81f900de036c037831124720a4482e40db8ab60f3a044c06f01122f5406d855b06c5047e0ba82590142047c15b81f503f2085417e814306d70bcc31d436982e2394a10ac1f503f22f543fd8377005613f41ce82151ce9047e05087ed16be0fdc04d807701122f540d080db023e050e7848ddb24fa3e3a08fd0e3065220f401584fd0fde448c08f814282eb02843f683f700ee07dc0f982b703f202245ea80db02ea156c0378363825a0d8c11ec55b21c61f6c5cc884307621ff20bac2b702ea3c246ed8f8f09fa0efc1e54175856e438c41e88430fde05d4000832909fa) (q (ReplayFast.packedGroup 6 0x7bc44d405780863d3a022ca791f3900ee022803b00a6011c02b80e7002e04fc0c7c6af00de2d7c32787ed0c2e0fdc0a3809b0ece1d342a78597182245641158883119d04fe5af87ed07ee051c0c9809a81cf011c01d804500a6015c00b86570e4201bc0c780e7069e04fc315901b053e131c8ac889911ba44cc473413f9a8a408414f811f898e456444c886711ba239c2528b470716155407dc52705a5039e1bf8bd50b2e304411885a305cd015e3908f611a4e348c27c86af109e3f2402b9003053e131c8ac809311322374421841280af193c0568761023d011601d8053008e1c8402280e700ae01bc00b80fb027d052614f8c10827f005c0378b5f00ee1fb41fb809b028e35747e69015053e245426391591cca22640d083a1094903ee5ea84eb01db165c60840579ec2349c6918fff200608cc14f80571f92131c42940e7802e02745af80770fda0fdc38b8619031a026c0a386d10ec60c5c08f81990e7e0c9204ec88d00ee028431280fb16be1fb41fb87170136051c368831703321cfc076405797aa0fb4730404580a600ec02b84f900de011404e80e7027e405c8108beb081a131c8db4057808e014c01d86ab09f201bc0228619013a039c02b912d23da0e4417688f10a9e048202bc06f008e015c09f90171e5e23a46fa413fa3fa4c72073cfcd22d63f4a02bc7ed00ee06d48c581cb074a015c0a3809b029221740c8831f0c221d1a04ec04517aa223427580e704b2171c413882b102241c414e8350807700ec023809d036204fa081c91d042e01dc0b281b5020600440c881ff217e169210bc2f7028e161c56541b18d5e213c5af87ed07ee01840a3809b014206c2091c54f015a1c5c09d84c302460a6c2528b9b0cdd06c6357864f0ece1d342a7806f032618b40d8812d0b5a3c7a0d8ce0b04423d1a0c9c6af0c9e1d9c3a6854f015a04ec2618315094a42d4426409d827e00ec0218053008e064c0378077036202743098011042e47b45fb82ed041a153c317862d0a6a3fd210bc24d03971fb403b81b523160e940a3809b0322068400f409d80de185c86381cb049a0bbc896821123da469417686490bf2085c1ed86730ce21d9404e834b217e1672126c62d0c5e02248268ff524fe383210bc64f02ee09343a381f704ca1e420e5c7ed0c9e462c1d28057028e026c42e858e8363185c0378bd5111a213c0738259036224541b141b1911a01bc0d882ed0e8248e41408dc88363193c106854f0aea1cdc096928b111a01dc0da8c4703220c6c341843508ce41a20c9c047031f1d84355864f0fda063c0fb81f504ca083c0a38eb71925063e3b0861f0d56452c0a38176827f00ec0e5804300a604fa030c91d16be1abc327861707ee084489691f1028e026c177876700c21d341268632827f011c357884f0c5a05c47ed411f89861fb41fb813b028e0a6c8f191590a9e4542081c91d00ee06d481783a5064d015e0da813f149900ee0298043008e00ec5af807700ae223448e811f0206004c10b82f70342176c0cc856b241a110208fc057023e2234316806f1aba4adc7f5411f911a2c848f88259023d015e02b807d00ee2d7c3f683f7028e026c35e81a10332153c0c7806f0c5a04b44488dc71e860efc23c418f8fda0fdc0a386bd17aa18b46fd8fdb1e6e49fc5e18185879240c202bc0591aba18b474280571c0501663168dfb00ae39ca01dc0530086011c01d8b2104ca0844896805d0fda01dc0c281030026483402c8217245e196417b84410ad623c20c2c05d0c5e18b47479045121a3fd201dc0530086064c12c8185056e063c3f6804703ea083c0a3820d0a9e15d40d8824f007608f2127c24f0c5e0ddc476812c830b014c021819304b2072c0378b9d05da093c0c2403b8c5e18b47fa8e8f00763832151c62d1e85093e0378077008e0de45ea861b002208342a7812d049e35747a290451c0e115c0128924849f01bc8fe84fb15f6447c22b80251c05083603b8199122e44820e5c0530479064e073818f97aa08f403781858c5e18b47fa90451c1a10341a3415d88360e2c2638c1d1f49050e16b90ca82170a7c8ac90e480a70c2403c804700a615f434b86ff015606640c980e5231e1fb40a3405380a6042c023413fa48e051a085c309065e007a05bc2f70fda0fdc04d4053808e194c02986af22ad014e023807910822f5426280e6808f014c1888047016e01bc0bf8ffc816f042c1e640b59a6237b2023c05306c2011c02980b5062202dc0858067000e002c179832916be050c31687ed07ee04fc73e809b039a10cc5bc41439f960304731829d088e34a480684e903c2063c2de410b86c202e61798f4c816f014c1e640b580a60d840238053022602dc05c83cd00160ca45af810b1e4e03047fe82f30fc601bc14e8f5f1bda36f47318103041a02d2085c17f0c5a017485287e31bfd02e605b804700a6001c2b7815d018102de188805380a6011c04280b70172050c7c680851f9201bc7ea855b025e044c14e919f052e3d7c11588431ca2418c08582cd20d5050e0238085257a011c0e5806f02860bcc0c241438226050c19841cb810a107a05cc0b7008e02140218f56816f02e405b805300b6011c0e58f9d1f461b6c037862b1f4e093c143c05d1bb1093e151918702c63e942cb87e7099604920e5c11305e6072c037855b053a058400382972112) (ReplayFast.packedGroup 6 0x1d0c421862d0fd2380c5a88579237104a642383f28237010c000811b025208cc0b3803a832315e4452867908da19ec0ee83fc82cf1ac41d3862d1c1e0efc14e857923720e4a094c62d208d046e0158129008600ec5ea82510cee03a4119925300ce36ac4988163053a078450d40e98e263a2a041c043000200ec04180eb0143127c88a408380761ac45af80790106027e32882b30ac615b4212878f0bfa142440f821e810700ec184804d066245cc1514047804a18b46e340018076045c000803b008e0df45fb91e9242a15ec03b911502b6083429c851f12760bdc2f586de808f000401d91e9242a4454041804709ba072a041c53900ee147c49d85cd0b9203a404f8082800304cc08d80010142059c149901e82cf02840008293060d046e00083850c5a0bcc037862f23da0bf43ed404986fa1ab44074001800201240df40e5836a0642024c03b101600ec08b803b0ca20d5c2bc8048815719441be86ad247d011e1be91e9242a15ec0da815b0a22142c43991f68003046c0df86b7007601e400086b30ca615dc24087a10806329c08a8166800300ec08b813300760284000931f0c5e011a000c29f061201e411990ff19a20764176881506ae15e40cc912120a606dc877825901ca08941fe800101560f2a08dc11b0479059e23281670bea082211ec8f3044318bc316904c8237046c0df880b0075046e08d81bf847a13e208dc11b007506e63178c228237045c03c86ad06ae15e40df925d0982099426b83670372147a050c043266d014e0b182511435011e3169044807f08cc333403b807e0d8401f803b02c2003c023831100a602848608bbd201235747fe40a1807e00ec188811b00a7041c0238161177a003c860862d2052357481b403f807e00ec0b0800f008e014c7d180a104423e8209fc0ad1f49028602b804701423e7403780851f1a1b6c3e18d31050d02867d18161001e194c865931880a700fc01d8053008e0584007813e80a700ec01f805700a602820c9c1931f7508e66778f0e81431cac3168fad01ce3eea029c04702c2003c32990cb1b3d00fe01d8085008e016c029803f01423f240378235810a058400781131e2e0a7411a90c11fa6200497f4235861e3f32050c161001e044c05090c1262613e4037805d06d63dfa050c09d014201bc02e818f861e3dfc0118dee81433ffc119829d229e325c4098819056e1f1c3f481f5225a07e46f58b2b104a2d4204ec65d1aba095a01fc0530076016c01f8161008e003c860809d0056229c11e409d808e058400790c1013900fe029803b00b6021401f862d1fd635747ed403f80a600ec02d80a1031e18b401588a709fa40c48b8805d007e37ea0c7c62d251a044c0c4c06f061e0a8a050c0530076016c02386b70142063c316802b03124b8c7bf41898c5a00ac27e88a7000e01740c4914f1bf60ee41ec418f81421b84316800f251a044c037830f0fa9028604e862f0c5a08f40739044813b044c0444053807602140b0800f008e194c8658053013a10241a7409d8076014c0b0800f008e194c8658085069e00ec0298161001e011c32990cb00b6107412884eb012e0274094851d0b2e07845f38c11161a1bc40338e6a813b044c9894053808e016c0b0800f0ca6432c042805300d318b43178ff480a70584007865321961074316862f1d1e021c660403b8076014c1b04061815a1ba4261885a80a700ec188809d00a601840508fcb1ffa34ac69780470e4201a4806847720123ff40c78046828f0b1c947863f0e0e0b44286823480d300ec04e8053062201840508fcb00d2398c7fe806f008e1334804864f0c3e02b43b0810309861a0c202838b10ce1f148ac406980d23ff2050cffd00de011c3578bd5109e13ac80487c318360b1c7938d3100ba37b204ec06100760c44029809d0142051a08cc70f081e208a081c22b0486092c2c38c1a814301bc05081030c5a046411c87d71e7908e66c4928f04b207e40eb881520a61dac17683f70d79040e037862d1cfa245481d40a180de028402380ad0206130c93981b1259218b479e802b0b6e09320d8c70f1039051e029803b02fd040e081804681cf01bc92b87c28143011c39080a102fe18b46b68d69206e3f9423b903a814305fc3169037099a3f9204ec05300760c440308bd5017a011c357884f0886459c737806718360b1c799802b0e25018601d811b0076041a022c4570bc900ee04e803b008e01140738fa300de06c47d2823926362d7c3578f8d098e193c3f683f700c2026c0a38dd90ece02843a68f070a9e008c832424d96be193c3f6861707ee026c0e687670d0508e61bc86210443430498c41b1808a00ec073809d008e4c6c03781031e0e02b4261876100c204ec4668dd881cf00ec022809d0362039c037862d03ff3e540f7c5ad1f8106c601d809d008e0de4310813fa182367a073c0e700de4adc95e410382060282073c0470d56213a022c03b00a6011204ec03b00a6011c390804500ae02740738fa11f4a47f47d38cdb19be04fc2058f8c827f01bc4468dd9014208e43e140e7808e1c84073862d09a1039e5ea862d1f7644fc09f889a813b00ec02b804700a601140738fa123fa3e9c04e84cd1f19039e01d805700a6039a0c9c7b10f8504fe44680250a9a02846f140e7808a039c3168f951f7644fc119808f1f85039e5ea888d0c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x10f425983d525821e9a085c29f13b9036e03580db200503be144824304cd02de08782b5016d03b6860883081cf02b426187610c9e30448ac83b50456220c43382b7109a11cc35c40df846601ac3e18c1b22524c1c6fa82c71b81024e11980ec801b00340738e6300d6077c14e84a118210036035800b0126037c35580e71cc2394430c80ef1cca193c056876125ee130c006810b1b4244b48f682b705da0ed414d813b02ed042e0358021225226dc3d5882d11061f4c13c8e6681df45ac2668e6a81cf01ac48740df80d6037c7348e51053e131c608823309d6081432780e71b4244b48ac82b711ba0c841da40e780d6193206fc06b046203b2049c00b01261aac1bc806b01be399c02e90c71b421284894882d0ba5037e355837900ba431c118806b0d42306c013802101be37ac08d8dee81bf40048098f2b22d60b1c80e409380d6024c734805d013f19346d0409380d608c402e814900bf37cc399901a8017194c0058ea500be058404980e71a86037a049c37b0ca6017c0b090cb1da63864033823101263b2c08a91691d35024e02f849d01be10241878ecc80bf027c329805f1c320b6403a8ecb0c82042c75d405f853e08c40ec88190f9a164403382ed0afa1bfc03d84050e89002e00b837b0ca6017c0b090f906f6194c02f81612196001c005806b0126039c0778d431f96043c806900f0c9a1e7c8ac8ded1e4e219c8968a991ae24aaa077c085069d024e1bd865300be0584865809301de04a46a1912d201a398c15b817281df01ac0428fd11fa60a7c3cf81e48127017c035812b0126403448a8e6281270174049405f80be30743298f6901de0b6403a86e51ec6373c01081191eae049e4db90e482330dc4077c0ef0d8a3d8a077c1191eae049c6e7912d056e03bc42283430529049e01089b701dd046671b805d1b9e1bfc09a812680bf307408c81310dca08448968b21056e059c0f18b23029e017a0b3c6e5201a05cc731413180d604a416c810f1e3a038c80441298252077c098412980d612840b3812900421e120b3c6c51bd904c60878ded1cc600849664119983a0462078c0f10bc504a66f98e6912321bfa093c40517f5046603580931642034c02e86e523da0bb42be86ff00f6029408c8199085e1b7a049c06b0ca6049c0498021136e04a47e7901b00f64392094c06b225220b412f862b0a4a193481082d71779024e1bd83e10e4237946058df1180e37cc263862b1bea1abc8638def01260742093c6530c3620145de8369004204a480d81271ccd04a60359129105a04d42e94127853e4b3208ec0671211046e22e86f48233194c2be86ff00f642cc0cc40e782c2002c83e842d023a1002070c0851fa1037e76580851d75035e010806d0f561f4c639845d0a9e035a06dc64d1bd502de235894901433cd4765409f983a3b42043cecf0c563b4a041c027004636c202cc6b101bd011e01d8001010e010c02386b1093a027c02c81150386020c050802b00de039a050c06f16be2ed411d8e4708ae08cc3e18c1b20c61ec41608d990a9a036c20288ea8107045403780e1016d016602c809f0086011c0508bd525650166041802b0076000404f806f010e010c02386b100fa04643d887c303be016208cc06f109e039e316819281c3495c31680b18f863eea041c03b0002020c02380b0816f3c3c22b807d0dea02dc4278f0c813f00ec043880b008e29e2043c03b022e010c04f80a1010d037e0d8870f0986220c37740a180de00ec0008083008e0df406f8bf70a9a02c43168f951bbe0a940018fc120be028206fd2b3016e00ac03786b10c5a21647ca40599f763e4c02c8e48816f3c3c78280591c4d027e01d8001008e021c021808317aa02c4015806f0c5a4c247ae811b1f81021e0238a79008e010c000803b010e02dc5af809f01c2019c06f83f31c9d037e2bc85450a1201e41b386b1097e11b40b381dd09da0ff40d180df0332166c17d40e18c5a0f947dd40b7810602c63168f0e810f0c2401d80010af201e4358846d0a8a12fc098847f08c60ff2023c03b022e011a02cc4570231011e01d8001008e010c05881df00764854261837d00b204a45fb808700de039c3168e03053a3d42043c80b242a130c2bd8b75053a01dc5af914f10321fa4093819d016e066202cc03b10162f54446808700b2039c21c40b180760004023804303be00ec90a84c30106202c1be829d016203840948bf7054601bc119850520b200946df41298076445403b857b242a47a4358801f123a085c0cc88df0b4242fc949874d0e92182437c86d681c3202c07540b18076020c5ea888d03120162050c0e10f59011e01d81170142011c02180b1005604a401d837d17ee0bcc3be862d0fb239ca094c0a100760df40238bf7008600045af809f025102c6050803b06fa011c5fb80010106010c05882f30fba211c71640b1814200ec1be804717ee0004041804316be027c8b988471c610286021803b06fa011c5fb8001010602c41984083809a4452023c0430002020c01d80a1030a1f6c0158046830b01bc01d80a10fc20cc208dc4dd0319020e041811b0056010c00081910c5a37ec7ed829d0706219c94181850f590646021808302364c3c1798bd5053a3d7c72a411b800200ec5af809f0235059e03c8190813f01e4358809e8237010c000803b023645cc17986b1053a) (ReplayFast.packedGroup 6 0x45cc7af8ecd1c3234a416e854f06a63aea006c00d001600f403a829300160034016803d00ea01b41cc890f1cd901d60f8900680c314241ef402d805a01ac05c402d807a002c006829d200e40446a78d4b005a01747ea84c922b2048444c88670aa21554251838b0712101c29390de807b002c006803d05260182032c2f31ebd018603686431bed00f68038deb004201ac3c6400d80c201941cc800d00ca02ac0328117001601840068065007a15e403a8093013e082c8b9931c813f497426b893f08da0f7c0a6820f10660684155813a8127189426e9090807b02ac01e406580c2002c03286e500ba07c480880851fa9019600680610016019414e80931a52153c04f80a706a637b4010806b0f11029e14e812f1bca01ac4558296813f40447ea8df717fe01ac8bc4093853a030401e835525ce132444c8867094a0e241c5854f0772101407b816d0bbe0a32032c01b014a067c312801b085a0e8c06084c3007a0a7408984e10a5e1da48ac889909461294277854f1852034493a820b25f24c4a01ed0191bee01ac119890a801b002c030800d035601941cc8013013e0a7c1aa82f309a600f2009c42d0af2040408b848d014e1d64614400d8016018403a80a9001a1b940098093015e10cc9128d290b86060494d80b2815f0a7c05b8354801b002c03080a900ca02bc3288d290a9e003406182f3053e18f2061c79d1bd9003603a900d1fa237cc2648021001902be005806101520194057809e816f021406040af80160a7c1aa80c1098e0bcc01ec29f20e6165442187530fd2219431d8a99024a00f46f740a9885a02843728161051642441eb83d3015211bc116409f9be6008404f40a18036206c30d81fb21220f4421d8196813f4054035809d85e644aa049c0e120190196811829f00d6019480883990af237dc694802113ba4062032c06b053e12740328fd5010a1b943268df680cb067c071901880c301940f88065108e01846d04065801639b40328c19225901960058e6d00ca37dc894882d0462174c80f408f80de386a030c02100d644a4114405780420194078400b8016018402b408180d609c2030c00b1d5e01ac0408f8d013e3e740308f9f0d66077c0498fa080c3002c75780811f1a027c7ce806b0142390c0478fa10c2e3e34757809f1d5e3e3404e849d1f3a2e3c235806102664304274894c80c301ac03081030265023e66d8cdf0e4208cc206916b1f4e023c7d284c7071621940e840a1813e3e740508fa1013a06c2050c231013e3e748b580a11f4e131c0478fa48143106c1c5870f10cd027e7d1825f013e3e7c0ef8d431f42058429280fd05b220b42618e4310ca46b204fcfa304be0dec0358085013e390c3728dd9225220b429281330dee3e8204fc37b0462174c315882d1f4e2194357815d218e3e82049c0930209027626184c7027d024e440808791763e8a040c00b1d5e0de430d8081010e3e84860931a810f01746ec82331f3a00847d185d3260a20b2040c00b00ba37647578653100a017e72180210d4100364db83948017005c005800d00be1aac764806f0c3235747668761109e3aec073829b0276021a02fc00d1da20a7c0058ec900de017c76581df01c63b3202fc00b001a3b24768829f00de318c3908ecf182218ac1198ed31d9a1abc427811f1d75003e75d801b0c420fba006c00b00d6003402f800f022e45f480588b91176024a007c6ab001e01ac11a90c700ba020202fc06b00be045c8be900d004e3d7445c82330127403c0e1900880bf017c035805d0469017e035805f022e40343268dec80bf01ac24e82350102046402f8915013d017e02f8e688103063c04e400d8016003404080930d561864057805d225a2c841cc8fcb06723ff405b90090ec2452c0e680a100c102de8b584cd201d02be03980af03be3ff46f6802100d644a43d5882d0fa621f413c900a815f030c03986ab00d602bc05b811b260a1eac41687d310fa09e441040c380d63ff46f58fff242a02dc11984c320023f242e9829d006a20b205bc01b065902be06f900881270204006800b012601cc0578013073202dc00840af801a002c040809300e602bc0ef810f201a030c6f640b788d6402c05080b704be034c4a340c3804201ac82c90fd04360bb406b900a815f01ac06f8def0c9a4052049cffd0732036a040c00d00d6024c3558619015e483410891ed05da020430880d9015a1d84649874701860ab438e864881b3020403591ed05da1844590912d0672483400986ab04ce2704084827d234e2f9488340af8126003400580d9168a01cc35b806b0e4211ac07d865725ee02b43b084c301de008489487af0f5626dc41690850fa621f443384a504f2155469c8fcf23320e241f183c7015e253a077cde51be2097c22e806101de251a07dc0fb023700846f780dfa2d6037a07dc06b260a1eac40c882d0fa621f413c90131a7234f48b582330bba089c82c81d50c62096c12e82fe81b301ac6f58021225220b4355900104be4bec2e981bf0a4a0bb41158fff19261ba40a98761028e048a049c00d012644b459083390102099c5908c1301b20bac8f886e281270034035800b01b62d1404980730e42046c14f806b0c9a45646f88c071bca2264441886711ba18ac26388e7238e0cac5a385ab01f5046e035901b1be6097c06b80211245046600d80730be2)) (q (ReplayFast.packedGroup 6 0x186c6cf802f0ee1027e3628a7880ff003404f80b1001601fc00680b300da18b40b7805702323c3c72582312571015e03680290f5e2bc484284050c36015a059c62d1f8a3eec7e087530ab611ea058c37901621884860800b001a367a058c00d001601fc057c62f00da02bc3168fbb04723f0a057c62d260e02c2050ca7900f60c7203fc00b001a00a43168fad0142226a00dc37d0c3e03b2006c00b00be006c006802500de18b403f8636813b18b4057401b80be006c005833506f6307431680af0ca20272057c7991ddd027631788351dd9019638b86ad0daa0b7c0a8405789fa2edc434876c8073187c1bd857d0d2e430418c401b80ae00e400d800b066a3a7403780650c5a3bbc6db82f30ff1019614f8c11046618b40ef8ee280af002c02b8029115d015e005806b0fe2210c40c800b0c5a422c00d9030807b186c01740398016006c01c833500de3a7401e80571b6500f619a8e9d00de16b402b829f1b5e24546088d9b046604646da40398016006c0328029013a00e4036862d00790276717817f0c5a3f6c0688dfa80cb01ac00580290036019414f92cd20b218b411986c91ce604648164065801601ac3f8801b00ca38bc31687c30232410a032ce2f08b200a413f8065013a156c4238e7e813b1a847494065805226dc441806b0f561f2c3f8882d06f218b431780650c42430482640659d1a231c8214039a60a3fa200dc00b003600e43628579013a3a7414f80651a5202bc05b80b2815f3b1c1a48ebe80cb0a7c36280af00ca02de01280ab0706219a032cdbb00ca366a057cec700ca385a04ec06b016e02e42bc8d2900d600a404e80290d8a26dc0578867015502762bc8d290d8a3fe404e8fec816f01ac05b80b98fe23fa205bc06b00521b144db87f10182219c41680b901570efc2bc81170f5a0e1c26184050eb500e600d800b007202ac05b92891d66131c0688dbb05e641cc422915c816f36e476180251dce3b8403d80b707061944861839481571bfc202865300f6030c14f80ab01ae36cc01283bf0706219c1c340d7853e131c5ee90e48157194c03d857d194e1bfc34b8daf004a4b3470b8f1d086202ac76240c38dfe1014329807b0afa329c34b8db91d860d1c0338e211e3a10c431780ab1de100e600d800b0072030c03587f1108618b483982f31fee16b481f40d1877e0a7c03a84c724fe0b3c5e7886710c613c442288b520e607f48aa40c380d600e40058029003626dc3f888671086030c06887ad0992014482040d180d61fc44218e1305e60d7a061c84300a23fe2060cda9108e384a05ccff90316396a01cc01b00f6002c329857d0d2e1bfc6538405007202e478e8431015601ac14f802920b208cc317838f23323fba05cc07b00d60a7c329802906f64b3482c8233040a432c3178e5d024e3a02055c65306f6432c8a9869880731bfc202801b001601ac01c80ab1e3a3fb41a38e04815701ac0558415068e396a055c65306f618bc0a18e108073002c119806b0052358200dc07b001600e43628013063a02ac77380b700363ba40328e1c80370d2400d8e2500ce042a05bcee521fe3bca055c039001601ec362831d002600a4055829f00d6042c07480650f3a3692055c0290d8a02e201cc0b7001602ac012807b00720c74060829f259a030c87f80a11c39030e0508e2481833b947798ee721fd00e6012807b0ca615f437f8cd5085210b42c080c1053e1644966803905da1d3431786af1c45030630d8bbd0c5e3bc205bc06b001602ac012807b0f62206405b831d01720a7c3ce92cd03b208cc0508e8a817301ac3d8884314c2014482440b780d600943d888190c5a01ec2be86ff19aa10142168415016e0a7c25581d8816f1bfc2168e8c815701ec055831d015e36e4059cdb5069236ea057c06b00521fc440c8843015e0a7c83981d905e608cc70440af9c26027470240ab80f615f437f8cd5085a02ac6dc8581023a366a055c06b005201ec2be8cd50dfe10b43168e0b053e4b3482c82331b4902a61c6800a814f3e547d68459077e1eea04fd29f0015024e90b800a810f18b47ca87e51f6501d626387ac80bf4aa400540578a523fa201ec02920623fcc81d8e0b08b21f92016c0251b59006e01480251b75003e012800d8c5a36da005c017001e003400d8f9d1d5e01ac0058117073201cc6ec8021122626dc3d4882d11061f4413c8fa280370034757800b001e3e8c035849d00361ec4416825f0a4a15e46948fa08037009c01088810dca3762007c00d0016390c118849d1d5e3e8c2f987331e0e22046ec833f2631002e005800d1f3e3abc7d4806b001e3e7400d8f8d09922e3c5ab401b850e156c0358021122626dc41688991106443c5ff83b307d2130c7c68fa5080a18941d1839b00360ee472186f300ad003e7cf800f1bb201ec1bd8eaf005a3e3404286e50022390c35080271e0e3e8c0b29318805b01ec75787ff100e3e840438f06801f01ec7d48eaf1f3e336c66f8021136e2264433800f1f1a13245ff8389072a128c2a98557078e0f1432888ad1f4606e47d0889d1176141a007ceaf00d644a4416805f1d5e067c7d082330ba63e8a006c00b001a3b54179829d1ebe38648b98ecd001e06ac1498ec8801f0034765800b1daa00b4764855b05e60a748b98f5f21123b3470c84c30992003a016c00b001a3b5476582f3053a) (q (ReplayFast.packedGroup 6 0x51c0428e51029210fc0ab8147242a47a400d9258810b051c0a88405010a10fc08181530076000490a91e90a1213b2081c01b015a00ec26180fb00de0514081415d893a055e01d8153803212ba042c15107c2051c3278657040a077c01d8e63010a12bc17a820723e6053c00286ab03ce140412a813d09ed054632786570292081434181df0076398c042814f895e0bd400287390e6e1b2a0a4c149029b077c01d41498dd2193c3118019189a1a0c5a78767055d051e1bc862109e6050e860800082830edc0d7413f86b20cec0d3413d8d0619f42498aea8277007406b84af040e077c5d2844904a60db415782b90d4e04e65bf864481af04e408b80d682731374165800080970bb40cc819b033a06a41b982910095036e12f80da826b0ebc3da412d899206ca07cc2371bf20e2c43087cb20a6415464c82250fbe03e429083231705049e5fb837d0c1a138c01d40998bfa1c7c54540098016002410380988013002c0048127003204b470c8eaf1daa002c098d1c523e6096415b92f0824f049c97b8ea0825b002c0938ea1232e04ae1fb820702f20b140fa406d8016081c046806c8253006412484ae80db07cc8c5806d23e5049e35b81268133188c0f98d8303ea07a40f58c170131049e005820703ea002c31181f30672099c1208500824b079c17182ae823f1a6c4604097800e08ba046c08d09c6060a009c57900f6045c06b8cd50026025a007c00f001500b6041802d1d35003e30e81df023e138c10384f3045e47148f9801904b20ce413382830c8e0ee400781239d9a3aec3948e18823f047c30e800a823f047c0918ebb0016077c76686c51d921acc2718ecf0c5601bc769818306061afa091c4f30015047e316800b06fa465c37b86c51dae3b8c30e84e300de047c6db8e1f082213cc1a38ec0823f002c00c811f232e048610386bb2479047e005837d232e2db408ec4bb0f45046e10182e303cd0466039827481eb055c0af91ff05ca03d208ac2bf0586071a087c62309c5042e01489b6821301ac5b740af815e37ba082c06f00d63b22030c06102f5038e03780e280bf017c03c8579097e13540dd40f7914a15e408286790cf603da082c579022e19e41f3410389360cdc64940fd822e123a07dc01921da189c0e480b103da084c38840f585d2079a079c579246e04f445140df802a037a055c237082201bc00187ab051e22fc829887d0cca02ac4e840f189a609aa077c65306f622f2058c019016103b68e88de681d30dec3289230816b02d479340e78fce1f1c13b40e58996061c95340e380ce3982070c4d30d8d031e06386e88153493448091f4812f017c00e807b0af202a41299293012e066206fc1130149036e22e830481b3194421581bc81af007419640d1800a001c0f140cf881e179a063c0f509c9030e1be88e08183125c32240b990ca418c05940b780de27443db85a88167103c09c91b0816307240f440af9d9a2fdc73240ab81e641aa054c1ed174a23541428198814f001446f40a18c3a164a04fc7970615025e00e875c80d301a41a7409582260392026c115009902260449312811f01ac04740838056020a049c11306ad01d603d8444808f011c00540018002002a02fc4d90129015e0e7800a807700ec0054043846e1a2a01ec3331bd500be3168e9e801b08cc664400b8016010c01e809300ea015c01e802f001a002c04b809f00be045c1cc862d1dae016470f409f9d8e0bcc1cc8e171a42062a04bc05706fa017c3588097013b19448624097801600f404e807580ae00f4017800d00160e64362921509864a2419a81b10281017e01e91970015015e01e8093007a002c759805702e2002a02bc00b005e4a2401ec00d005e00f402f807503be0e6408b8211225a2c8430b833901a6099c141827d0c8a191c02b8d110265021e358813280ff1f4c49a407580be002c03a8b81005e00a495e929f00d61ed43168fad07020a3a03ac05f007a002c017806b0c5a04cc22381ff1f6501b606982bd0145015e2a380c70f26183c76c403d80be002c0ca802900d61d52017c05d001b002c0069217001600f422c806d005e00a4006838d00ae045c13492bc80af002c006802f007a0e3422c806d0052021a01ec057007a002c0068a7900f61944222813280af00f4017800d001602a402b807500fe367a03ac0291b3e29e41df807b0c5a3ecc7e0808500ea49fc42f8f0f0f8e0d14277850d0a2a033c2a7868c80af4af4005403d805e002c006803d071a06541f0862d014d00f6017800d0016015c1c68029007a117c5c78f95015626dc4334057805e0034005838d00ae113422f8b8f1f663e547dd807b0c5e3f0c035823325723c3c096854f25420d1a02bc38d005218b47d98f951f760efc3178fc300d608cc95c8f0f0f5213f4376403d822e00a431681331f5a3e543588579077e12fc26084c309de32c2017c00b001a00bc01e809700ae1374165813280af0de497b8d9f253e015c31689371e1d025e005800d015e00f6017800b001a00f426e893105960ac203fc44714f100f6017800d001600f46cf838d00d64a7c01487a90c5a1fbc3fd8937056e0694787403d805e0034005809714f100be017800d001601fc03680290c5a00f410a8fc0807b18b4099803d1c9500be03f800b001a027c050800d00fe002c035802f005218b47ae8fc0805f) (ReplayFast.packedGroup 6 0x15c1be805f00ce08c47af884718360bb415b8be92046029c04b405f80a2015c0e7800116be1ac400d805f1cd23f440938df30cee078401181630fda0fdc04d807120460bcc87f8885137228dc80a82d700de08ac1898375200501c640581df200605dc80a405f80a2015c00d837d00be0adc0fa81f900fe01c4093801103ae206440b87e920e241cc17682f3014e37dc788812e80ff015c1be81d7102e41c483982ed05e6025c0538e6c80bf073c00086b100ae0df402f812724562fa40fc823309d607cc102808504b21854736865101c6198a02fd155107622c402881cf0002006c9158be903f208ac11981f304b2017c6f28da11bde053407081970ea2185c1ba405fa2aa20f43f786b1011605ec9764051839e000435880570036035c08b805f00a207e40f981f504b20adc03f805d013a1c646d0409d873a05cc0118df280ff073c06b859680a3035c0e7859700ae073c00086b1022e017c06b801b00ba3f5c0288da080bf017c071405180ce08c40e988191a6224246f9402f8ca2188c061401b80fe006c075807f013a00bc028809d00fe00b4035862d0d8a22147a5409d80fe202c023815d0032011c3168f4b026238ca03fcf2b00363c94362807f00a2370400d8f251e620bcc06a8e9b02ba00640988e2a80ff01fc796801b1e4a3bdc00580011016111c79891731e5101fe00d8f2506fa01fc77b800b0002202c3588f3106920274794407f80363c9403f8e2b003220340ae8f311d3601ac01a407f9e56014400d8f2500ce01fc794823701b600d479840db9016003c016810880ff04c40038f3080a301447958ba9008d01465d4801b0c5a3c9477b800b0202202c71588471e61006e02880db09c604ec03f801b00de044c1df80250006417c85188851e86077c7a54113822605d400d41138d62036c03f801b0276044c00d806f07ba221209dc62d0035044e1be8f4b1b8e01bc860802502ca3d0a06dc61d00a101fe03f925f00350226314813a80ff13cc028c0470037006c6438c8b093a01440a0800b0002036c71581171e2e0a7430c86171e5a044c87f847680a3187400dc01b0dc2022201ad1f31222471200dcf2f06fa01fc0a0801b0f86210c79490c100a23cc200dc07f0282006c74d8f2f01b638ac08b8f17053a049c6e0806f006a130c269818d1e59036e037823100b23c5c06b89091e5901fe00d8e9b1e5e01fc1be815f1c561ac403b818101723c5a03fc01b1d360df40af8e2b1e5e20b4421807f1e521bdc3368f3080ff1b4c4e8401b9e56097c00d822b0b8e20b405e800b09c6244c6e0401b817a01bc0058b951b82006c06d87ab1c5601cc03f41979bee23e46f541959e6240646fb802302ed064e0e78e4300b200020c8c2070c4e1e8c03285411491063e3d79071084248e20c5c2bf0586026a0b0c1610a1e171209cc1390235062624b86a6813304e430e82070146375c04c91d8830f17f438f41398c3a04e45bf8dd715150616430838703070ebc3d5418186f20074008417fa39e053a0bdc4ef0986054a04bc0972225012e04b804a82f3025c1fd4119812e046207ac09701e902be04b80ae82ef025c3e040b9812e02e2030c09700c1017e04b805e81e7025c0794171812e1dea05bc097016d05be04b817a8167025c059407f812e01fa02cc09700b1019604b806482db025c1b3416b812e223a0b3c09710b1059604b86be806f025c01b4161812e11b20a5c0970295029604b80a482bf025c8e4415d812e0c220abc097248d049e04b812682a7025c25e4151812e1302008c0970021053e04b81988273080c09c4149812e21b20a3c0970ead040604b86e480270404009413f86b604fa046c08d0015025603b8094828b02f402b411797aa025e08b809682870f247a84141808e3bda09ec4f3007500b600d802c8227011c7944097812e00ea073c22f0075037601191870f52039c084401b817a00a404180211b81001e06e801b0c2e051c32780850252001c11f88bd21960884034862f11da16b200dc01b0c2e193c042823f219604ca06ec6170c9e053406e801b047e077c8658fb681bb053430b864f047e077c8658106815b1a8c23088c0800f185c32782f50d5602b409482071752051c2be86970dfe0fc4063867503d2079c00382e3170a114c06e40ad8482007e10085008037051c00d814d0c4602b400f8249027a044c37f8fc91ffa400c26480e305422ea46f58f511e4a04548f94113803e19d40a68ba9028e188c063c2071182148c32240399182146c322401f829a188c0a181450d5e007c01c86ff0afa1a5c03d80c701ba044c2ea40dd835e06642e890bf028203743a44145829a193c17a401f803e050e0a68623015a006c242815d1ff9050617c8749067a0d040fb413d810a193c35582f4820736846f8816b1bc9006e00d8617010a01bc1158147015a2ea411f86f7238a09648f982b7022a0ce40e382e115160ee4081914110ca4a0405a41039bca18d47e5408580760df40a1401b87c2006c03e801f828e193c00f80ad0076021406381030d5e169c0f68b4f055e1d9c09e874c8207007c056803b028e0214063801f015a00ec257801f015a00ec0a3864f000a001c0a7813d0e92050434140c785ee0be40868124815b051c1be90c103b5007e0a3861f0c4600ec000800b222a007c053891d042d021606380ac8037)))) (q (q (ReplayFast.packedGroup 6 0x43c019802706fa046407181df006e00540048035031e00846fb40378066009c006837d0232038c0ef82f31bee081c8f982b7022a181c14d9101004200540044033801a194401980df1146326c0bc846e8067024c006401180220232013c00f008e04a40438047004e18b4087801703be377c72583bf026603a41038fad00c223942a791f300ea0542013d2bd002f005c0e780d700ae000402381170022003478385971c864b3408880231bb1005e00b84f3008d005e2798016803717bc88b401186fa013404b400f808e00440078015801a47cc161822f003200145d484f32316024c0da815b02da159c00a8159006e013c2a58a8a802b12d405080bf05ea02b432a400f801a47cc161822f003200145d4861d238a13cc13380d300da00240078283009219543c080c7091a05540b84011801a011c8f982c3056e08bc00c82070c3a471405e802904ce01b4141827d0d5a191430386cf0536484c8808579011d0036006804700820042009c10d0161004600a8011001a011c00d802b040e2e9414d8a872201004600881df001a011c00a8013003600ac92b88430c5e009c35d8a87040e188c14c910105da0a6c30381eb048e071c002813f02e1009e01a8ffa8023003402380130036005492b882d002200ac442802709e6471412c89d11fb21b147f84027803600340158015110a1eac43e80030f92495c4168011093a009c0228237082202043ef89d10bca4154048906b05e21154136858904c215744508838804f006c00680150056011c44280130c5a411c0448fea8027006c006802b002a1eac43e800320be495c4618011008e00f400991f3004e221415b80330d6602cc5ba800c8027077c0068047040e006c015801523e6221415b862f1baa1aec16281c7002500f600d800d0056005492b88c30022011c8f986c5110a0adc0138033005e0e12019c00d008e006c015862f2096064405d9048804f08dc20d82190cca0ee408f401580ce004600d800d0056004492b882d008e081c8f982b7238a0964112822b00270d34303401186fa018c008800d008e007483b800d008e0074037806323e6004c00a8e790c5e47a473b86fd0141005636083968027003402391c523e60ce415b8259040e187400e801500de018c39082f321c6210c41f886520a6088c11581e702361dfc9048061002604946d183170af2053a009c3bf0e420184316838909a63a32006c00d0066012c009880b02ba01e400a801d0af2081c8e291f301e6183c07e815100c201d2009c01300963864009804b00d6006c01380330d8a2214736403380260034038805b0066394404480351cd900ce00684f300a20034038805b1bca0df40af805f0036020c019801900e600f4054405f801a01c402d805e80670e64006807100360df40af803280e30df4071815f0209016e009804b1cc201446d0801b0046004c4428e6d0d66001c0b28e6480a32ea4006404b801a010600c822e807b0bcc025854f0af609fc80f845d1da900ce04190011d9237ac97d88db200e01cc2bd804a801b003402d4013801a016c00982070065004e36280128067004c35982f500ee130c02084e30026193c038803d00ce1acc00d81f300a2096420d80b70d0e09ac39480331bd501de038803d00260dfc359815303ea01d63c980a080e3010403e807100ea081c0f4844921ee07ca03ac20703e6004c020803d1752034403a8d9103ce0a9c03b829b00ce006c03f808584c6099404d407f8d66003c041879f02ce401203bc37d023a432a03ac01301a22ea401e80670d66006c11581f304b2488c4168d31017237aa038c1df002500f60098041001a016c01e801b06fa01c437b84e31a863f346f28fc9004602040554071801a016c01e806880a337bc137901480830034020805080bf003431481c480a3187430d8f568083004c359800d00361874362869f1ec2052405b802304b22c846e7403d8112004e006803d00823db402880131fa9014600d803d008200347b6805100be406432880752621017e03380030f9208dc20d91f505da01ec2bc817e80a3009c0118ed51bee00540ae4041801a006c179806700a100f6033800d003600f402082f300a300d48f68c531b9d0106006801b1eda010481286b1175213cc6fb8fd500460522020c00d1eda019c00d82bb1752081c30e8df7004644040c787b50536220c5d281eb1faa0014375804a807b401c033800d006a3d82006c29d00ae073c02880010036017c006803d088e01047af8071052e20ec41f881120a61f3c730812703ae07e4030407180ae401c736806f024e050c6fb4041839e000402f803d088e0034028805700360bcc097900700ee01bc02c8e6d024e37dc8da804b0082106201ec00d039e014400086b1007a3d7c42387f5025e406440c80b908362194803838b0af2130c909403d801a017c02881cf00021ac402b803d05e604bc73680f7024e0654803403d80be015c0e78001003626e4119807f01ee13aa006c05f00360df497b80711ebe015c405807f046600340ec806f01c6206409392150fd200f203fc14506fa02bc7ff802300de41745ed923880e3017c02b807106fa4bdc0a2801b05da01dc90a857b0986053c0ce807f03b208cc10e8f51015d01fe301881880e3015c03e806704623d7c60d82ed00ee47a42bd8701029e42fc3a4405f80a2) (q (ReplayFast.packedGroup 6 0xa400e91f3056e009403380351faa408c7988c7920210016000825900762ea4103800b002623045458bab0e1a2dfc6cb801b0dc2009c9478029000a00648f982b7057a007c303822b004a019c9118017105a00543d840258002009200fc00100160a6c18b830d052a053c421854f210e007c0338e63076639a200fc00b2202005c00a401b800200ec0098a8b16fe2304103801f003647cc6c882bc8037000401d801311822a2c5bf8283045e47cc00c8339005a0b22009c0010076004c8de848b09e600c2009c0010772006c00f82590076081c30e800b002603bc01582b7067213cc09c814700d20b2401781e71b220a6c04282950246210c39d886525024042017c001007609f4016d21b04e60254065402b800247cc01d401f800200ec00f91f28037000401d820700161b84013928f0052007400c91f3056e006c03380259cc639447348c791c55004e00083b90076004c0148a87004900a600080e6804b000401d800b0032038c00dc00100760074103928f004e2ea430e801b0542005c880870d005a191401990bd0d4d006e000800b201a3f4400a812c802f000400582a121aa210c41d80b51162234200acdf300463cb2009c001077200ec11f861d037e004c85e815f23e60994117813909321a4c1644013800200ec8f9800101a6096401d8ba9040e187400582b7067213cc09c8013024601bc06581e705360a5488088430042418c081400b8002005c316803b040e00a49478027002a019c035801b1d6a000401d8029004e009400e800a804b000401d8207002a18b400b8029251e009c033801b00d63a8415080251d7a039474c40258002005400b83bf0c5a00ec0148207251e009c033801b00d6430c1c48867108a2a1c14a401b800200ec11f815f23e613cc7258e331cb23a3415b879a802b000401d8029004e081c00b80250c5a006c8f991c5056e09643d8882d044a08ac303829b220200547ca4029800200ec2798001007608fc316862f1fea041c95b806700d63a3c0af9196804f000401d8207047e4a3c68881f5149220d424b82c1058a19ac154852d057a00da00dc0010279005e000862f0c5a00ec5d48e0d0002005c316803b1752009c30e8207047e4a3c37b8bbd003600bc7018dfb003a01bc07640178002005c014862d00762ea47074029800200ec5d4862d006a01bc0338001007637ec0a38da6804f000401d8ba91bfd006e000803b095e081c11f86f710f2002a00bc00100762ea41c64015800207bc7d94011975200ea007c019058205a42ec400d803201cc1b2824503424322005c61d02410006005800123e6011a005c001008e0054006801f09e60b04103861d058a02c43168001001e00547dd800b1f2900360008047002a012400687a309760642006c001001e04ca005c0291c95000600d800b23e60002005c00b23e600440068f07004e0fdc00b8f8c801700440068f07225a376401180151f421ac40b080d70e2e07d47c68705040e05dc0058f9d16be1b143c7401b802a006c358801105820b140068f071f42005c7c680390c321c5c4e08dd9004605dc7ce86c5032205bc032800b0a1e142426d802b095201e44904039802a3e847d280270c3a2ea410380b11bb2390c01180f0804f3e9400a8fa106fa3d3c0058233004e01f42cb81d909a6196c0b54027802a3e8472181930e1e106c7ce88c5007e1b143a98fa8802f00440068f070d62005406b805d09e6005c0138dd903c2165c27580528037005400f80d7002a007c0248001003600c48ec92190cd600de5c284ae8063081c5d4861d0071006e0008207002a007c356803300360d741b280fb03e643dc30386cf242615e402480150af6195200dc00100660b8400a801f003600c2019c2070c3a030454540318002081c00a801f0c3a2dc40f380192436471419c920917a20254133401b8d5a0aa4367818b0036054a00fc001040e187404c801f0c0e0b6c0518031030e1a9a018c0a303121922015c3c302f900a601484d3006500a620d8067046e00a439880910f96060a014c03300ce106c24e802905aa230c432865f070d00a62c6823700ce106c01b8031099e24141a387bd00560e1c39a821910c200a43e5836f20a900ae018890511961ef447e889f18a2019c20d8347046e0eec04f803d0b5e41543e587cd0f921eac41688c310f600a401583a9075a1f7c33285e5064635fc2b081ad0d1e215a01ec23700ce00f441688270fe222fc1b78664807b08dc03389d104da031407f87b10ba6230c2908664806f08dc033841b007a415401b87350cca04d4462403d80ce106c3e58184806f019c20d8037070e00f402187de807b106c01b838700ce00f4021c65f105900f63928727083600dc1c383bd046e274401e862d0b6100f624387970b1a07042e980cd0192148446988b702160eac2df403784f6106c430886710ca414c02189d10fbe0c8c29088c9106e042c1304033846e019c20d838b1bf2218443388650f96415402180f902160152017c0250056371a013c14b2171005e08b800a802b009c00b81df06fa0054005800116be1ac4008800d1e0e3e347a78617018619447ce805900de05ac01187a9054a1fbc7d2871702de1e1c277892c802b00540998027002a188c358802f0022138c7ce8dd900de04ac7d28017004e3e3478380230292134c46b8e42802b) (ReplayFast.packedGroup 3 0x1403d80111bb2003401081811d5e3e342648016801b000400a400980020054004801d014900260008009002200147d28dd91f423e342cf80171d5e008413582071c8647cc099800d001d005e00880051bb20dec0af81331c8609ac0118207251e3c1a004c001002219443118485000a03a47d28dd91c8601ec003806701b21ad47c681370042008c0048f0716be06d40ab82c7038e03d200ac0051f3d00460008010802713248d64005800200ec10381f3000200ec10380051b06004c00b80670029005e005839e802b000400980050076002c01a80072621004e000800b0076081c0028d83047e1b84013928f0dee))) (q (ReplayFast.packedGroup 2 0x3600180051f3900260028fa0800700140048003088e04ca001c005001200341bd8fa1001e000c721801902be457c7578f0700d626dc44c80111f1a132409691fb07723e9c1038a48802300141bd815f1d5e01ac00c915f1e0e00446ec80dd1f45000e0028fa100f60034033800320be004c0c08f8c801f) (q (ReplayFast.packedGroup 1 0x147214003800a000427980031f3e3e747c68007019e3ea2003c00700120104279800d000a3e3472080010082390c11b8f9f09923c6c6fc86891f45) (ReplayFast.packedGroup 0 0x16000401d80410006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37479 : (runProg 6 (evenMask 217) (s37479,get4 s37479 0) p37479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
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
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h21 h50 h51 h57 h67 h74 h77 h83 h85 h89 h99 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u19 := (R u83 Z936 83)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s37479 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3456,(R (R Z7772 u99 99) u119 119),(R u1 Z8 1)⟩,⟨(R u83 Z1016 83),Z4923,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1922,(R Z5986 u89 89),Z1922,Z1922⟩,⟨(R u112 Z2483 112),Z6866,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z251,Z3668,Z251,Z251⟩,⟨(R u96 Z1235 96),Z5105,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),(R Z6250 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2784,Z7020,Z2784,Z2784⟩⟩,⟨⟨Z379,Z3875,Z379,Z379⟩,⟨(R u32 Z1530 32),Z5431,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2209,(R Z6534 u99 99),Z2209,Z2209⟩,⟨Z3044,Z7318,Z3044,Z3044⟩⟩,⟨⟨(R u77 Z651 77),Z4762,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1723,Z5649,Z1723,Z1723⟩,⟨Z2348,(R Z6673 u119 119),Z2348,Z2348⟩,⟨Z3235,(R Z7557 u119 119),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3512,(R Z7794 u99 99),(R u1 Z89 1)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4958,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1950,Z6030,Z1950,Z1950⟩,⟨(R u113 Z2554 113),Z6898,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z286,Z3735,Z286,Z286⟩,⟨(R u10 Z1317 10),Z5194,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6357 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2866 u52 52),Z7066,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4008,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1573 32),Z5461,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2241 u99 99),Z6568,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3105,Z7359,Z3105,Z3105⟩⟩,⟨⟨(R u77 Z705 77),Z4782,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1762,Z5730,Z1762,Z1762⟩,⟨(R u112 Z2387 112),(R Z6722 u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7700 u89 89) u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3559,Z7831,(R Z163 u2 2)⟩,⟨Z1134,Z4985,Z1134,Z1134⟩,⟨Z1971,Z6076,Z1971,Z1971⟩,⟨(R u116 Z2674 116),(R Z6982 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z304,Z3813,Z304,Z304⟩,⟨(R u83 Z1395 83),Z5220,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2135,Z6384,Z2135,Z2135⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7133 u119 119),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z536 u9 9),Z4228,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1607 96),Z5498,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2279 112),(R Z6590 u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3150,Z7381,Z3150,Z3150⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4848,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1825,Z5811,Z1825,Z1825⟩,⟨(R u112 Z2428 112),(R Z6770 u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3339,(R (R Z7727 u89 89) u119 119),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3635,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1173 u19 19),Z5053,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2002,Z6132,Z2002,Z2002⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7001 u99 99),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z336,Z3858,Z336,Z336⟩,⟨(R u96 Z1446 96),Z5266,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2179,(R (R Z6500 u89 89) u99 99),Z2179,Z2179⟩,⟨Z2999,Z7155,Z2999,Z2999⟩⟩,⟨⟨Z565,Z4740,Z565,Z565⟩,⟨(R u96 Z1647 96),Z5592,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2320 u13 13),Z6624,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3189,(R Z7531 u99 99),Z3189,Z3189⟩⟩,⟨⟨Z926,Z4905,Z926,Z926⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨(R u48 Z2463 48),(R Z6836 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3399,Z7747,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R Z7777 u99 99),(R u65 Z23 65)⟩,⟨(R u83 Z1021 83),Z4928,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1927,(R Z5994 u99 99),Z1927,Z1927⟩,⟨(R u113 Z2507 113),Z6877,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z3677,Z262,Z262⟩,⟨(R u96 Z1242 96),Z5120,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),(R Z6258 u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z2793 51),Z7029,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z391,Z3880,Z391,Z391⟩,⟨(R u32 Z1534 32),Z5435,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2218,Z6541,Z2218,Z2218⟩,⟨(R Z3050 u115 115),(R Z7345 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u77 Z657 77),Z4769,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5671,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2352 48),Z6684,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3258 u119 119),(R Z7562 u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,(R Z7799 u119 119),(R u1 Z101 1)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4962,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1955,Z6046,Z1955,Z1955⟩,⟨(R u113 Z2558 113),Z6922,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z3752,Z290,Z290⟩,⟨Z1351,Z5202,Z1351,Z1351⟩,⟨Z2110,Z6364,Z2110,Z2110⟩,⟨(R u113 Z2921 113),(R Z7091 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4064,Z512,Z512⟩,⟨(R u32 Z1577 32),Z5477,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2248 48),(R Z6572 u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3121,(R Z7365 u99 99),Z3121,Z3121⟩⟩,⟨⟨Z724,Z4800,Z724,Z724⟩,⟨Z1772,Z5747,Z1772,Z1772⟩,⟨Z2401,Z6728,Z2401,Z2401⟩,⟨Z3319,(R (R Z7704 u89 89) u99 99),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z179,Z3579,Z7847,Z179⟩,⟨Z1140,Z4992,Z1140,Z1140⟩,⟨Z1975,(R Z6085 u119 119),Z1975,Z1975⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z6987 u89 89),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z308,Z3826,Z308,Z308⟩,⟨(R Z1409 u89 89),Z5228,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u10 Z2145 10),(R Z6388 u119 119),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z2973,(R Z7137 u99 99),Z2973,Z2973⟩⟩,⟨⟨Z542,Z4440,Z542,Z542⟩,⟨(R u32 Z1632 32),Z5508,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2286 112),(R Z6596 u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3154,(R Z7393 u119 119),Z3154,Z3154⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4865,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1839 u52 52),Z5816,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2432 112),Z6776,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3372,(R Z7733 u99 99),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3642,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1203 32),Z5059,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2025 u99 99),Z6142,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2762,(R Z7006 u99 99),Z2762,Z2762⟩⟩,⟨⟨(R Z348 u67 67),Z3862,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1456 96),Z5309,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2186 u74 74),(R Z6514 u89 89),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u51 Z3007 51),Z7166,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u10 Z581 10),Z4744,(R u10 Z581 10),(R u10 Z581 10)⟩,⟨(R u96 Z1651 96),Z5605,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u77 Z2330 77),(R Z6637 u119 119),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3194,(R Z7536 u99 99),Z3194,Z3194⟩⟩,⟨⟨(R Z932 u81 81),Z4910,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5871,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u48 Z2471 48),Z6847,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3418,Z7753,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3488,(R Z7781 u99 99),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u116 (R u83 Z1025 83) 116),Z4932,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨Z1934,Z6004,Z1934,Z1934⟩,⟨(R u113 Z2516 113),Z6881,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z272 u2 2),Z3699,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1255,Z5137,Z1255,Z1255⟩,⟨(R u112 Z2067 112),Z6266,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2797,(R Z7033 u119 119),Z2797,Z2797⟩⟩,⟨⟨Z405,Z3884,Z405,Z405⟩,⟨(R u96 Z1548 96),Z5439,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2228,(R Z6554 u119 119),Z2228,Z2228⟩,⟨Z3075,(R Z7350 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R u77 Z665 77),Z4773,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨Z1751,Z5686,Z1751,Z1751⟩,⟨(R u48 Z2363 48),(R Z6696 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3262 u119 119),(R Z7690 u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z147,Z3528,(R Z7812 u119 119),Z147⟩,⟨(R u21 Z1101 21),Z4970,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1959,Z6062,Z1959,Z1959⟩,⟨(R (R u51 (R Z2600 u19 19) 51) u52 52),Z6927,(R (R u51 (R Z2600 u19 19) 51) u52 52),(R (R u51 (R Z2600 u19 19) 51) u52 52)⟩⟩,⟨⟨Z294,Z3759,Z294,Z294⟩,⟨(R (R Z1357 u74 74) u89 89),Z5211,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2116,(R Z6368 u99 99),Z2116,Z2116⟩,⟨(R u113 Z2933 113),(R Z7120 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z520,Z4100,Z520,Z520⟩,⟨(R u96 Z1599 96),Z5482,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2255 48),(R Z6576 u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3132,(R Z7369 u99 99),Z3132,Z3132⟩⟩,⟨⟨(R Z748 u13 13),Z4807,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1783,Z5751,Z1783,Z1783⟩,⟨(R u48 Z2405 48),(R Z6739 u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3325,(R Z7713 u89 89),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z184,Z3614,Z184,Z184⟩,⟨(R Z1144 u85 85),Z5003,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1980,Z6092,Z1980,Z1980⟩,⟨(R u113 Z2713 113),(R Z6992 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z320,Z3830,Z320,Z320⟩,⟨(R u32 Z1424 32),Z5239,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2153,Z6396,Z2153,Z2153⟩,⟨Z2989,(R Z7142 u99 99),Z2989,Z2989⟩⟩,⟨⟨Z550,Z4720,Z550,Z550⟩,⟨(R u32 Z1637 32),Z5537,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2300,(R Z6600 u99 99),Z2300,Z2300⟩,⟨Z3158,(R Z7514 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z894,Z4875,Z894,Z894⟩,⟨(R u116 Z1856 116),Z5834,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2436 112),(R Z6802 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3384,(R Z7738 u99 99),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3651,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1212 32),Z5067,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2029 u99 99) u119 119),Z6152,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨Z2774,Z7011,Z2774,Z2774⟩⟩,⟨⟨Z354,Z3866,Z354,Z354⟩,⟨(R u21 Z1477 21),Z5362,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2191,(R (R Z6519 u89 89) u119 119),Z2191,Z2191⟩,⟨(R u51 Z3019 51),Z7170,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R Z614 u74 74),Z4750,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1655 96),Z5624,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u77 Z2334 77),Z6641,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3206,Z7541,Z3206,Z3206⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4915,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1901,(R Z5919 u99 99),Z1901,Z1901⟩,⟨(R u112 Z2475 112),(R (R Z6852 u99 99) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3427,Z7762,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3495,(R Z7790 u99 99),(R u65 Z67 65)⟩,⟨(R u116 Z1031 116),Z4942,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1942,Z6018,Z1942,Z1942⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6892 u99 99),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z281,Z3706,Z281,Z281⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5164,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z6284,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2807,Z7058,Z2807,Z2807⟩⟩,⟨⟨(R u10 Z471 10),Z3980,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1558 96),Z5453,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2237 u99 99),Z6560,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3081,Z7354,Z3081,Z3081⟩⟩,⟨⟨(R u77 Z669 77),Z4777,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨Z1757,Z5704,Z1757,Z1757⟩,⟨(R u112 Z2377 112),Z6712,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7695 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z3538,Z7824,Z159⟩,⟨Z1113,Z4981,Z1113,Z1113⟩,⟨Z1966,(R Z6068 u99 99),Z1966,Z1966⟩,⟨(R u116 Z2669 116),Z6952,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z298,Z3763,Z298,Z298⟩,⟨Z1372,Z5215,Z1372,Z1372⟩,⟨Z2130,Z6374,Z2130,Z2130⟩,⟨Z2958,(R Z7126 u89 89),Z2958,Z2958⟩⟩,⟨⟨Z531,Z4200,Z531,Z531⟩,⟨(R u96 Z1603 96),Z5490,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2269 112),(R (R Z6585 u99 99) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3138,Z7376,Z3138,Z3138⟩⟩,⟨⟨(R u77 Z765 77),Z4828,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1818,Z5788,Z1818,Z1818⟩,⟨(R u48 Z2409 48),Z6745,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3331,(R Z7717 u89 89),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3619,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1148,Z5022,Z1148,Z1148⟩,⟨Z1990,Z6114,Z1990,Z1990⟩,⟨Z2748,(R Z6997 u119 119),Z2748,Z2748⟩⟩,⟨⟨Z328,Z3847,Z328,Z328⟩,⟨(R u32 Z1432 32),Z5252,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2167,(R Z6494 u89 89),Z2167,Z2167⟩,⟨Z2995,Z7149,Z2995,Z2995⟩⟩,⟨⟨(R Z560 u67 67),Z4735,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1643 96),Z5558,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2309,Z6610,Z2309,Z2309⟩,⟨Z3179,Z7524,Z3179,Z3179⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4900,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1860 116),Z5849,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u48 Z2458 48),(R (R Z6830 u89 89) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3393,Z7743,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3660,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1219 32),Z5078,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),Z6160,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2780,Z7015,Z2780,Z2780⟩⟩,⟨⟨Z365,Z3871,Z365,Z365⟩,⟨(R u77 Z1508 77),Z5422,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2202,(R Z6526 u89 89),Z2202,Z2202⟩,⟨Z3031,Z7312,Z3031,Z3031⟩⟩,⟨⟨(R u77 Z646 77),Z4757,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5635,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u77 Z2339 77),Z6648,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3222,Z7547,Z3222,Z3222⟩⟩,⟨⟨Z989,Z4919,Z989,Z989⟩,⟨Z1917,Z5955,Z1917,Z1917⟩,⟨(R u112 Z2479 112),Z6856,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3451,Z7767,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3458,(R Z7773 u99 99),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u83 Z1017 83),Z4924,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1923,Z5990,Z1923,Z1923⟩,⟨(R u112 Z2484 112),(R Z6874 u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z255,Z3670,Z255,Z255⟩,⟨(R u96 Z1236 96),Z5106,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),Z6253,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2785,Z7021,Z2785,Z2785⟩⟩,⟨⟨Z380,Z3876,Z380,Z380⟩,⟨(R u32 Z1531 32),Z5432,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2210,(R Z6536 u99 99),Z2210,Z2210⟩,⟨(R Z3046 u115 115),Z7319,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u77 Z652 77),Z4763,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5652,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2349 48),(R Z6676 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3236,Z7558,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3514,(R Z7795 u99 99),(R u1 Z90 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4959,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1951,Z6038,Z1951,Z1951⟩,⟨(R u113 Z2555 113),Z6899,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z287,Z3739,Z287,Z287⟩,⟨Z1325,Z5197,Z1325,Z1325⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6358 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z2878 116),Z7085,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4052,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u32 Z1574 32),Z5462,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2242,(R Z6569 u99 99),Z2242,Z2242⟩,⟨Z3108,Z7361,Z3108,Z3108⟩⟩,⟨⟨(R u77 Z706 77),Z4784,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1763,Z5731,Z1763,Z1763⟩,⟨(R u112 Z2388 112),Z6723,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7701 u89 89) u99 99) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3560,(R Z7843 u119 119),(R Z164 u2 2)⟩,⟨Z1137,Z4986,Z1137,Z1137⟩,⟨Z1972,Z6081,Z1972,Z1972⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z6983 u89 89) u99 99),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z305,Z3816,Z305,Z305⟩,⟨(R u83 Z1403 83),Z5222,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2136,(R Z6385 u119 119),Z2136,Z2136⟩,⟨(R (R Z2968 u50 50) u57 57),Z7134,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z538 u9 9),Z4248,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1608 96),Z5504,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2280 112),(R Z6592 u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3151,(R Z7388 u119 119),Z3151,Z3151⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4850,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1827,Z5812,Z1827,Z1827⟩,⟨(R u112 Z2429 112),Z6771,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3341,(R (R Z7728 u89 89) u119 119),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z194,Z3637,Z194,Z194⟩,⟨(R u83 Z1180 83),Z5056,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2007,(R Z6133 u99 99),Z2007,Z2007⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7002 u99 99),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z342,Z3859,Z342,Z342⟩,⟨(R u96 Z1450 96),Z5277,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2183,(R Z6502 u89 89),Z2183,Z2183⟩,⟨(R u51 Z3004 51),(R Z7163 u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u10 Z567 10),Z4741,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1648 96),Z5597,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2326,Z6626,Z2326,Z2326⟩,⟨Z3191,(R Z7532 u99 99),Z3191,Z3191⟩⟩,⟨⟨Z927,Z4906,Z927,Z927⟩,⟨Z1873,Z5868,Z1873,Z1873⟩,⟨(R u48 Z2464 48),(R Z6837 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3412,Z7749,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,(R (R Z7778 u99 99) u119 119),(R u65 Z28 65)⟩,⟨(R u116 (R u83 Z1022 83) 116),Z4929,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨Z1929,(R Z5995 u99 99),Z1929,Z1929⟩,⟨(R u113 Z2508 113),(R Z6878 u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,Z3679,Z263,Z263⟩,⟨(R u96 Z1244 96),Z5125,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),(R Z6259 u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u51 Z2794 51),Z7030,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z392,Z3881,Z392,Z392⟩,⟨(R u32 Z1535 32),Z5436,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2219,Z6542,Z2219,Z2219⟩,⟨(R Z3051 u115 115),(R Z7346 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u77 Z658 77),Z4770,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5679,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2360 48),Z6688,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3259 u119 119),(R Z7563 u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3522,Z7800,(R u1 Z103 1)⟩,⟨Z1095,Z4963,Z1095,Z1095⟩,⟨Z1956,Z6048,Z1956,Z1956⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z6923 u99 99),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z291,Z3756,Z291,Z291⟩,⟨(R (R Z1354 u74 74) u89 89),Z5203,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2112,(R Z6365 u99 99),Z2112,Z2112⟩,⟨(R u113 Z2924 113),Z7092,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z517,Z4068,Z517,Z517⟩,⟨(R u32 Z1578 32),Z5478,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2249 48),(R Z6573 u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7366 u99 99) u119 119),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z742,Z4804,Z742,Z742⟩,⟨(R u51 Z1773 51),Z5748,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2402 48),Z6730,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3321,(R Z7707 u89 89),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z180,Z3589,Z7848,Z180⟩,⟨Z1141,Z4996,Z1141,Z1141⟩,⟨Z1976,(R Z6086 u119 119),Z1976,Z1976⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z6988 u89 89) u119 119),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z309,Z3827,Z309,Z309⟩,⟨(R u32 Z1414 32),Z5235,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u10 Z2146 10),Z6389,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z2978,(R Z7138 u99 99),Z2978,Z2978⟩⟩,⟨⟨Z544,Z4512,Z544,Z544⟩,⟨(R u32 Z1633 32),Z5511,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2287 112),(R Z6597 u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3155,(R Z7394 u119 119),Z3155,Z3155⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4866,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1840,Z5825,Z1840,Z1840⟩,⟨(R u112 Z2433 112),Z6777,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3375,(R Z7734 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3644,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1206 32),Z5063,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2026 u99 99) u119 119),Z6149,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨Z2764,(R Z7007 u99 99),Z2764,Z2764⟩⟩,⟨⟨(R Z349 u67 67),Z3863,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1458 96),Z5312,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2187 u74 74),(R Z6516 u89 89),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3009,(R Z7167 u119 119),Z3009,Z3009⟩⟩,⟨⟨Z590,Z4745,Z590,Z590⟩,⟨(R u96 Z1652 96),Z5606,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u77 Z2331 77),(R Z6638 u119 119),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3202,(R Z7537 u99 99),Z3202,Z3202⟩⟩,⟨⟨(R Z933 u81 81),Z4911,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5872,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2472 112),(R Z6848 u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3420,(R Z7759 u119 119),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3489,(R (R Z7787 u99 99) u119 119),(R u65 Z62 65)⟩,⟨(R u116 Z1028 116),Z4933,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1936,Z6012,Z1936,Z1936⟩,⟨(R u113 Z2518 113),Z6882,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z275,Z3701,Z275,Z275⟩,⟨(R (R Z1275 u9 9) u17 17),Z5139,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2070 112),Z6276,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u51 Z2804 51),Z7035,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3885,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u96 Z1549 96),Z5440,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2231,(R Z6556 u119 119),Z2231,Z2231⟩,⟨(R Z3077 u52 52),(R Z7351 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u77 Z666 77),Z4774,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨Z1753,Z5687,Z1753,Z1753⟩,⟨(R u48 Z2364 48),(R Z6700 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3264,(R Z7692 u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z148,Z3531,(R Z7813 u119 119),Z148⟩,⟨(R u21 Z1102 21),Z4972,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1960,Z6063,Z1960,Z1960⟩,⟨(R u116 Z2665 116),(R Z6928 u119 119),(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨Z295,Z3760,Z295,Z295⟩,⟨(R (R Z1358 u74 74) u89 89),Z5212,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2119,Z6370,Z2119,Z2119⟩,⟨(R u113 Z2936 113),(R Z7123 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z521,Z4124,Z521,Z521⟩,⟨(R u96 Z1600 96),Z5484,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2259 48),(R Z6581 u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3133,Z7370,Z3133,Z3133⟩⟩,⟨⟨Z749,Z4808,Z749,Z749⟩,⟨(R u51 Z1784 51),Z5752,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u48 Z2406 48),Z6741,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3326,(R (R Z7714 u89 89) u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z185,Z3615,Z185,Z185⟩,⟨(R Z1145 u85 85),Z5005,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1981,Z6094,Z1981,Z1981⟩,⟨(R u113 Z2724 113),Z6993,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z321,Z3831,Z321,Z321⟩,⟨(R u32 Z1426 32),Z5240,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u10 Z2156 10),Z6397,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z2991,(R Z7143 u99 99),Z2991,Z2991⟩⟩,⟨⟨Z551,Z4732,Z551,Z551⟩,⟨(R u32 Z1639 32),Z5538,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2301,Z6601,Z2301,Z2301⟩,⟨Z3163,(R Z7515 u89 89),Z3163,Z3163⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4876,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1857,Z5836,Z1857,Z1857⟩,⟨(R u112 Z2437 112),Z6803,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3385,(R Z7739 u99 99),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3654,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u32 Z1215 32),Z5069,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,(R Z6154 u119 119),Z2030,Z2030⟩,⟨Z2775,(R Z7012 u119 119),Z2775,Z2775⟩⟩,⟨⟨Z356,Z3868,Z356,Z356⟩,⟨(R u21 Z1484 21),Z5414,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2192,(R (R Z6520 u89 89) u119 119),Z2192,Z2192⟩,⟨Z3026,Z7171,Z3026,Z3026⟩⟩,⟨⟨Z616,Z4751,Z616,Z616⟩,⟨(R u96 Z1656 96),Z5625,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u77 Z2336 77),Z6642,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3207,(R Z7542 u119 119),Z3207,Z3207⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4916,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1905,Z5923,Z1905,Z1905⟩,⟨(R u112 Z2476 112),(R Z6853 u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3433,(R Z7763 u119 119),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3496,(R (R Z7791 u99 99) u119 119),(R u65 Z68 65)⟩,⟨(R u21 Z1044 21),Z4953,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1943,Z6020,Z1943,Z1943⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6893,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z282,Z3716,Z282,Z282⟩,⟨Z1307,Z5166,Z1307,Z1307⟩,⟨(R u112 Z2076 112),Z6286,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2840,(R Z7059 u99 99),Z2840,Z2840⟩⟩,⟨⟨(R u10 Z472 10),Z3984,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1559 96),Z5455,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2238,Z6564,Z2238,Z2238⟩,⟨(R u116 Z3086 116),Z7355,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u77 Z670 77),Z4778,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨Z1759,Z5706,Z1759,Z1759⟩,⟨(R u112 Z2378 112),Z6713,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7696 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3553,(R Z7827 u119 119),Z160⟩,⟨Z1114,Z4982,Z1114,Z1114⟩,⟨Z1968,Z6070,Z1968,Z1968⟩,⟨(R u116 Z2670 116),Z6954,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z299,Z3764,Z299,Z299⟩,⟨Z1376,Z5216,Z1376,Z1376⟩,⟨Z2131,Z6376,Z2131,Z2131⟩,⟨Z2959,(R Z7128 u99 99),Z2959,Z2959⟩⟩,⟨⟨Z532,Z4212,Z532,Z532⟩,⟨(R u96 Z1604 96),Z5491,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2273 112),(R (R Z6586 u99 99) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3139,Z7378,Z3139,Z3139⟩⟩,⟨⟨Z775,Z4831,Z775,Z775⟩,⟨Z1819,Z5792,Z1819,Z1819⟩,⟨(R u48 Z2410 48),Z6747,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3333,(R (R Z7723 u89 89) u119 119),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3620,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u21 Z1151 21),Z5028,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1991,(R Z6126 u89 89),Z1991,Z1991⟩,⟨Z2749,Z6998,Z2749,Z2749⟩⟩,⟨⟨Z329,Z3848,Z329,Z329⟩,⟨(R u96 Z1440 96),Z5258,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2168,(R (R Z6497 u89 89) u99 99),Z2168,Z2168⟩,⟨Z2996,Z7150,Z2996,Z2996⟩⟩,⟨⟨(R Z562 u67 67),Z4736,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1644 96),Z5583,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2312,(R Z6614 u119 119),Z2312,Z2312⟩,⟨Z3181,(R Z7527 u119 119),Z3181,Z3181⟩⟩,⟨⟨Z920,Z4902,Z920,Z920⟩,⟨(R u116 Z1863 116),Z5852,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u48 Z2460 48),(R Z6831 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3394,(R Z7744 u119 119),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3661,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u32 Z1221 32),Z5089,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z6162,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2781,Z7017,Z2781,Z2781⟩⟩,⟨⟨Z374,Z3872,Z374,Z374⟩,⟨(R (R Z1514 u85 85) u89 89),Z5423,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2203,(R Z6528 u89 89),Z2203,Z2203⟩,⟨Z3032,Z7313,Z3032,Z3032⟩⟩,⟨⟨(R u77 Z647 77),Z4758,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5636,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u77 Z2340 77),Z6649,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3225,(R Z7548 u119 119),Z3225,Z3225⟩⟩,⟨⟨(R Z1010 u19 19),Z4920,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1918,Z5956,Z1918,Z1918⟩,⟨(R u112 Z2480 112),(R Z6859 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3452,Z7768,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R Z7774 u99 99),(R u65 Z20 65)⟩,⟨(R u83 Z1018 83),Z4926,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1924,Z5992,Z1924,Z1924⟩,⟨(R u112 Z2485 112),Z6875,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z256,Z3672,Z256,Z256⟩,⟨(R u96 Z1238 96),Z5107,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),Z6254,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2786,(R Z7027 u119 119),Z2786,Z2786⟩⟩,⟨⟨Z385,Z3877,Z385,Z385⟩,⟨(R u32 Z1532 32),Z5433,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2211,Z6538,Z2211,Z2211⟩,⟨(R Z3047 u115 115),(R Z7343 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u77 Z653 77),Z4765,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5661,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2350 48),Z6680,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3250,Z7559,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3515,(R Z7796 u99 99),(R u1 Z92 1)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4960,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1953,Z6040,Z1953,Z1953⟩,⟨(R u113 Z2556 113),Z6900,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z288,Z3741,Z288,Z288⟩,⟨(R u10 Z1327 10),Z5198,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6361,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z2879 116),(R Z7086 u99 99),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4056,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u32 Z1575 32),Z5463,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2243 48),(R Z6570 u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3109,(R Z7362 u99 99),Z3109,Z3109⟩⟩,⟨⟨(R u77 Z707 77),Z4792,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1770,Z5736,Z1770,Z1770⟩,⟨(R u112 Z2389 112),Z6726,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3317,(R (R Z7702 u89 89) u99 99),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3561,(R Z7844 u119 119),(R Z165 u2 2)⟩,⟨Z1138,Z4987,Z1138,Z1138⟩,⟨Z1973,Z6082,Z1973,Z1973⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z6984 u89 89),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z306,Z3817,Z306,Z306⟩,⟨(R u83 Z1404 83),Z5225,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u10 Z2140 10),(R Z6386 u119 119),(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7135,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z539,Z4320,Z539,Z539⟩,⟨(R u32 Z1629 32),Z5505,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2281 112),(R Z6593 u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3152,Z7390,Z3152,Z3152⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4859,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1831,Z5813,Z1831,Z1831⟩,⟨(R u112 Z2430 112),Z6772,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3351,(R (R Z7729 u89 89) u119 119),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3639,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u83 Z1191 83),Z5057,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2018,(R Z6134 u99 99),Z2018,Z2018⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7004 u99 99),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z346,Z3860,Z346,Z346⟩,⟨(R u96 Z1451 96),Z5278,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2184 u74 74),(R Z6506 u89 89),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3005,Z7164,Z3005,Z3005⟩⟩,⟨⟨(R u10 Z568 10),Z4742,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u96 Z1649 96),Z5601,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2327,Z6633,Z2327,Z2327⟩,⟨Z3192,(R Z7534 u99 99),Z3192,Z3192⟩⟩,⟨⟨(R Z930 u81 81),Z4907,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1880,Z5869,Z1880,Z1880⟩,⟨(R u48 Z2467 48),(R Z6839 u99 99),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3413,(R Z7750 u119 119),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3465,(R Z7779 u99 99),(R u65 Z30 65)⟩,⟨(R u83 Z1023 83),Z4930,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1930,Z5998,Z1930,Z1930⟩,⟨(R u113 Z2509 113),(R Z6879 u119 119),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,Z3680,Z267,Z267⟩,⟨(R u96 Z1245 96),Z5128,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),Z6261,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2795,(R Z7031 u119 119),Z2795,Z2795⟩⟩,⟨⟨Z403,Z3882,Z403,Z403⟩,⟨(R u96 Z1546 96),Z5437,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2225,Z6550,Z2225,Z2225⟩,⟨Z3052,(R Z7348 u89 89),Z3052,Z3052⟩⟩,⟨⟨(R u77 Z659 77),Z4771,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨Z1749,Z5681,Z1749,Z1749⟩,⟨(R u48 Z2361 48),(R Z6692 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3260,(R (R Z7688 u89 89) u99 99),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z141,Z3524,(R Z7808 u119 119),Z141⟩,⟨(R u21 Z1096 21),Z4966,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1957,(R Z6058 u89 89),Z1957,Z1957⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6924,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z292,Z3757,Z292,Z292⟩,⟨(R Z1355 u89 89),Z5206,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2113,(R Z6366 u99 99),Z2113,Z2113⟩,⟨(R u113 Z2927 113),(R Z7118 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z518,Z4072,Z518,Z518⟩,⟨(R u32 Z1580 32),Z5479,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2253 48),(R Z6574 u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7367 u99 99),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z745 u13 13),Z4805,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1774,Z5749,Z1774,Z1774⟩,⟨(R u48 Z2403 48),Z6732,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3322,(R (R Z7708 u89 89) u119 119),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z181,Z3596,(R Z7849 u119 119),Z181⟩,⟨(R Z1142 u85 85),Z5001,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1977,(R Z6088 u119 119),Z1977,Z1977⟩,⟨(R u116 Z2680 116),(R Z6989 u89 89),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z310,Z3828,Z310,Z310⟩,⟨(R u32 Z1419 32),Z5236,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2150,Z6392,Z2150,Z2150⟩,⟨Z2984,(R Z7140 u99 99),Z2984,Z2984⟩⟩,⟨⟨Z545,Z4624,Z545,Z545⟩,⟨(R u32 Z1634 32),Z5514,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2292,(R Z6598 u99 99),Z2292,Z2292⟩,⟨Z3156,(R Z7512 u89 89),Z3156,Z3156⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4868,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1843 u52 52),Z5827,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2434 112),Z6778,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3378,(R Z7736 u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3645,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1209 32),Z5064,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2027 u119 119),Z6150,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2768,(R Z7008 u99 99),Z2768,Z2768⟩⟩,⟨⟨(R Z352 u67 67),Z3864,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1466,Z5314,Z1466,Z1466⟩,⟨(R Z2188 u74 74),(R (R Z6517 u89 89) u119 119),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u51 Z3016 51),(R Z7168 u119 119),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z600,Z4746,Z600,Z600⟩,⟨(R u96 Z1653 96),Z5607,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2332,(R Z6639 u119 119),Z2332,Z2332⟩,⟨Z3204,(R Z7538 u99 99),Z3204,Z3204⟩⟩,⟨⟨(R Z934 u81 81),Z4912,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1899,Z5879,Z1899,Z1899⟩,⟨(R u112 Z2473 112),(R Z6849 u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3422,Z7760,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3491,(R Z7788 u99 99),(R u65 Z64 65)⟩,⟨Z1029,Z4935,Z1029,Z1029⟩,⟨Z1937,(R Z6014 u119 119),Z1937,Z1937⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6887,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z276,Z3703,Z276,Z276⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5148,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),(R Z6278 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u51 Z2805 51),Z7036,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1556 96),Z5441,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2234,Z6557,Z2234,Z2234⟩,⟨(R Z3078 u52 52),(R Z7352 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u77 Z667 77),Z4775,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨Z1755,Z5692,Z1755,Z1755⟩,⟨(R u112 Z2375 112),Z6704,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7693 u89 89) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z150,Z3533,(R Z7814 u119 119),Z150⟩,⟨(R u21 Z1103 21),Z4979,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1962,(R Z6065 u99 99),Z1962,Z1962⟩,⟨(R u116 Z2667 116),(R Z6948 u89 89),(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨Z296,Z3761,Z296,Z296⟩,⟨(R Z1359 u74 74),Z5213,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2121,Z6372,Z2121,Z2121⟩,⟨(R Z2942 u89 89),(R (R Z7124 u89 89) u119 119),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z522,Z4192,Z522,Z522⟩,⟨(R u96 Z1601 96),Z5486,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2260 48),(R Z6582 u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3134,Z7372,Z3134,Z3134⟩⟩,⟨⟨(R u77 Z761 77),Z4810,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u51 Z1785 51),Z5766,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2407 48),Z6743,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3327,(R Z7715 u89 89),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z186,Z3616,Z186,Z186⟩,⟨(R Z1146 u85 85),Z5014,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1988,Z6098,Z1988,Z1988⟩,⟨(R (R Z2731 u85 85) u119 119),Z6994,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨Z323,Z3832,Z323,Z323⟩,⟨(R u32 Z1430 32),Z5241,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2164,Z6398,Z2164,Z2164⟩,⟨Z2993,(R Z7144 u99 99),Z2993,Z2993⟩⟩,⟨⟨Z557,Z4733,Z557,Z557⟩,⟨(R u32 Z1640 32),Z5540,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2306,Z6602,Z2306,Z2306⟩,⟨Z3164,(R (R Z7518 u89 89) u119 119),Z3164,Z3164⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4877,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1858 116),Z5837,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2456 48),Z6804,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3386,(R Z7740 u99 99),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3656,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1216 32),Z5070,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),(R Z6156 u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2776,Z7013,Z2776,Z2776⟩⟩,⟨⟨Z357,Z3869,Z357,Z357⟩,⟨(R Z1489 u13 13),Z5417,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2193,(R Z6522 u89 89),Z2193,Z2193⟩,⟨Z3028,(R Z7309 u89 89),Z3028,Z3028⟩⟩,⟨⟨(R Z617 u74 74),Z4752,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1657 96),Z5632,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u77 Z2337 77),Z6644,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3208,Z7543,Z3208,Z3208⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4917,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1911,Z5934,Z1911,Z1911⟩,⟨(R u112 Z2477 112),(R Z6854 u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3434,(R Z7764 u119 119),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3509,(R (R Z7792 u99 99) u119 119),(R u65 Z71 65)⟩,⟨(R u21 Z1050 21),Z4956,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1946,Z6026,Z1946,Z1946⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6896,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z283,Z3719,Z283,Z283⟩,⟨(R u10 Z1315 10),Z5189,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨Z2083,Z6288,Z2083,Z2083⟩,⟨(R Z2861 u52 52),Z7063,(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨(R u10 Z475 10),Z3992,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1560 96),Z5459,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2239 u99 99),Z6565,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u116 Z3092 116),Z7357,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z671,Z4779,Z671,Z671⟩,⟨Z1760,Z5707,Z1760,Z1760⟩,⟨(R u112 Z2385 112),Z6715,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7697 u89 89) u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3555,(R Z7828 u119 119),Z161⟩,⟨Z1121,Z4983,Z1121,Z1121⟩,⟨Z1969,Z6073,Z1969,Z1969⟩,⟨(R u116 Z2671 116),(R Z6955 u119 119),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z300,Z3784,Z300,Z300⟩,⟨(R Z1385 u19 19),Z5217,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2133,Z6381,Z2133,Z2133⟩,⟨Z2962,Z7130,Z2962,Z2962⟩⟩,⟨⟨(R Z533 u9 9),Z4216,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1605 96),Z5492,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2274 112),(R (R Z6587 u99 99) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3141,(R Z7379 u119 119),Z3141,Z3141⟩⟩,⟨⟨Z777,Z4841,Z777,Z777⟩,⟨Z1820,Z5794,Z1820,Z1820⟩,⟨(R u48 Z2411 48),(R Z6768 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3335,(R Z7724 u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3632,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u21 Z1162 21),Z5030,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1993,Z6129,Z1993,Z1993⟩,⟨Z2750,Z6999,Z2750,Z2750⟩⟩,⟨⟨Z334,Z3849,Z334,Z334⟩,⟨(R u96 Z1444 96),Z5259,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2170,(R (R Z6498 u89 89) u99 99),Z2170,Z2170⟩,⟨Z2997,Z7153,Z2997,Z2997⟩⟩,⟨⟨(R Z563 u67 67),Z4737,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1645 96),Z5585,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2318 u13 13),(R Z6616 u119 119),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3182,Z7528,Z3182,Z3182⟩⟩,⟨⟨Z921,Z4903,Z921,Z921⟩,⟨(R u116 Z1864 116),Z5859,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u48 Z2461 48),(R Z6832 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3395,Z7745,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z247,Z3665,Z247,Z247⟩,⟨(R u96 Z1229 96),Z5094,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z6166,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2782,(R Z7018 u119 119),Z2782,Z2782⟩⟩,⟨⟨Z377,Z3873,Z377,Z377⟩,⟨Z1519,Z5427,Z1519,Z1519⟩,⟨Z2204,(R Z6532 u89 89),Z2204,Z2204⟩,⟨Z3035,Z7315,Z3035,Z3035⟩⟩,⟨⟨(R u77 Z648 77),Z4760,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5637,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u77 Z2341 77),Z6650,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3226,Z7549,Z3226,Z3226⟩⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z4921,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨Z1919,Z5958,Z1919,Z1919⟩,⟨(R u112 Z2481 112),Z6862,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3454,(R Z7769 u99 99),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R Z7775 u99 99),(R u65 Z21 65)⟩,⟨(R u116 (R u83 Z1019 83) 116),Z4927,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨Z1925,(R Z5993 u99 99),Z1925,Z1925⟩,⟨(R u112 Z2487 112),Z6876,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z261,Z3675,Z261,Z261⟩,⟨(R u96 Z1241 96),Z5117,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),(R Z6257 u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z2792 51),Z7028,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z386,Z3878,Z386,Z386⟩,⟨(R u32 Z1533 32),Z5434,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2214,Z6540,Z2214,Z2214⟩,⟨(R Z3049 u115 115),(R (R Z7344 u89 89) u99 99),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u77 Z656 77),Z4768,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5662,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2351 48),Z6682,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3253,(R Z7561 u119 119),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3517,Z7798,(R u1 Z99 1)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4961,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1954,Z6045,Z1954,Z1954⟩,⟨(R u113 Z2557 113),(R Z6921 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z3750,Z289,Z289⟩,⟨Z1348,Z5200,Z1348,Z1348⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6362,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2890 u119 119),Z7090,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4060,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u32 Z1576 32),Z5473,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2247 48),(R Z6571 u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3115,(R Z7363 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R Z723 u74 74),Z4799,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u51 Z1771 51),Z5737,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2390 112),(R Z6727 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3318,(R (R Z7703 u89 89) u99 99),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z178,Z3578,(R Z7845 u119 119),Z178⟩,⟨Z1139,Z4989,Z1139,Z1139⟩,⟨Z1974,Z6084,Z1974,Z1974⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z6985 u89 89),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z307,Z3823,Z307,Z307⟩,⟨(R u83 Z1406 83),Z5226,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2144,(R Z6387 u119 119),Z2144,Z2144⟩,⟨(R (R Z2971 u50 50) u57 57),Z7136,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z541,Z4392,Z541,Z541⟩,⟨(R u32 Z1630 32),Z5507,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2285 112),(R Z6594 u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3153,(R Z7392 u119 119),Z3153,Z3153⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4861,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1833,Z5815,Z1833,Z1833⟩,⟨(R u112 Z2431 112),(R Z6775 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3352,(R Z7732 u89 89),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3641,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5058,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2024 u99 99) u119 119),Z6138,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7005 u99 99) u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z347 u67 67),Z3861,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1452 96),Z5286,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2185 u74 74),(R Z6508 u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3006,Z7165,Z3006,Z3006⟩⟩,⟨⟨(R u10 Z569 10),Z4743,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u96 Z1650 96),Z5602,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u77 Z2328 77),Z6636,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3193,(R (R Z7535 u99 99) u119 119),Z3193,Z3193⟩⟩,⟨⟨(R Z931 u81 81),Z4908,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5870,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u48 Z2469 48),(R Z6844 u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3417,Z7751,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3467,(R Z7780 u99 99),(R u65 Z32 65)⟩,⟨(R u116 (R u83 Z1024 83) 116),Z4931,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨Z1931,Z6002,Z1931,Z1931⟩,⟨(R u113 Z2515 113),(R Z6880 u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z270 u2 2),Z3697,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1247 96),Z5132,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z6265,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2796,(R Z7032 u119 119),Z2796,Z2796⟩⟩,⟨⟨Z404,Z3883,Z404,Z404⟩,⟨(R u96 Z1547 96),Z5438,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2227,Z6552,Z2227,Z2227⟩,⟨(R Z3073 u52 52),(R (R Z7349 u89 89) u119 119),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R u77 Z663 77),Z4772,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨Z1750,Z5684,Z1750,Z1750⟩,⟨(R u48 Z2362 48),(R Z6694 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3261 u119 119),(R Z7689 u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z146,Z3525,Z7809,Z146⟩,⟨(R u21 Z1098 21),Z4969,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1958,Z6061,Z1958,Z1958⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6925,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z293,Z3758,Z293,Z293⟩,⟨(R (R Z1356 u74 74) u89 89),Z5209,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2115,(R Z6367 u99 99),Z2115,Z2115⟩,⟨(R u113 Z2930 113),(R (R Z7119 u89 89) u99 99),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z519,Z4080,Z519,Z519⟩,⟨(R u32 Z1582 32),Z5480,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2254 48),(R Z6575 u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7368 u99 99),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z747 u13 13),Z4806,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u51 Z1775 51),Z5750,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2404 48),Z6738,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3323,(R Z7710 u89 89),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z182,Z3613,(R Z7851 u119 119),Z182⟩,⟨(R Z1143 u85 85),Z5002,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1978,Z6090,Z1978,Z1978⟩,⟨(R u113 Z2712 113),(R Z6991 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z315,Z3829,Z315,Z315⟩,⟨(R u32 Z1420 32),Z5237,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u10 Z2151 10),Z6394,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z2988,(R (R Z7141 u99 99) u119 119),Z2988,Z2988⟩⟩,⟨⟨Z548,Z4644,Z548,Z548⟩,⟨(R u32 Z1636 32),Z5534,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2295,(R Z6599 u99 99),Z2295,Z2295⟩,⟨Z3157,(R (R Z7513 u89 89) u99 99),Z3157,Z3157⟩⟩,⟨⟨Z883,Z4870,Z883,Z883⟩,⟨(R Z1844 u52 52),Z5833,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2435 112),(R Z6797 u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3380,(R (R Z7737 u99 99) u119 119),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3647,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1210 32),Z5065,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2028 u99 99) u119 119),Z6151,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z2770,Z7009,Z2770,Z2770⟩⟩,⟨⟨Z353,Z3865,Z353,Z353⟩,⟨(R u21 Z1471 21),Z5342,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2189,(R (R Z6518 u89 89) u119 119),Z2189,Z2189⟩,⟨Z3018,(R Z7169 u119 119),Z3018,Z3018⟩⟩,⟨⟨(R Z612 u74 74),Z4749,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1654 96),Z5610,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2333,(R Z6640 u119 119),Z2333,Z2333⟩,⟨Z3205,Z7539,Z3205,Z3205⟩⟩,⟨⟨(R u83 Z967 83),Z4913,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1900,Z5883,Z1900,Z1900⟩,⟨(R u112 Z2474 112),(R Z6851 u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3424,Z7761,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3493,(R Z7789 u99 99),(R u65 Z65 65)⟩,⟨(R u116 Z1030 116),Z4936,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1941,(R Z6016 u119 119),Z1941,Z1941⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6891,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z277,Z3704,Z277,Z277⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5157,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),(R Z6280 u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u51 Z2806 51),(R Z7057 u89 89),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3976,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u96 Z1557 96),Z5442,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2236 u99 99),Z6558,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u116 Z3080 116),(R Z7353 u99 99),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u77 Z668 77),Z4776,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨Z1756,Z5697,Z1756,Z1756⟩,⟨(R u112 Z2376 112),Z6708,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7694 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z158,Z3536,(R Z7823 u119 119),Z158⟩,⟨(R u21 Z1105 21),Z4980,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1963,(R Z6066 u99 99),Z1963,Z1963⟩,⟨(R u116 Z2668 116),(R Z6950 u99 99),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z297,Z3762,Z297,Z297⟩,⟨Z1360,Z5214,Z1360,Z1360⟩,⟨Z2122,Z6373,Z2122,Z2122⟩,⟨Z2946,(R Z7125 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z529,Z4196,Z529,Z529⟩,⟨(R u96 Z1602 96),Z5487,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2261 48),(R Z6584 u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3137,(R Z7373 u119 119),Z3137,Z3137⟩⟩,⟨⟨(R u77 Z764 77),Z4817,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R Z1787 u33 33),Z5785,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2408 48),(R Z6744 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3328,(R Z7716 u89 89),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z187,Z3618,Z187,Z187⟩,⟨Z1147,Z5015,Z1147,Z1147⟩,⟨Z1989,Z6106,Z1989,Z1989⟩,⟨Z2734,Z6996,Z2734,Z2734⟩⟩,⟨⟨Z326,Z3842,Z326,Z326⟩,⟨(R u32 Z1431 32),Z5250,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2165,Z6400,Z2165,Z2165⟩,⟨Z2994,(R Z7148 u119 119),Z2994,Z2994⟩⟩,⟨⟨(R Z559 u67 67),Z4734,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1642 32),Z5541,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2307,Z6609,Z2307,Z2307⟩,⟨Z3176,(R Z7522 u99 99),Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4883,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1859,Z5848,Z1859,Z1859⟩,⟨(R u48 Z2457 48),Z6805,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3392,Z7741,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3658,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u32 Z1218 32),Z5072,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),Z6158,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2779,Z7014,Z2779,Z2779⟩⟩,⟨⟨Z359,Z3870,Z359,Z359⟩,⟨(R u77 Z1502 77),Z5418,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2199,(R Z6524 u89 89),Z2199,Z2199⟩,⟨Z3029,(R Z7311 u99 99),Z3029,Z3029⟩⟩,⟨⟨(R u77 Z645 77),Z4754,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u96 Z1658 96),Z5634,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2338,Z6646,Z2338,Z2338⟩,⟨Z3210,Z7544,Z3210,Z3210⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4918,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1913,Z5954,Z1913,Z1913⟩,⟨(R u112 Z2478 112),(R Z6855 u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3437,(R Z7765 u119 119),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3510,(R (R Z7793 u99 99) u119 119),(R Z87 u74 74)⟩,⟨(R u21 Z1056 21),Z4957,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1948,Z6029,Z1948,Z1948⟩,⟨(R u113 Z2553 113),(R Z6897 u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z284,Z3733,Z284,Z284⟩,⟨Z1316,Z5192,Z1316,Z1316⟩,⟨Z2084,Z6290,Z2084,Z2084⟩,⟨(R Z2865 u52 52),(R Z7064 u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u10 Z478 10),Z3996,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1561 96),Z5460,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2240 u99 99),Z6566,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3101,(R Z7358 u119 119),Z3101,Z3101⟩⟩,⟨⟨(R Z695 u13 13),Z4780,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1761,Z5728,Z1761,Z1761⟩,⟨(R u112 Z2386 112),(R Z6720 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7698 u89 89) u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3557,(R Z7829 u119 119),(R Z162 u2 2)⟩,⟨Z1133,Z4984,Z1133,Z1133⟩,⟨Z1970,Z6074,Z1970,Z1970⟩,⟨(R u116 Z2672 116),Z6956,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z302,Z3810,Z302,Z302⟩,⟨(R u83 Z1394 83),Z5218,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2134,Z6382,Z2134,Z2134⟩,⟨Z2965,Z7132,Z2965,Z2965⟩⟩,⟨⟨(R Z534 u9 9),Z4220,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1606 96),Z5493,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2275 112),(R (R Z6588 u99 99) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3145,Z7380,Z3145,Z3145⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4843,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1822,Z5795,Z1822,Z1822⟩,⟨Z2427,Z6769,Z2427,Z2427⟩,⟨Z3337,(R Z7726 u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3633,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u21 Z1164 21),Z5042,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1996,Z6130,Z1996,Z1996⟩,⟨Z2754,Z7000,Z2754,Z2754⟩⟩,⟨⟨Z335,Z3854,Z335,Z335⟩,⟨(R u96 Z1445 96),Z5261,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2176,(R (R Z6499 u89 89) u99 99),Z2176,Z2176⟩,⟨Z2998,(R Z7154 u119 119),Z2998,Z2998⟩⟩,⟨⟨(R Z564 u67 67),Z4738,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1646 96),Z5591,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2319 u13 13),Z6618,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3184,Z7529,Z3184,Z3184⟩⟩,⟨⟨Z923,Z4904,Z923,Z923⟩,⟨(R Z1866 u99 99),Z5862,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u48 Z2462 48),(R (R Z6835 u89 89) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3397,Z7746,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z249,Z3666,Z249,Z249⟩,⟨(R u96 Z1232 96),Z5096,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z6238,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2783,Z7019,Z2783,Z2783⟩⟩,⟨⟨Z378,Z3874,Z378,Z378⟩,⟨(R u32 Z1520 32),Z5430,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2205,(R Z6533 u99 99),Z2205,Z2205⟩,⟨Z3041,(R Z7316 u119 119),Z3041,Z3041⟩⟩,⟨⟨(R u77 Z650 77),Z4761,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨Z1712,Z5648,Z1712,Z1712⟩,⟨Z2342,Z6652,Z2342,Z2342⟩,⟨Z3234,Z7551,Z3234,Z3234⟩⟩,⟨⟨(R Z1015 u52 52),Z4922,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1920,Z5974,Z1920,Z1920⟩,⟨(R u112 Z2482 112),(R Z6865 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3455,(R Z7771 u99 99),Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37479 ok37479)
