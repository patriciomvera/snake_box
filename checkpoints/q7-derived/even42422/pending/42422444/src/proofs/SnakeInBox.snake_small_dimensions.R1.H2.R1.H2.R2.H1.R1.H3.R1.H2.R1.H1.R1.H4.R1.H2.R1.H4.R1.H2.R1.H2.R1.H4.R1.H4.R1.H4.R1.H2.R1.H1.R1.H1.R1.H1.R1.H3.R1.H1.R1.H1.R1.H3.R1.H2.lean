import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s23434 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 963880279876485192) (lf 1138823) (lf 1138823)) (node (lf 3825639449) (lf 882782497342128140) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 909818391576526886) (lf 14564368585) (lf 14564368585)) (lf 3490077)) (node (node (lf 7600842271574581174406) (lf 10805755926) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 855787295642878112) (lf 129751902421006) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1827033) (lf 1044950569250865202) (lf 1827033) (lf 1827033)) (lf 3342697)) (node (node (lf 15944730714125) (lf 693631310173929480) (lf 15944730714125) (lf 15944730714125)) (node (lf 8043708269824413548682) (lf 15570108436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1080994218401956012) (lf 7600770210677578252312)) (node (node (lf 128104984289447) (lf 945847186716147720) (lf 128104984289447) (lf 128104984289447)) (node (lf 185823505596499) (lf 891795196973989910) (lf 185823505596499) (lf 185823505596499)) (lf 136905775456441) (lf 7600842271570151194654))) (node (node (node (lf 13355835527) (lf 108862456250376) (lf 13355835527) (lf 13355835527)) (node (lf 138001394393243) (lf 9076473701182937939980) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003542139083) (lf 115461874925636) (lf 138003542139083) (lf 138003542139083)) (lf 3375425)) (node (node (lf 29139004497941) (lf 11141390374) (lf 29139004497941) (lf 29139004497941)) (node (lf 179225630408775) (lf 8560199055398266290190) (lf 179225630408775) (lf 179225630408775)) (node (lf 133056612319426) (lf 1062960570116702282) (lf 133056612319426) (lf 133056612319426)) (lf 3252619)) (node (node (lf 87421577519247) (lf 882783596853706760) (lf 87421577519247) (lf 87421577519247)) (node (lf 130306960629963) (lf 1044942872669356052) (lf 130306960629963) (lf 130306960629963)) (lf 132506990543024) (lf 6420178592157042720796)) (node (node (lf 105015105872015) (lf 107756703334408) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135043605) (lf 1107967979624972310) (lf 64327135043605) (lf 64327135043605)) (lf 16846332125) (lf 8043618172535514284062))) (node (node (node (lf 13624369291) (lf 1107974028415385612) (lf 13624369291) (lf 13624369291)) (node (lf 12685058221) (lf 882782497342373900) (lf 12685058221) (lf 12685058221)) (node (lf 6241869901) (lf 127556905664586) (lf 6241869901) (lf 6241869901)) (lf 3195211)) (node (node (lf 100615985488019) (lf 108862456250418) (lf 100615985488019) (lf 100615985488019)) (node (lf 57729259987013) (lf 891795194289242132) (lf 57729259987013) (lf 57729259987013)) (lf 128108608430249) (lf 878304192522305566)) (node (node (lf 270361) (lf 129749619998728) (lf 270361) (lf 270361)) (node (lf 61028197523471) (lf 1126027458379579412) (lf 61028197523471) (lf 61028197523471)) (lf 16712114389) (lf 6862963500321660567580)) (node (node (lf 16174686381) (lf 1107993268392067080) (lf 16174686381) (lf 16174686381)) (node (lf 47834326425623) (lf 891797393312727066) (lf 47834326425623) (lf 47834326425623)) (lf 3252619) (lf 7379481348182792060968))) (node (node (node (lf 25840603766799) (lf 88520752545812) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819292319) (lf 82472901722126) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 15838593132) (lf 8523604059) (lf 8523604059)) (lf 3408225)) (node (node (lf 32437673631771) (lf 1098987171535028294) (lf 32437673631771) (lf 32437673631771)) (node (lf 1044953874296258756) (lf 1107970178647539732) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 8255266891) (lf 7379481334988652527632)) (node (node (lf 127005338443943) (lf 1125982378402168840) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436448785) (lf 10066739222) (lf 5436448785) (lf 5436448785)) (lf 135805189939383) (lf 9150422815860589019164)) (node (node (lf 65424633258023) (lf 135247849963528) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976533143) (lf 107763280150566) (lf 122609976533143) (lf 122609976533143)) (lf 3211543) (lf 8043618184630142189620)))) (node (node (node (node (lf 1597579) (lf 134151224172660) (lf 1597579) (lf 1597579)) (node (lf 12416639145) (lf 1062926485121302540) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 13153894450) (lf 14564270233) (lf 14564270233)) (lf 3326247)) (node (node (lf 82209907429036952849072140) (lf 909815645481811990) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1728707) (lf 137448483930126) (lf 1728707) (lf 1728707)) (node (lf 1810641) (lf 135247849963570) (lf 1810641) (lf 1810641)) (lf 3211631)) (node (node (lf 51129237069837) (lf 882782497342062600) (lf 51129237069837) (lf 51129237069837)) (node (lf 1679437) (lf 16509747220) (lf 1679437) (lf 1679437)) (lf 69826438094895) (lf 7379454317788934766616)) (node (node (lf 1044936280432255142) (lf 1125991174495322120) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 133605361361107) (lf 8707773012386257649686) (lf 133605361361107) (lf 133605361361107)) (lf 1121530463204868280) (lf 7822230222052832739358))) (node (node (node (lf 891803995751956615) (lf 10805428232) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1126004373065261210) (lf 747674507313201164) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245066907) (lf 134153572876356) (lf 122610245066907) (lf 122610245066907)) (lf 3506497)) (node (node (lf 46732801155093) (lf 1044926383820439590) (lf 46732801155093) (lf 46732801155093)) (node (lf 127007486189767) (lf 945833994456023054) (lf 127007486189767) (lf 127007486189767)) (lf 16577781959) (lf 3449251)) (node (node (lf 122608365592731) (lf 1044913185854963720) (lf 122608365592731) (lf 122608365592731)) (node (lf 114912724033677) (lf 1126007667169984532) (lf 114912724033677) (lf 114912724033677)) (lf 16846332147) (lf 7379409283991684235292)) (node (node (lf 104465417232526) (lf 127550328553480) (lf 104465417232526) (lf 104465417232526)) (node (lf 134704738771155) (lf 7305658335394219212826) (lf 134704738771155) (lf 134704738771155)) (lf 137455329968348) (lf 7600959365160463040542))) (node (node (node (lf 24740957921293) (lf 747686058359308302) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548461) (lf 9224254819355742208012) (lf 1548461) (lf 1548461)) (node (lf 14832853205) (lf 135253487173706) (lf 14832853205) (lf 14832853205)) (lf 3342667)) (node (node (lf 7896026205551489900690) (lf 135250735710258) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 99135754527527676485877768) (lf 1098960780235292692) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136904835670185) (lf 1080973874818842696)) (node (node (lf 1319065) (lf 137447140917256) (lf 1319065) (lf 1319065)) (node (lf 114912858267791) (lf 1126034055449444372) (lf 114912858267791) (lf 114912858267791)) (lf 1117027414004367540) (lf 8043564128240474112028)) (node (node (lf 168228903354419) (lf 945866977925742600) (lf 168228903354419) (lf 168228903354419)) (node (lf 135804250415315) (lf 1107970178647736346) (lf 135804250415315) (lf 135804250415315)) (lf 3449251) (lf 7600959370658021179432))) (node (node (node (lf 1216014783430770703) (lf 10804936724) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 499761) (lf 84671925010446) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 16375513198) (lf 14967070927) (lf 14967070927)) (lf 3514795)) (node (node (lf 1270064576834273307) (lf 1098989370558283850) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 50033081294923) (lf 891803990382395412) (lf 50033081294923) (lf 50033081294923)) (lf 137454793089226) (lf 7896026197850478526480)) (node (node (lf 819750800968704134) (lf 882790193923571720) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14027448521) (lf 115458787917846) (lf 14027448521) (lf 14027448521)) (lf 9150697582724241866934) (lf 8043735265026314502172)) (node (node (lf 135802102669479) (lf 78074720927756) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 11140972582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375385) (lf 7896107283534492270646)))) (node (node (node (node (lf 172041) (lf 10804690952) (lf 172041) (lf 172041)) (node (lf 12416622745) (lf 1125976880844013580) (lf 12416622745) (lf 12416622745)) (node (lf 67626206978075) (lf 15570108466) (lf 67626206978075) (lf 67626206978075)) (lf 3391789)) (node (node (lf 114908697059469) (lf 10805788698) (lf 114908697059469) (lf 114908697059469)) (node (lf 954875284611965122) (lf 1107963581577969678) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1712289) (lf 9003056050843736145988) (lf 1712289) (lf 1712289)) (lf 3457393)) (node (node (lf 990895282853224602) (lf 1098955282677071880) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 100344827939109294114947084) (lf 111055640870932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856946281) (lf 7822257240352062128152)) (node (node (lf 15906250925) (lf 13556596744) (lf 15906250925) (lf 15906250925)) (node (lf 8043744303020015894674) (lf 8707809041183276679190) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13946306040904549089338) (lf 7600878300367170224158))) (node (node (node (lf 22541666230281) (lf 725157614727577612) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094124077) (lf 108861046964236) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 115462009143366) (lf 120410684874907) (lf 120410684874907)) (lf 3211591)) (node (node (lf 30238650343447) (lf 13288874054) (lf 30238650343447) (lf 30238650343447)) (node (lf 127008023109831) (lf 9224434964440348983310) (lf 127008023109831) (lf 127008023109831)) (lf 66528037642313) (lf 3219847)) (node (node (lf 122608365592719) (lf 1125977980355592200) (lf 122608365592719) (lf 122608365592719)) (node (lf 8707854109071898132676) (lf 1044946171204288532) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16846315731) (lf 7895918118056491204636)) (node (node (lf 3288670225) (lf 135247849472008) (lf 3288670225) (lf 3288670225)) (node (lf 134704738771141) (lf 107762474844186) (lf 134704738771141) (lf 134704738771141)) (lf 69827243729007) (lf 7896134291938117009438))) (node (node (node (lf 112711552868493) (lf 891801246435426318) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228341807) (lf 9529622542) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 14093762642) (lf 14832804045) (lf 14832804045)) (lf 3227987)) (node (node (lf 13745439023113) (lf 1044942876494856260) (lf 13745439023113) (lf 13745439023113)) (node (lf 128106595147973) (lf 10334978068) (lf 128106595147973) (lf 128106595147973)) (lf 1117020816129196200) (lf 5829873768000938803216)) (node (node (lf 1409192) (lf 882787994900283400) (lf 1409192) (lf 1409192)) (node (lf 122609439662223) (lf 7231817313704694988822) (lf 122609439662223) (lf 122609439662223)) (lf 66528440148023) (lf 6863008536317934354460)) (node (node (lf 64324987412501) (lf 1044950569250865160) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415255) (lf 9076689881661633511450) (lf 135804250415255) (lf 135804250415255)) (lf 3211535) (lf 8043618180232095678508))) (node (node (node (lf 96217938911371) (lf 115459526115348) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564849) (lf 9076545759876487626766) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 137455329034356) (lf 14966972575) (lf 14966972575)) (lf 3228003)) (node (node (lf 102815008776331) (lf 1126015366369067090) (lf 102815008776331) (lf 102815008776331)) (node (lf 1486246157188956235) (lf 1098969576328445972) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 1639370194860736556) (lf 9150539902853831098384)) (node (node (lf 1035927981531652230) (lf 1062934181702746120) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16174948557) (lf 134150485868566) (lf 16174948557) (lf 16174948557)) (lf 66528440393833) (lf 6862945487022662680606)) (node (node (lf 135801968320663) (lf 7453124193896525578252) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 891803990382493734) (lf 5973385289) (lf 5973385289)) (lf 3490073) (lf 8043708259921224646714)))) (node (node (node (node (lf 565269) (lf 10804936712) (lf 565269) (lf 565269)) (node (lf 16711622809) (lf 7748308127873434304524) (lf 16711622809) (lf 16711622809)) (node (lf 67626072629275) (lf 16509747250) (lf 67626072629275) (lf 67626072629275)) (lf 3309875)) (node (node (lf 14161207443) (lf 1062938033081122842) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 882783599672721422) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 909835983762571334) (lf 1990887) (lf 1990887)) (lf 3178869)) (node (node (lf 34636696870935) (lf 675618010907656200) (lf 34636696870935) (lf 34636696870935)) (node (lf 114912724082829) (lf 134148203626516) (lf 114912724082829) (lf 114912724082829)) (lf 111225898279995991730552880) (lf 7896107267041817853976)) (node (node (lf 1062952877965025420) (lf 901128) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1744981) (lf 1062931982814380054) (lf 1744981) (lf 1744981)) (lf 138005018534075) (lf 7527109338470707314718))) (node (node (node (lf 10403029131) (lf 88520081686540) (lf 10403029131) (lf 10403029131)) (node (lf 12685107381) (lf 9396142092) (lf 12685107381) (lf 12685107381)) (node (lf 8191345281055680184474) (lf 134153707094086) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3342663)) (node (node (lf 1252030385236410391) (lf 15839010924) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8486430125394151096454) (lf 747680004065902612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1621361844068098088) (lf 3416479)) (node (node (lf 8191210140627843072142) (lf 107756703088648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1695823) (lf 1126010965704917012) (lf 1695823) (lf 1695823)) (lf 204517216788532) (lf 711654511487467548)) (node (node (lf 11879702673) (lf 1044942872669356040) (lf 11879702673) (lf 11879702673)) (node (lf 1098999269854716114) (lf 10335666202) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1056889) (lf 8855419026968287068190))) (node (node (node (lf 918828891648401546) (lf 1062938032275816462) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819325111) (lf 909805195020632078) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 129757942218856) (lf 14832738461) (lf 14832738461)) (lf 3391829)) (node (node (lf 101165808427158) (lf 1107993271278157892) (lf 101165808427158) (lf 101165808427158)) (node (lf 128107668906181) (lf 909811792090447892) (lf 128107668906181) (lf 128107668906181)) (lf 8255283307) (lf 7379409277394614468624)) (node (node (lf 161631296618535) (lf 1062931982679457800) (lf 161631296618535) (lf 161631296618535)) (node (lf 999913480378728590) (lf 9002704744784033169430) (lf 999913480378728590) (lf 999913480378728590)) (lf 1684415537855774774) (lf 7600896313666168111132)) (node (node (lf 16443220149) (lf 1099008059235991560) (lf 16443220149) (lf 16443220149)) (node (lf 135804116164807) (lf 9003074042152501477402) (lf 135804116164807) (lf 135804116164807)) (lf 3440913) (lf 7600959373956556062766))) (node (node (node (lf 6420178585566483398790) (lf 135250735710228) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548449) (lf 108861181181966) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 107759522054194) (lf 761937) (lf 761937)) (lf 3178857)) (node (node (lf 8043618172539944263826) (lf 135250735710318) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 113813212455051) (lf 13153894420) (lf 113813212455051) (lf 113813212455051)) (lf 16175177933) (lf 7822122132363240767512)) (node (node (lf 10920940896786848227336) (lf 91262820859912) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 16174948497) (lf 7453376400973216923670) (lf 16174948497) (lf 16174948497)) (lf 113643749955257345633878072) (lf 8043555122140730982430)) (node (node (lf 1107986675685179542) (lf 9076437672385918910476) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564384981) (lf 9002893904764476096550) (lf 14564384981) (lf 14564384981)) (lf 3293467) (lf 981886981804605498))))) (node (node (node (node (node (lf 1204359) (lf 10805583880) (lf 1204359) (lf 1204359)) (node (lf 3825541145) (lf 891789696731086860) (lf 3825541145) (lf 3825541145)) (node (lf 16711885013) (lf 9224281855247157641254) (lf 16711885013) (lf 16711885013)) (lf 3211559)) (node (node (lf 7600842271574514024582) (lf 88520752775190) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1614019) (lf 9530359822) (lf 1614019) (lf 1614019)) (node (lf 1827025) (lf 1062964968028782642) (lf 1827025) (lf 1827025)) (lf 3178861)) (node (node (lf 33537051025429) (lf 747674506507681800) (lf 33537051025429) (lf 33537051025429)) (node (lf 8634004080183119200394) (lf 15838576660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 69826572574799) (lf 7822131139562495524888)) (node (node (lf 128105521160359) (lf 91266847391752) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410953392339) (lf 9002902903167637831702) (lf 120410953392339) (lf 120410953392339)) (lf 1121531563521933528) (lf 8043564129339985739806))) (node (node (node (lf 11208417415) (lf 111061479538696) (lf 11208417415) (lf 11208417415)) (node (lf 138001528610971) (lf 6125012663782550487052) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733373595) (lf 127556503011396) (lf 121510733373595) (lf 121510733373595)) (lf 3408193)) (node (node (lf 46731190542357) (lf 882796797234806822) (lf 46731190542357) (lf 46731190542357)) (node (lf 179226167279687) (lf 8707773007988211138574) (lf 179226167279687) (lf 179226167279687)) (node (lf 16577798375) (lf 9224434997425697816650) (lf 16577798375) (lf 16577798375)) (lf 3277175)) (node (node (lf 105014032031895) (lf 891790796242665480) (lf 105014032031895) (lf 105014032031895)) (node (lf 121509793849485) (lf 107759522054164) (lf 121509793849485) (lf 121509793849485)) (lf 132506722107568) (lf 6641539521041959993372)) (node (node (lf 855780697969049742) (lf 108856349179912) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 102762974726248130400632852) (lf 91269800181786) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846332093) (lf 8855274911780210950174))) (node (node (node (lf 909811796654784651) (lf 1125988426924900364) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 12685058205) (lf 1044912086343630860) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 129755928952906) (lf 6241869853) (lf 6241869853)) (lf 3244363)) (node (node (lf 118209782145171) (lf 115459526115378) (lf 118209782145171) (lf 118209782145171)) (node (lf 40136939708425) (lf 909809593067159572) (lf 40136939708425) (lf 40136939708425)) (lf 136905372803273) (lf 900827139535339566)) (node (node (lf 270353) (lf 7382138888) (lf 270353) (lf 270353)) (node (lf 61029271330831) (lf 1108015258624950292) (lf 61029271330831) (lf 61029271330831)) (lf 16712114357) (lf 8043555121041219354652)) (node (node (lf 11879653521) (lf 1126007667169984520) (lf 11879653521) (lf 11879653521)) (node (lf 65426781003799) (lf 1044919782925025306) (lf 65426781003799) (lf 65426781003799)) (lf 3285391) (lf 7600842277067709333544))) (node (node (node (lf 43432789811215) (lf 88521021014036) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819226783) (lf 7231799294908138962958) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 134156257230956) (lf 6376087583) (lf 6376087583)) (lf 3440993)) (node (node (lf 50029859676187) (lf 1126008769299300422) (lf 50029859676187) (lf 50029859676187)) (node (lf 1044953874766045382) (lf 11140382740) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 16846266603) (lf 7600842263873569800208)) (node (node (lf 127005875314855) (lf 747682203089190920) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416017) (lf 107762206408726) (lf 5436416017) (lf 5436416017)) (lf 1117028513516142806) (lf 837755301054070812)) (node (node (lf 65424633258007) (lf 1126034055449444360) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 108862791794726) (lf 135804116066455) (lf 135804116066455)) (lf 3277079) (lf 8855392017465150701620)))) (node (node (node (node (lf 1597587) (lf 137449759055994) (lf 1597587) (lf 1597587)) (node (lf 12416639129) (lf 76973196083212) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 13288128562) (lf 16711884953) (lf 16711884953)) (lf 3424553)) (node (node (lf 82209907429036952849072136) (lf 1044923634303172630) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1613893) (lf 882783596854001678) (lf 1613893) (lf 1613893)) (node (lf 1810593) (lf 137447141654578) (lf 1810593) (lf 1810593)) (lf 3244399)) (node (node (lf 85837127663781805736230924) (lf 945832893064773640) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 59928551710789) (lf 16778215444) (lf 59928551710789) (lf 59928551710789)) (lf 13503584177088541573198) (lf 7600842268271616311320)) (node (node (lf 1417261) (lf 409608) (lf 1417261) (lf 1417261)) (node (lf 133605361377491) (lf 909809595483504662) (lf 133605361377491) (lf 133605361377491)) (lf 2056315) (lf 8043591150937750011934))) (node (node (node (lf 1677860873) (lf 134151224066056) (lf 1677860873) (lf 1677860873)) (node (lf 137451571470490) (lf 7231871351402665394188) (lf 137451571470490) (lf 137451571470490)) (node (lf 138003676356811) (lf 135253084520516) (lf 138003676356811) (lf 138003676356811)) (lf 3522881)) (node (node (lf 46732801187861) (lf 1062940782329954342) (lf 46732801187861) (lf 46732801187861)) (node (lf 113812943986823) (lf 1044913186258354190) (lf 113812943986823) (lf 113812943986823)) (lf 16577781927) (lf 3506553)) (node (node (lf 105014031999119) (lf 78072707661832) (lf 105014031999119) (lf 105014031999119)) (node (lf 130306960629957) (lf 909835981346619412) (lf 130306960629957) (lf 130306960629957)) (lf 16443662547) (lf 7526983236581629083676)) (node (node (lf 855780697969049742) (lf 129749620244488) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121510330785989) (lf 747682207921127450) (lf 121510330785989) (lf 121510330785989)) (lf 137455329837244) (lf 7896107270340352737310))) (node (node (node (lf 42333143965709) (lf 10805690382) (lf 42333143965709) (lf 42333143965709)) (node (lf 1548445) (lf 9076707888363561631756) (lf 1548445) (lf 1548445)) (node (lf 14832853197) (lf 137452510462026) (lf 14832853197) (lf 14832853197)) (lf 3391821)) (node (node (lf 7896026202252887867526) (lf 891820489163980868) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99135754527527676485861384) (lf 1107967979624251412) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1117024664621465800) (lf 5756068777307456864272)) (node (node (lf 1319057) (lf 747680004065902600) (lf 1319057) (lf 1319057)) (node (lf 122609439695047) (lf 6125012669280108625942) (lf 122609439695047) (lf 122609439695047)) (lf 2023543) (lf 6862999529118679597084)) (node (node (lf 168229171789875) (lf 1062960569982205960) (lf 168229171789875) (lf 168229171789875)) (node (lf 119311441748119) (lf 7748515301152875118618) (lf 119311441748119) (lf 119311441748119)) (lf 3482023) (lf 7822320299542938452008))) (node (node (node (lf 96216999387271) (lf 107762944606228) (lf 96216999387271) (lf 96216999387271)) (node (lf 96718788214909369626001440) (lf 91268994875406) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 16509747310) (lf 14967070879) (lf 14967070879)) (lf 3539297)) (node (node (lf 1270064576834289691) (lf 1107996569813041226) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 58829979623499) (lf 909818389160312852) (lf 58829979623499) (lf 58829979623499)) (lf 1941613) (lf 8043618164838932889616)) (node (node (lf 1035927981531660455) (lf 909811792090447880) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16174948559) (lf 127553416003606) (lf 16174948559) (lf 16174948559)) (lf 1117028512710705334) (lf 8855419025868775440412)) (node (node (lf 105015642742935) (lf 639588116256112652) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 135251071254566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3408153) (lf 7896134305132256542774)))) (node (node (node (node (lf 565257) (lf 88520752545800) (lf 565257) (lf 565257)) (node (lf 16711622837) (lf 6124994649384040972300) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694859) (lf 15838576690) (lf 67626072694859) (lf 67626072694859)) (lf 3162419)) (node (node (lf 936845490254913678) (lf 882794047985975322) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 112163609419970) (lf 7305793436785970806798) (lf 112163609419970) (lf 112163609419970)) (node (lf 999920078052524192) (lf 9224434994127162933316) (lf 999920078052524192) (lf 999920078052524192)) (lf 3482023)) (node (node (lf 990895282853224588) (lf 1107962482066030600) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 100344827939109294114897932) (lf 127550328553492) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129722695761) (lf 8043618169236979400728)) (node (node (lf 12684992653) (lf 14093533192) (lf 12684992653) (lf 12684992653)) (node (lf 8929188018558074372242) (lf 945838392502534166) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16846315739) (lf 7896026205547059920926))) (node (node (node (lf 40133852274697) (lf 88520081440780) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094124061) (lf 111060070252556) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855771) (lf 127556637229126) (lf 138003407855771) (lf 138003407855771)) (lf 3227975)) (node (node (lf 47830836387863) (lf 13557309514) (lf 47830836387863) (lf 47830836387863)) (node (lf 127007486173319) (lf 1107963581578461198) (lf 127007486173319) (lf 127007486173319)) (lf 66528037642281) (lf 3244411)) (node (node (lf 8191075032088930599054) (lf 91262015406088) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8117504253868195217548) (lf 1062960569982205972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007157) (lf 8043492070646436053020)) (node (node (lf 7583703057) (lf 137447141163016) (lf 7583703057) (lf 7583703057)) (node (lf 134705007206597) (lf 108861986488346) (lf 134705007206597) (lf 134705007206597)) (lf 115457138711704186634616894) (lf 8043708244528061857822))) (node (node (node (lf 112711552966797) (lf 909815644944941070) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228341791) (lf 78068681179150) (lf 4228341791) (lf 4228341791)) (node (lf 1810645) (lf 134154512400466) (lf 1810645) (lf 1810645)) (lf 3277139)) (node (node (lf 84628054252200188107210772) (lf 1062957275004371012) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 128107132035271) (lf 84665750994964) (lf 128107132035271) (lf 128107132035271)) (lf 1117024664621220008) (lf 6862891436130552741904)) (node (node (lf 1474728) (lf 909809593067159560) (lf 1474728) (lf 1474728)) (node (lf 999913480378728646) (lf 8559982887014198624278) (lf 999913480378728646) (lf 999913480378728646)) (lf 1684415537923154006) (lf 8043600157037493141532)) (node (node (lf 93091568025198314593337364) (lf 115456103563272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631495) (lf 9003056027753991962650) (lf 122609976631495) (lf 122609976631495)) (lf 3244303) (lf 6863008546213539004462))) (node (node (node (lf 113810124955787) (lf 127554154201108) (lf 113810124955787) (lf 113810124955787)) (node (lf 1564833) (lf 9224119712466432475150) (lf 1564833) (lf 1564833)) (node (lf 1004422578034032798) (lf 137455463252086) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3260771)) (node (node (lf 120407194820747) (lf 127554154250344) (lf 120407194820747) (lf 120407194820747)) (node (lf 1486246157188972619) (lf 1107976775717404692) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 132507057873069) (lf 5829873772398985314328)) (node (node (lf 1384489) (lf 84669777526792) (lf 1384489) (lf 1384489)) (node (lf 14027432081) (lf 135249997512726) (lf 14027432081) (lf 14027432081)) (lf 66528440295513) (lf 7895963155152276619294)) (node (node (lf 855785096552431766) (lf 7748272099076415275020) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973385241) (lf 91266847490086) (lf 5973385241) (lf 5973385241)) (lf 3522841) (lf 8043735281518988918842)))) (node (node (node (node (lf 1170973287853948936) (lf 107756703195144) (lf 1170973287853948936) (lf 1170973287853948936)) (node (lf 1531963) (lf 8559964867118130970636) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 16778215474) (lf 121510733439179) (lf 121510733439179)) (lf 3326259)) (node (node (lf 14161240211) (lf 88521021702170) (lf 14161240211) (lf 14161240211)) (node (lf 47834058006599) (lf 9002893891570336563214) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 9002920943954426413126) (lf 1892547) (lf 1892547)) (lf 3277173)) (node (node (lf 52228882915351) (lf 747675606019325960) (lf 52228882915351) (lf 52228882915351)) (node (lf 121509793849541) (lf 135247849472020) (lf 121509793849541) (lf 121509793849541)) (lf 111225898279994892218925104) (lf 7896134288639582126104)) (node (node (lf 1433647) (lf 16375513096) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 9003074039953478221846) (lf 64327135158341) (lf 64327135158341)) (lf 138004481663163) (lf 7600896314765679738910))) (node (node (node (lf 13624254603) (lf 909815644810723340) (lf 13624254603) (lf 13624254603)) (node (lf 12685107373) (lf 134149814779916) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 135253218738246) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424585)) (node (node (lf 1252047977422454807) (lf 1319022) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8486466154191170060422) (lf 10066509844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1621357445551554600) (lf 3359103)) (node (node (lf 1318945) (lf 108856348934152) (lf 1318945) (lf 1318945)) (node (lf 61028197556295) (lf 1044950569250865172) (lf 61028197556295) (lf 61028197556295)) (lf 1675405039931916340) (lf 6862945485923151052828)) (node (node (lf 16174686383) (lf 1062957271447273480) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269854716100) (lf 134150754304026) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1056881) (lf 9150566932148176764958))) (node (node (node (lf 918828892453707914) (lf 88520216395790) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12819325103) (lf 78072707710990) (lf 12819325103) (lf 12819325103)) (node (lf 1810589) (lf 15570157672) (lf 1810589) (lf 1810589)) (lf 3539285)) (node (node (lf 118757994471574) (lf 909835987185123398) (lf 118757994471574) (lf 118757994471574)) (node (lf 8560262142083443769540) (lf 1044919782924828692) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315742795) (lf 8043492064049366286352)) (node (node (lf 161631833489447) (lf 82470754238472) (lf 161631833489447) (lf 161631833489447)) (node (lf 999913480378695822) (lf 9076491721079005593622) (lf 999913480378695822) (lf 999913480378695822)) (lf 136905775538359) (lf 7822257242551085383708)) (node (node (lf 134153036562613) (lf 1108015258624950280) (lf 134153036562613) (lf 134153036562613)) (node (lf 118211661586583) (lf 9076861018447473901594) (lf 118211661586583) (lf 118211661586583)) (lf 3457297) (lf 9150485876150976970798))) (node (node (node (lf 7600770206283894702214) (lf 137449758998548) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1515697) (lf 111060204470286) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 1107993268392067122) (lf 1056857) (lf 1056857)) (lf 3211625)) (node (node (lf 8043618172539944263818) (lf 1108019659557224564) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 129207314784459) (lf 13288128532) (lf 129207314784459) (lf 129207314784459)) (lf 16175177901) (lf 8043483061248158040088)) (node (node (lf 11879653543) (lf 882796790993436680) (lf 11879653543) (lf 11879653543)) (node (lf 1728595) (lf 7748524306153106620438) (lf 1728595) (lf 1728595)) (lf 136905775554793) (lf 6715398556030482104350)) (node (node (lf 9076653869361651826838) (lf 747674506507747340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 9076680881059448520742) (lf 14564384969) (lf 14564384969)) (lf 3391773) (lf 8855365006862502707272))))) (node (node (node (node (node (lf 1597575) (lf 88520082333708) (lf 1597575) (lf 1597575)) (node (lf 8120639513) (lf 945832893064839180) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 1107976775717994534) (lf 14564368537) (lf 14564368537)) (lf 3227943)) (node (node (lf 9346855575561) (lf 882794047717539862) (lf 9346855575561) (lf 9346855575561)) (node (lf 1630403) (lf 134149948997646) (lf 1630403) (lf 1630403)) (node (lf 1826977) (lf 115456103563314) (lf 1826977) (lf 1826977)) (lf 3244397)) (node (node (lf 51129237069845) (lf 9395339272) (lf 51129237069845) (lf 51129237069845)) (node (lf 8634058123378647646346) (lf 901140) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 69826572574767) (lf 7895918115857467949080)) (node (node (lf 15637815465) (lf 1098969576328445960) (lf 15637815465) (lf 15637815465)) (node (lf 133605092925651) (lf 9076689879462610255894) (lf 133605092925651) (lf 133605092925651)) (lf 1121531563521802424) (lf 8855220868584682405918))) (node (node (node (lf 13355901063) (lf 115459526115336) (lf 13355901063) (lf 13355901063)) (node (lf 104466222637210) (lf 84671790792716) (lf 104466222637210) (lf 104466222637210)) (node (lf 122610245066955) (lf 129755526299716) (lf 122610245066955) (lf 122610245066955)) (lf 3440961)) (node (node (lf 3556974613) (lf 909818394999078950) (lf 3556974613) (lf 3556974613)) (node (lf 179226167328839) (lf 9224281842053018107918) (lf 179226167328839) (lf 179226167328839)) (node (lf 15638257863) (lf 9224471026222716846154) (lf 15638257863) (lf 15638257863)) (lf 3342711)) (node (node (lf 105014032031887) (lf 909805195020582920) (lf 105014032031887) (lf 105014032031887)) (node (lf 130305886871693) (lf 1098986069003108372) (lf 130305886871693) (lf 130305886871693)) (lf 1085497268139327664) (lf 6715326497336932417564)) (node (node (lf 104465417232550) (lf 111055640870920) (lf 104465417232550) (lf 104465417232550)) (node (lf 102762974726248130400518164) (lf 747682203894595610) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16846266557) (lf 9150422816960100646942))) (node (node (node (lf 1155085) (lf 88520215658510) (lf 1155085) (lf 1155085)) (node (lf 1548469) (lf 1098955282677383180) (lf 1548469) (lf 1548469)) (node (lf 6241820701) (lf 13556891722) (lf 6241820701) (lf 6241820701)) (lf 3260747)) (node (node (lf 6715326495144419672198) (lf 127554154201138) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 57729259986953) (lf 1044917583901540372) (lf 57729259986953) (lf 57729259986953)) (lf 136905372803241) (lf 981891933633462330)) (node (node (lf 1319071) (lf 134148203380744) (lf 1319071) (lf 1319071)) (node (lf 114912858300615) (lf 1126029657402867732) (lf 114912858300615) (lf 114912858300615)) (lf 136905641074869) (lf 6862972507520915324956)) (node (node (lf 16174686377) (lf 909835981346619400) (lf 16174686377) (lf 16174686377)) (node (lf 65426780905495) (lf 1062934181702942746) (lf 65426780905495) (lf 65426780905495)) (lf 3350935) (lf 8043618178033072422952))) (node (node (node (lf 43433863553039) (lf 91270269943828) (lf 43433863553039) (lf 43433863553039)) (node (lf 860289795624386718) (lf 7453160223793056235534) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8523604055) (lf 135255768875116) (lf 8523604055) (lf 8523604055)) (lf 3473761)) (node (node (lf 50031738724379) (lf 1044946175029739594) (lf 50031738724379) (lf 50031738724379)) (node (lf 1044953874766045380) (lf 91262820859924) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 15906726091) (lf 8855220860888101011472)) (node (node (lf 100617059360903) (lf 10334978056) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583965201) (lf 108861718052886) (lf 7583965201) (lf 7583965201)) (lf 1117028513516142774) (lf 7600959364060951412764)) (node (node (lf 65424633159703) (lf 639588114242846732) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 127554489745446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293463) (lf 8043618185729653817398)))) (node (node (node (node (lf 106662426919046) (lf 88520081375240) (lf 106662426919046) (lf 106662426919046)) (node (lf 16711622839) (lf 1098955282677137420) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 13556596786) (lf 1794139) (lf 1794139)) (lf 3506473)) (node (node (lf 82209907429036952849055752) (lf 1062938032812687382) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 5167980613) (lf 909805195020877838) (lf 5167980613) (lf 5167980613)) (node (lf 1777873) (lf 891820485741428804) (lf 1777873) (lf 1777873)) (lf 3285391)) (node (node (lf 121506572230797) (lf 1044912086343319560) (lf 121506572230797) (lf 121506572230797)) (node (lf 42336231399437) (lf 107756703334420) (lf 42336231399437) (lf 42336231399437)) (lf 13503521126143666798638) (lf 7822230218754297856024)) (node (node (lf 11068532865974057410572) (lf 13153894408) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 133605361344659) (lf 9076707893861119770646) (lf 133605361344659) (lf 133605361344659)) (lf 69827243499579) (lf 6863008537417445982238))) (node (node (node (lf 4899151881) (lf 135250735710216) (lf 4899151881) (lf 4899151881)) (node (lf 137451705688218) (lf 9395650572) (lf 137451705688218) (lf 137451705688218)) (node (lf 122610245001371) (lf 137452107808836) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 5704687637) (lf 91270270533670) (lf 5704687637) (lf 5704687637)) (node (lf 127008023060679) (lf 9076842997451894620174) (lf 127008023060679) (lf 127008023060679)) (lf 15503777959) (lf 3539321)) (node (node (lf 122606218043535) (lf 1098956382188716040) (lf 122606218043535) (lf 122606218043535)) (node (lf 121509793800333) (lf 108859033698324) (lf 121509793800333) (lf 121509793800333)) (lf 16846348531) (lf 7600770212876601507868)) (node (node (lf 104465350049934) (lf 7382384648) (lf 104465350049934) (lf 104465350049934)) (node (lf 134705007206611) (lf 9076545766473557393434) (lf 134705007206611) (lf 134705007206611)) (lf 137454792966332) (lf 8043681222930297585694))) (node (node (node (lf 42334217707533) (lf 88520215904270) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564735) (lf 675618010907705358) (lf 1564735) (lf 1564735)) (node (lf 1810651) (lf 127557442535506) (lf 1810651) (lf 1810651)) (lf 3457357)) (node (node (lf 7896026205551489900678) (lf 909834887673495620) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 114912455614661) (lf 1125982378402168852) (lf 114912455614661) (lf 114912455614661)) (lf 1117024664621465768) (lf 7600743184681767469072)) (node (node (lf 12148121769) (lf 10066509832) (lf 12148121769) (lf 12148121769)) (node (lf 113813078204559) (lf 84672461881366) (lf 113813078204559) (lf 113813078204559)) (lf 69827109511255) (lf 7822230220953321111580)) (node (node (lf 168229171806259) (lf 111058056986632) (lf 168229171806259) (lf 168229171806259)) (node (lf 135804250415303) (lf 8560181047596826542106) (lf 135804250415303) (lf 135804250415303)) (lf 3514795) (lf 8855337967672552390696))) (node (node (node (lf 113809185431687) (lf 108862456250388) (lf 113809185431687) (lf 113809185431687)) (node (lf 1564861) (lf 747675606824828942) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 16778215534) (lf 14967038159) (lf 14967038159)) (lf 3162467)) (node (node (lf 120407194837147) (lf 1044950573076250706) (lf 120407194837147) (lf 120407194837147)) (node (lf 12175328519692063703115) (lf 945847186716147732) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 1639371844329750604) (lf 7527172381168909221904)) (node (node (lf 1035923583082487942) (lf 945840589646282760) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027448465) (lf 129752439291926) (lf 14027448465) (lf 14027448465)) (lf 1112522164304265398) (lf 9150566931048665137180)) (node (node (lf 135802505322663) (lf 7231763265011608305676) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061472918) (lf 137450094542886) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3424537) (lf 8043681238323460374586)))) (node (node (node (node (lf 172045) (lf 91270269943816) (lf 172045) (lf 172045)) (node (lf 12416524441) (lf 82472767504396) (lf 12416524441) (lf 12416524441)) (node (lf 50033349713947) (lf 901170) (lf 50033349713947) (lf 50033349713947)) (lf 3195187)) (node (node (lf 936845490254913676) (lf 891801247240732698) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 116561655931074) (lf 7453367389375915655182) (lf 116561655931074) (lf 116561655931074)) (node (lf 2900074) (lf 8560199086184591867974) (lf 2900074) (lf 2900074)) (lf 3506545)) (node (node (lf 1302559) (lf 1125976880843948040) (lf 1302559) (lf 1302559)) (node (lf 114912724082885) (lf 129749620244500) (lf 114912724082885) (lf 114912724082885)) (lf 62129722695729) (lf 8855274908481676066840)) (node (node (lf 15906349229) (lf 15570108424) (lf 15906349229) (lf 15906349229)) (node (lf 8929206032956583854226) (lf 9003056025554968707094) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16846250203) (lf 8043600158137004769310))) (node (node (node (lf 40134926082057) (lf 725162012774154252) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094074909) (lf 115458116829196) (lf 4094074909) (lf 4094074909)) (node (lf 138003407790235) (lf 129755660517446) (lf 138003407790235) (lf 138003407790235)) (lf 3260743)) (node (node (lf 47832447000599) (lf 14094180434) (lf 47832447000599) (lf 47832447000599)) (node (lf 8486466157489772093634) (lf 9224480000436622770190) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 62129453998121) (lf 3277179)) (node (node (lf 8191210140627843104918) (lf 163848) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8707854109071898132620) (lf 111058056986644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 66528305913909) (lf 8855148809891132719132)) (node (node (lf 11879702701) (lf 891820483057057800) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406084) (lf 127553684439066) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 115457138711704186097745982) (lf 8043735266125826129950))) (node (node (node (lf 774704907479523466) (lf 945844441963970574) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8523341883) (lf 882783596853755918) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 135254024044626) (lf 14832803997) (lf 14832803997)) (lf 3293523)) (node (node (lf 84628054252200188107210760) (lf 107762944950340) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 128107668906183) (lf 882790193923571732) (lf 128107668906183) (lf 128107668906183)) (lf 1925227) (lf 8043483056850111528976)) (node (node (lf 1474732) (lf 945838390622994440) (lf 1474732) (lf 1474732)) (node (lf 8191291231262545068174) (lf 8707556839604143472662) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1684415537923153974) (lf 7379535384781250838556)) (node (node (lf 11363716799950966136852) (lf 127550731649032) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135804653068499) (lf 9076843004048964386842) (lf 135804653068499) (lf 135804653068499)) (lf 3293455) (lf 7600878309163263246382))) (node (node (node (lf 113811198697611) (lf 10805428244) (lf 113811198697611) (lf 113811198697611)) (node (lf 1548473) (lf 9529868302) (lf 1548473) (lf 1548473)) (node (lf 778329) (lf 891820483057057842) (lf 778329) (lf 778329)) (lf 3309923)) (node (node (lf 6862900449933387776138) (lf 1108013062487457896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 120410416455883) (lf 1125991174495322132) (lf 120410416455883) (lf 120410416455883)) (lf 15906726061) (lf 6862891440528599253016)) (node (node (lf 57727112241161) (lf 1107970178647539720) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948553) (lf 137449020801046) (lf 16174948553) (lf 16174948553)) (lf 66528440295481) (lf 8043537107742221467678)) (node (node (lf 1107989974287311014) (lf 8559928838321111941132) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973286937) (lf 8560172046994641551398) (lf 5973286937) (lf 5973286937)) (lf 3244315) (lf 8855419042361449857082)))) (node (node (node (node (lf 10134610055) (lf 107762944606216) (lf 10134610055) (lf 10134610055)) (node (lf 67624059232283) (lf 8707538819708075819020) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003542139091) (lf 108864805060676) (lf 138003542139091) (lf 138003542139091)) (lf 3391797)) (node (node (lf 115459056910483) (lf 1098966830100152346) (lf 115459056910483) (lf 115459056910483)) (node (lf 1468220762757857351) (lf 9076680867865308987406) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1990891) (lf 9076707920249398837318) (lf 1990891) (lf 1990891)) (lf 3309941)) (node (node (lf 52228882915343) (lf 9529573384) (lf 52228882915343) (lf 52228882915343)) (node (lf 130305886871749) (lf 137447141163028) (lf 130305886871749) (lf 130305886871749)) (lf 132507057856689) (lf 6198817663272125448220)) (node (node (lf 61026049777679) (lf 16509747208) (lf 61026049777679) (lf 61026049777679)) (node (lf 46734814781461) (lf 9076861016248450646038) (lf 46734814781461) (lf 46734814781461)) (lf 1130536563082215610) (lf 7822257243650597011486))) (node (node (node (lf 10403045515) (lf 88520082178060) (lf 10403045515) (lf 10403045515)) (node (lf 12685107357) (lf 135249326424076) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 137452242026566) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490121)) (node (node (lf 1252047979033067543) (lf 16375881844) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8486466157489704943750) (lf 82466727706644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1621361843598065704) (lf 3383707)) (node (node (lf 270367) (lf 115454224007176) (lf 270367) (lf 270367)) (node (lf 43435743043599) (lf 115456103563284) (lf 43435743043599) (lf 43435743043599)) (lf 204517015191604) (lf 7379454319987958022172)) (node (node (lf 11879686313) (lf 107759522054152) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 135250265948186) (lf 1761367) (lf 1761367)) (lf 3187075) (lf 981871588641816606))) (node (node (node (lf 918828892453732493) (lf 1098966829294845966) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819325087) (lf 1098956382188765198) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 134155988795496) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 118759605141657) (lf 1044943976006484038) (lf 118759605141657) (lf 118759605141657)) (node (lf 972891882211819716) (lf 1062934181702746132) (lf 972891882211819716) (lf 972891882211819716)) (lf 8255299691) (lf 7895963147455695224848)) (node (node (lf 161631833538599) (lf 1098960780235292680) (lf 161631833538599) (lf 161631833538599)) (node (lf 999912930287337614) (lf 91269531746326) (lf 999912930287337614) (lf 999912930287337614)) (lf 136905775440055) (lf 8043618171436002656284)) (node (node (lf 1499191) (lf 1126029657402867720) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 1125984577426145306) (lf 135804116164759) (lf 135804116164759)) (lf 3490065) (lf 8855364992568851546158))) (node (node (node (lf 7600842263877932630150) (lf 725164212468531222) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515681) (lf 115458251046926) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 909835981346619442) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3228009)) (node (node (lf 8043618171440365453450) (lf 639588113840177160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129207314800843) (lf 13556596756) (lf 129207314800843) (lf 129207314800843)) (lf 132507057627309) (lf 6862900447727854010392)) (node (node (lf 12416524455) (lf 891803990382395400) (lf 12416524455) (lf 12416524455)) (node (lf 185823237144659) (lf 8560181045397803286550) (lf 185823237144659) (lf 185823237144659)) (lf 136905775554745) (lf 6862972508620426952734)) (node (node (lf 1107989974220062870) (lf 9395404812) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885015) (lf 9224254833649393369126) (lf 16711885015) (lf 16711885015)) (lf 3440925) (lf 927851482857455688))))) (node (node (node (node (node (lf 1204363) (lf 10805583892) (lf 1204363) (lf 1204363)) (node (lf 12416639157) (lf 1044912086343385100) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 1125991174495911974) (lf 16711885001) (lf 16711885001)) (lf 3309863)) (node (node (lf 44531361882121) (lf 891801246972297238) (lf 44531361882121) (lf 44531361882121)) (node (lf 1663171) (lf 135249460641806) (lf 1663171) (lf 1663171)) (node (lf 1810649) (lf 1108013059601662002) (lf 1810649) (lf 1810649)) (lf 3309933)) (node (node (lf 33537051025421) (lf 76969169485832) (lf 33537051025421) (lf 33537051025421)) (node (lf 8634058124478159274122) (lf 16375513108) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129856700463) (lf 8043492068447412797464)) (node (node (lf 15637881001) (lf 1107976775717404680) (lf 15637881001) (lf 15637881001)) (node (lf 118211795902611) (lf 8560199059796312801302) (lf 118211795902611) (lf 118211795902611)) (lf 1121531562716496056) (lf 6862999530218191224862))) (node (node (node (lf 13356032135) (lf 127554154201096) (lf 13356032135) (lf 13356032135)) (node (lf 137451705696443) (lf 91268860657676) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003676356819) (lf 13154238532) (lf 138003676356819) (lf 138003676356819)) (lf 3473729)) (node (node (lf 5704458261) (lf 945847192018108454) (lf 5704458261) (lf 5704458261)) (node (lf 118211393167559) (lf 8560235084195285319694) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 1126029657402884204) (lf 15638257831) (lf 15638257831)) (lf 3424633)) (node (node (lf 122606218076303) (lf 945833992576417800) (lf 122606218076303) (lf 122606218076303)) (node (lf 130306155323589) (lf 1107993268392067092) (lf 130306155323589) (lf 130306155323589)) (lf 16577896691) (lf 6862900449926877265948)) (node (node (lf 96768768655502) (lf 115454224252936) (lf 96768768655502) (lf 96768768655502)) (node (lf 119311307530437) (lf 7231871359099246788634) (lf 119311307530437) (lf 119311307530437)) (lf 16443613373) (lf 837756400565698590))) (node (node (node (lf 3020038157) (lf 725162012908371982) (lf 3020038157) (lf 3020038157)) (node (lf 12684992669) (lf 9076680866765797359628) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 134153975529546) (lf 6241755165) (lf 6241755165)) (lf 3293515)) (node (node (lf 7895918115861830975622) (lf 134151224066098) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 57729259970569) (lf 1062931982679457812) (lf 57729259970569) (lf 57729259970569)) (lf 132506789159081) (lf 927851487487967304)) (node (node (lf 1319069) (lf 135247849226248) (lf 1319069) (lf 1319069)) (node (lf 114912858300559) (lf 135247849963540) (lf 114912858300559) (lf 114912858300559)) (lf 16443416757) (lf 7600842270470639566876)) (node (node (lf 32439284441139) (lf 108859033698312) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748167) (lf 84669777723418) (lf 119311441748167) (lf 119311441748167)) (lf 3391749) (lf 7527172394363048755240))) (node (node (node (lf 43433863667727) (lf 1318932) (lf 43433863667727) (lf 43433863667727)) (node (lf 499769) (lf 9076473702282449567758) (lf 499769) (lf 499769)) (node (lf 14967070935) (lf 137454792163436) (lf 14967070935) (lf 14967070935)) (lf 3490145)) (node (node (lf 50031738740763) (lf 111061479833674) (lf 50031738740763) (lf 50031738740763)) (node (lf 1663051) (lf 882796790993436692) (lf 1663051) (lf 1663051)) (lf 16846250187) (lf 7600878292670588829712)) (node (node (lf 127005875364007) (lf 84665750994952) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448525) (lf 111060741341206) (lf 14027448525) (lf 14027448525)) (lf 1117028513516011702) (lf 8043699236229295472668)) (node (node (lf 101717107859607) (lf 6124958620587021942796) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 129753513033766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326231) (lf 837769594705231926)))) (node (node (node (node (lf 106505) (lf 88520215609352) (lf 106505) (lf 106505)) (node (lf 12416622761) (lf 1107962482066096140) (lf 12416622761) (lf 12416622761)) (node (lf 51133398278219) (lf 14093533234) (lf 51133398278219) (lf 51133398278219)) (lf 3522857)) (node (node (lf 97316511015053) (lf 1107974029086474262) (lf 97316511015053) (lf 97316511015053)) (node (lf 117111747322053) (lf 1044913185855258638) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 9076707919149887209540) (lf 1777825) (lf 1777825)) (lf 3309935)) (node (node (lf 121508719730843) (lf 76973196017672) (lf 121508719730843) (lf 121508719730843)) (node (lf 59928551710733) (lf 108856349179924) (lf 59928551710733) (lf 59928551710733)) (lf 13503584176538449985582) (lf 7379517368183718068248)) (node (node (lf 11879686285) (lf 13288128520) (lf 11879686285) (lf 11879686285)) (node (lf 8929206034056162730178) (lf 8560235088593331830806) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1702428286225432634) (lf 7379517371482252951582))) (node (node (node (lf 4899282953) (lf 137449758998536) (lf 4899282953) (lf 4899282953)) (node (lf 4094124085) (lf 107761535320076) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855819) (lf 111063962566726) (lf 138003407855819) (lf 138003407855819)) (lf 3162439)) (node (node (lf 1237015) (lf 1318962) (lf 1237015) (lf 1237015)) (node (lf 118210990497927) (lf 9076861011850404134926) (lf 118210990497927) (lf 118210990497927)) (lf 1908841) (lf 3187075)) (node (node (lf 122608365592727) (lf 1107963581577674760) (lf 122608365592727) (lf 122608365592727)) (node (lf 130305886822541) (lf 945866977925742612) (lf 130305886822541) (lf 130305886822541)) (lf 16577880275) (lf 7822131141761518780444)) (node (node (lf 3288702993) (lf 134148203626504) (lf 3288702993) (lf 3288702993)) (node (lf 134704470319301) (lf 10335174682) (lf 134704470319301) (lf 134704470319301)) (lf 134156258083004) (lf 8043699237328807100446))) (node (node (node (lf 112711552835723) (lf 882794047180668942) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228341815) (lf 747675606019375118) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 129756465823826) (lf 14832853149) (lf 14832853149)) (lf 3195219)) (node (node (lf 7896026205551422750854) (lf 945863684692525124) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 119310502125765) (lf 747682203089190932) (lf 119310502125765) (lf 119310502125765)) (lf 1080992019110232232) (lf 7895891089861657165840)) (node (node (lf 12081004712) (lf 82466727706632) (lf 12081004712) (lf 12081004712)) (node (lf 122609439694991) (lf 693636809342795798) (lf 122609439694991) (lf 122609439694991)) (lf 69827109511223) (lf 8043591149838238384156)) (node (node (lf 1482805) (lf 1107996566926999560) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 9002902905366661087258) (lf 119311441649815) (lf 119311441649815)) (lf 3547567) (lf 7896134297435675148328))) (node (node (node (lf 113811198713999) (lf 111061479538708) (lf 113811198713999) (lf 113811198713999)) (node (lf 1564857) (lf 8707610878401625505806) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 135256305746036) (lf 14967038111) (lf 14967038111)) (lf 3195235)) (node (node (lf 120407060603027) (lf 115459526344786) (lf 120407060603027) (lf 120407060603027)) (node (lf 1486246156383649867) (lf 91266847391764) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 13429734148749316948012) (lf 7600959357463881646096)) (node (node (lf 1035927981128999046) (lf 1044919782924828680) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027432137) (lf 10067230742) (lf 14027432137) (lf 14027432137)) (lf 2039929) (lf 981870489130188828)) (node (node (lf 135802505322647) (lf 7305550241306580729868) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798001593970114710) (lf 882796790993535014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473689) (lf 8043699252721969889338)))) (node (node (node (node (lf 565261) (lf 1318920) (lf 565261) (lf 565261)) (node (lf 16711622825) (lf 7453160222693544607756) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694811) (lf 16375513138) (lf 67626072694811) (lf 67626072694811)) (lf 3277107)) (node (node (lf 10403111059) (lf 1044923634571608090) (lf 10403111059) (lf 10403111059)) (node (lf 116561924366530) (lf 8560172033800502018062) (lf 116561924366530) (lf 116561924366530)) (node (lf 1925351) (lf 8707773038774536716358) (lf 1925351) (lf 1925351)) (lf 3539313)) (node (node (lf 17044242358287) (lf 78066667864072) (lf 17044242358287) (lf 17044242358287)) (node (lf 130306155323595) (lf 7382384660) (lf 130306155323595) (lf 130306155323595)) (lf 111225898279995991998988336) (lf 7527172385566955733016)) (node (node (lf 15906218125) (lf 15838576648) (lf 15906218125) (lf 15906218125)) (node (lf 8929206034056095482002) (lf 9076843001849941131286) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846119099) (lf 7379535385880762466334))) (node (node (node (lf 9597722763) (lf 747686058225090572) (lf 9597722763) (lf 9597722763)) (node (lf 4094009373) (lf 127552744914956) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675210) (lf 13288456262) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293511)) (node (node (lf 47832447049751) (lf 15570575464) (lf 47832447049751) (lf 47832447049751)) (node (lf 7896134315035445444742) (lf 693636807732150292) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1621361844068098120) (lf 3309947)) (node (node (lf 8191210140627843104910) (lf 3355607048) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8707854109071898083468) (lf 1107996566926999572) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 204517216788564) (lf 9150296715071022415900)) (node (node (lf 11879702697) (lf 909834881834975240) (lf 11879702697) (lf 11879702697)) (node (lf 990910679573217476) (lf 129752707727386) (lf 990910679573217476) (lf 990910679573217476)) (lf 1056895) (lf 8043744273325080887326))) (node (node (node (lf 918820095555379338) (lf 1044923633766301710) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8523341855) (lf 891790796242714638) (lf 8523341855) (lf 8523341855)) (node (lf 1810637) (lf 137453047332946) (lf 1810637) (lf 1810637)) (lf 3342675)) (node (node (lf 84628054252200188107194376) (lf 1098986072023400516) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 128107132035269) (lf 891797393312530452) (lf 128107132035269) (lf 128107132035269)) (lf 7449976939) (lf 6862900443329807499280)) (node (node (lf 1368103) (lf 1044917583901540360) (lf 1368103) (lf 1368103)) (node (lf 936862535504150670) (lf 693636813369327638) (lf 936862535504150670) (lf 936862535504150670)) (lf 1684412239320891446) (lf 7527109337371195686940)) (node (node (lf 16443187381) (lf 1126027458379579400) (lf 16443187381) (lf 16443187381)) (node (lf 122609976631447) (lf 1062934181837635610) (lf 122609976631447) (lf 122609976631447)) (lf 3375377) (lf 819750798149206062))) (node (node (node (lf 113811198828687) (lf 134151224066068) (lf 113811198828687) (lf 113811198828687)) (node (lf 1548465) (lf 107761669537806) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 909834881834975282) (lf 761945) (lf 761945)) (lf 3342691)) (node (node (lf 8043492070650799079562) (lf 134151224066158) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 129206509478091) (lf 409620) (lf 129206509478091) (lf 129206509478091)) (lf 130307900154029) (lf 7600761203478323494936)) (node (node (lf 89464347826477860678582280) (lf 11140382728) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027399313) (lf 7748515298953851863062) (lf 14027399313) (lf 14027399313)) (lf 113643749955258445950812216) (lf 6862963501421172195358)) (node (node (lf 1107989974287310998) (lf 639588120282644492) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901657) (lf 882796793812254758) (lf 8120901657) (lf 8120901657)) (lf 3277083) (lf 9150566947541339553850)))) (node (node (node (node (lf 11208351879) (lf 107760797122568) (lf 11208351879) (lf 11208351879)) (node (lf 67623924949019) (lf 675616917301673996) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510733439131) (lf 111063828348996) (lf 121510733439131) (lf 121510733439131)) (lf 3350935)) (node (node (lf 1946361877) (lf 1107974029354909722) (lf 1946361877) (lf 1946361877)) (node (lf 1468220762757857351) (lf 9224254820455253835790) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1925315) (lf 1062958371093446726) (lf 1925315) (lf 1925315)) (lf 3211639)) (node (node (lf 52231030431771) (lf 78068681129992) (lf 52231030431771) (lf 52231030431771)) (node (lf 112713566560397) (lf 909834881834975252) (lf 112713566560397) (lf 112713566560397)) (lf 132506990739632) (lf 6346391615862070296604)) (node (node (lf 97318524477583) (lf 16778215432) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135158293) (lf 9224434968838395494422) (lf 64327135158293) (lf 64327135158293)) (lf 16846332141) (lf 7896044219945569435678))) (node (node (node (lf 13624270987) (lf 1098966829160628236) (lf 13624270987) (lf 13624270987)) (node (lf 1548475) (lf 137448349712396) (lf 1548475) (lf 1548475)) (node (lf 6241869909) (lf 115462277578826) (lf 6241869909) (lf 6241869909)) (lf 3162443)) (node (node (lf 1252047979033116695) (lf 16510099574) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1646665) (lf 882787994900283412) (lf 1646665) (lf 1646665)) (lf 132506789404873) (lf 3539327)) (node (node (lf 270365) (lf 127550328307720) (lf 270365) (lf 270365)) (node (lf 61028197556239) (lf 127550731649044) (lf 61028197556239) (lf 61028197556239)) (lf 16443662549) (lf 8043537106642709839900)) (node (node (lf 11879686289) (lf 1098986069003108360) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003847) (lf 137449289236506) (lf 65426781003847) (lf 65426781003847)) (lf 3219847) (lf 6715398561528040243240))) (node (node (node (lf 1171471) (lf 1107974028549603342) (lf 1171471) (lf 1171471)) (node (lf 12819292335) (lf 6124994650483552600078) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 135255500439656) (lf 6376087631) (lf 6376087631)) (lf 3375457)) (node (node (lf 1269787) (lf 108862456578118) (lf 1269787) (lf 1269787)) (node (lf 1044949476249747652) (lf 84669777526804) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7449960523) (lf 6715398548333900709904)) (node (node (lf 100617059377319) (lf 1107967979624251400) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465225) (lf 747680008897871894) (lf 5436465225) (lf 5436465225)) (lf 136905775308983) (lf 8855274910680699322396)) (node (node (lf 30239992635415) (lf 134148204118024) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 11140481062) (lf 135804653068487) (lf 135804653068487)) (lf 3522833) (lf 7822257255745224917044))) (node (node (node (lf 7600842271574581174410) (lf 747686058896179222) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1450145) (lf 127552879132686) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 945864778902454322) (lf 1827037) (lf 1827037)) (lf 3309929)) (node (node (lf 8043618172539877081226) (lf 76967156219912) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8634058124478226456770) (lf 14093533204) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 15906480301) (lf 7379409281792660979736)) (node (node (lf 15637749927) (lf 909818389160312840) (lf 15637749927) (lf 15637749927)) (node (lf 185823505580115) (lf 8707754997987748134934) (lf 185823505580115) (lf 185823505580115)) (lf 136905775456473) (lf 7379481342685233922078)) (node (node (lf 3825655833) (lf 76969169551372) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 891803993067012134) (lf 14564384921) (lf 14564384921)) (lf 3473693) (lf 8855401035659521736776))))))
set_option maxRecDepth 524288 in
private def p23434 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x51409a429785060a5a1c9c28907250e461448390871f0a241c7429185060a4215dc28505750ade14282b685730a1415c439585120e521cbc289072d0bfe14382fe860f0a1c18340dd8292037206dc14901b50c061438300860b0a1c1824cb1813232c2099c145026504de0a281368d4f113c6a6460b8d52182a315c26b08fa1a9c3154dcb882a0bca310c62104d518b6135862d0c55340601082bc995b025c0908d008d17138426c8c4286bb135c6334357892a32b434541ad86ba120c1ab41a7834e09c40d64dc989be0bba6d3c4dd1b4d371e29584a0996f0f0465b4cf9868233e235bc5310941191e2c886b70c8d37162708cde9a070ef468181cc9b8732cc30a4ce7881a086c6734dc183ba0ef46d145d58cba17526dfc3c5054936f620b83808dd31e4c03186e89b7710c41834db98aae18d4351c68d0d451ad634686b49997137c6654db789ae335a6dac40d070136ce3198db18d421a2a359c4e108320bca2e0c5910b821aca681cd030c3536be00e8dae9a2718dc15247db8b22344c1c044b5896612d43ed4daf812e04840674dad812e32ea6d5cce902b536a60ef8cce9b4f16c42874da5878a078c3f546898d621a226d1cd0502b919de33b84949b43062c0a8478589360a4a372c5030dca018c3c24cb58612334a3fec495196a0a823ecc7d90ffa14143fd4d9f80ca1bba6cec13f0146080c06b4d9b806606bc0248d7485c314fc25042df85be12341704d99849616b23d4c3670f51365e1b7844b092514662dd85189b2b151c6c9c4530b55364610985430b09044e0a381129b1f0fec2368d8d86d2124a6c5c01d00f1362609f82370092042a6c3c053048e350a2edc20507ee11f42ed80d29b0b00ec18046098c12056a6c1c31f0076015a6c0c09b1af1177633485dc8ff306cc1b280888f7b149c25184a08983130425047a787b6031a300c6690c011dbe29384a08ec7129417247398f4e1dbc3b180e70e711e9e3de87a701c61fe26bfc28f066d32be14280990a5632ba68acd150a351ef607280e10f7935f6256816c8bf705042fd4d7b812e35e601c800c8c4b09ac06a86250bdb1aa42f64d778c4a09aa6bac14101ae02346b9c5ed0d5217622f8c6690be1359601f8d649ae311f42edc5ed0d52198a2e5c5cb0bb517ee06b85fb021535be2ac86150d3f1ac434f4d6d843e333a6b5c37d19ca07226b4c3e30ac5177e011800c8b9f173c2ef429d853a359e65a84948cdb19b424a4cd3892a334c17745fb8bf61ae42f546918b961a426b2c01f0019358e165828b0775183e0bc85cf0c1d3586020800c9abf013c0064d5d829a13326adc1b306ca146a2f9c5cf0be5356629882269a0300f407f46098c1234041514d5787b60af26aac0250579354e04d8d51807a0032078c25d01e204da6a7c4c50b110af614282bc9a830dbc6a0466780720162088c14702210e9623e866707493536121814701de04426a5c15f035508f60a3823d1a9309641404d478efe10e26a2c5290941350e0da81989a830a3c16e40fb88020ee207cc0fb000e03e269fc28306d211a469e856b09260bd420082969a7b112422582968f530bd41aa46238c4609aa286c5110a1915ae1b4856b09251dfe1c883930a6210f2032c7a900ca018c3bf47a98f5201843ec4d3b85060a522b5c2cf06a90aae14282ab0019159e2b384990ad534e601c805499c312a42b646bd8a5a158a353c5cf0cd5178667085e08b93172435346118d721842333c6610cb31ae432c45cd8b9a199c23e46bb8d7a1aea69bc2f5087134d635885e08c3b1ae430e41d583aa09ac30e86b90c4534ce20385868beb1a842fa4d31843e3022697c4c90b1134b627185009a5714b42504d29894e128206cc14901b1349e27184a09a4b0044571486590ca0a02450c8a10501348e12c822499e733cc2f04d2189b62c0a68fc4ad094117462e886b10c81347614184a08c0733cc3014d1b8c86194268cc00f002227fa35bc65d0d6d33d61e08cf5054527f6008800f13f9174e03486050d42174a68bc01116090ad614282b49a2b09ac34886930c4d16f62de863e8b8703ac2fb85c30c8a0bca689c6511a231a843594d0f85060b4415a4d0d8002002415e46838d5e1a0a2dec5bd0d0613c2685cce902b119be33784949a1312a42b445e38d1a178a31bc65d0c6d341e65f82a08b8b17143044d058c12340e1528d018b8a18e267fc3db004a033a2dfc5bf02b933f631882a499f702640064cf9877e33de1528cf5870218c63188cf38d62193a321c6a10c8533c6143831f052d03a608080e899df072c672837e8cab197432a46738ce61252676c49506fe19ce33986538d1a194a675c2d1099533a624a86030d6219ba673c381039a339632a865d0c31338e0ce815c99c31ac430a4cdf83c2333e24a8ccf039916fe30185bf0c2a073266ec1db02a5336e0e486150b7e180c0ad4cd983c2073266bc67309293356667849499a732b43214cd183a212540e58ccf8ce6185e3468616999b0c246634cc5806e3312661ccc305e5332e24a833b0cea0bcc664c65d0c8d331e66182f0998b00840064cc38b82190a660c1dd02b932fe6598640997b0a3c1984cbb803a003265cc037001932de24a82a5196b19bc659c6b10c6117062e086718ce21252658c49f093a32be1ed8396995b1a843384cab8d62180a654c33b0549) (q (ReplayFast.packedGroup 6 0x148a77ec4f30a41033601283e305790326064800301993bee2178531060a001c1ca4ef9865e0a4a116c44b08a20e520dfc05b00ae06fc049422b845609b41164ef78486076a77ac3bf053d1e4e08b81e30f253bce0ce85be8d3b195434e4de786720a82277c4bb1bce13ba778c17302a53bbe1a683069ddb0e7c6764eeb8b3603d2496c01112593ba6337866b1c111de60ee83bd1b391d9e3b387af01c21fba3bbc09b086603da38fc71f0ef203943bb4ee7870610e2772c19902a93b8e1e186a89dc305cc25e47cf8676341a3b9c3bd03ba182236ec7730f9e018c36e435786ae143276fc3e303e93b761ed83969db710541bf4ea5804e05ba2a9cea50aa53b66011816c9daf33a467147db8b621f6a2eac5d500d13b56020843106091e7e3cf878d016a1bf2769c03b00193b4601d831f06053b3e19e87fc9d9b0cf46834ecb8612341a707c4db1c1d1fee288833b0ff53b2625d8ec78cd619ba762c3bf0d510a762a6829c9d870cd41494ec1804e0aea35cc1e30d71386e0ce8d0a8aa716c42a944f19c3613c275fc6650cd9354600f8d508d0317143404ebd82e6394275dc69b03513ae66ee82a49d6f0b043fe4eb58ae2154a759c63705413ac60fb816e9d5f0e6c3544ead833a0562060c0c102693aae0108d529d53354c1ac4ea788260e022aac5551d4b1a8c66b4ea399aa0722750c66f0cd612f274fc33b09be1ff2683cd0705dd3a762718d449d37139401d832506053a6627283029a8f121c240840507fe351a74bc44908793a5601f800c9d27091c0cc4e91804e05c2747c263026d3a3610a80dc9d170b3c69d4e898a22386c2774e878a6210cc04d83949d0b15c425c4e83810601ec740c1b9012939fe172848307d127fe00c89fe9cfb00645874e7b86760bba73cc17f1c8205bc0a9820704be07da73bc88b050139d61ff80dc9ce72c4c00889a89ce30f0c1be49d180222742737c511096e15342854e6d958a00444ab4e3f9c7e392e72589bc9cd72c5c00889ac9cd30a5c1cc853c9ccf10cc04d8e169bcf062c6f34e65829e398e13b827b03b539860de81989cbf078c0e64d81851236026a9c2891aa5397609a80829cb709040da82809cb315c425e4e5783c2072272ac5710a710cc62458491028e052c19880569ca707042904e51839e054a727ccd70c2e19bc6558e4d83c238460ad81731c2107f633884950c8618dc0fe4e4b80222c8a6e7c3bf1b9d392657780111305384670881529c83129c7204e479532006452d4a579526006452b4e038786380a722c3bf0545390e1b582b89c8305fc0b64b3d80222cf2495c92b0022296a71fc0190026250a71ec18703ae054a71dc40d06fd376e1e18dda8d3319c424a86430d3138e6491801114ad293e48d8011149d38de19d8dbe8d3318dc34c4e358a620e541c983c71c3d08fe2ce823f0b5d38ce12285ae9c6308342c24e2f81322b120fec33d0d3107e60fe826f03f11a6634c82a09c5b078c6674e2b875e34ea714c53105a60b5470f8e17072a0f4c1d684929c4f05d40ad4e2587560a5a711c3ab1ba1388610b85849c3f107421384929c3b0b441494e1b8d0619b270cc3af052d385e29883969c27129c7094e15867a344a709c18303ce05ba708c1cf0391383e19d8cd29c1b0dac2904e0b83ee05aa704c5110975381e07b8147021a124a702c39f06f936ee20a8dba9c07079405f4e01859a0ae26ffc4a505a20ae26fecd67195137ee1b382929beb12946fa4df986760a7a6fbc1e502b937d616882ba9b9f359c6e78d3b07321aa26f9cd6705450c2e1858cd29be334ec14983f908a2124a6f7c2bf191b0e6469d4b2d991a00645964ded858a0a8a6f5c37f1bd30c241cc82969bcf05cc0a84de58ae214ea354c6a90929378e1498297057e37861cc8ddf85463776318837c9bb7078c6ce46498c920bba111c20903ed088611082229bb3075c0be81529baf0724054837c9bab07440e44dd386e6024a111c2230501092e22d824b0225374619682969b9f0afc1514dcd877a0ce415e4dbb85e6346c3424dad849216ba6cec39f03a235aa6cdc2bf06720ae2574c039050600323bfc2831a891b962b886b98cde1a7c2ab46b184760662357cae9002225f2354c65506f91a8665f82ee8d3700f46d6469985de02b615f83090525029e05680a70bc307242f080bc8cf70a1433d4693861e0bba346c61b0c911a1620a83808cf700946bd4669867a0a9232ec3631b35142628486e48bb705042ed463d85121dfa2dac0411b7515e61f98d9c827f16e42bc410b827e042a2d9c5b70b6515de2db85b4828716e42bb408d82860232044c1430111146e2dd851a81af050406b40d38282034a06ac14101a9145e2dd85168c3f19a431e461b8c3e186a2f3c61f0bcd17e632e85f88bcb19742f2464d8d26193231dc6a90c75006e35c801a8c971ae432546798d1a1a6a2fbc68d0bed19d635086848cd71ac433d46658d5e1a62331c6af0cf1125633a849488fb19ac23e46618cca11f232fc66308f918a6330847c8c4f197c23e426b8c5209aa2e3c62704d5006e2e3801a9b0b0a0c65c408b8286022a1aec4dd06b91ea623487a89ab70a1c6c247f982861fe26abc5bb1ab535360128d569a7b0a0c69e4d4188023502078c14501e102560a580948127052c049429385060a4a181c287060504e60a28138826b) (ReplayFast.packedGroup 6 0x41608f8365036618ac1358105021217742f887f9022e034a08fc1b3023e047408d826b0bba17c47d241d59aba04040a4871304f2122c0ea820104a13576080849104fe16ec403c5210fe907560808f671aba07540a48713028e1d740a586eb091e09f409d826b1aee17c430588070f8a00c42bc87f30a8216242578178900f04047b38d5d03aa052c3758f9f100e0d943fa4f67828a1e840a3825784ae1ce26aec14702021d7413c848b046a094612887e0900f052438981470eba052c37581450f42123c09d826b0be21eec3f682170a821fcc22283f3014618ac08d80d28f7717c42ee83f51f6107560a586eb036206cc3e28f9f0fe904067d0814b028a04ec0a3870703aa038411986db020211d423d83f307ea0fdc3da87ad0f76093c39c87830f2a18b40d881b30eea3ecc3dc4795891e051410182010eea1e2c2a282168f07123c13e86bf0b66152c2a08584849f05140a382550e7104060a281d501c2051c127877502021ce23b6c203036200c41358d5d0bba3d9a080c7070406052c0a280e10db606c401882330276124413f85b704aa357413581010bba02341b28806849f05140ea80e10e0e09e4245824f040a08043dd878b04a3150c2d7424f83aa03840a2876d04a2093c3c1879502be09fc13981a48edb0754070814b028a1b6c248827f0eda06cc403c5210f711db60ea80e1028a1db43c5870702961b6c09d8807046635dc2f68279091616bc2a38fb50f691db609d81d501c2201c1198d770bda1c1c050876d01ad3ed6051802b01ad3ece248827f098e14927d8c03306c63ebe06b8f6782020232403c1450b7616e43dc8f9f0f751db60ea814501c21c1c0a5802b0db50756383814b028a04ec0a3827909161ccc36a82530b5e14cc3b685430a821d3c3b4822f040202a41f988071aba1cfc7cf876b036607526aec03103623d9c06b476d828e09fc24887070eda08141fb8d5d0a4a1dac7d6c8bb116e144445c4d5d828e1db42dc848b04f216b42d785290a660514399825302961b5409d849104fe12bc09f85210d5a1dac0d9862d046208bc3a1874f0b3a125c6ae4fab892209fc2904fa98296051436b81b30f453e9e0a281470f4a038c3b046f5828a051c0a486f501c61bf27d2c7f90202034a7d1c76d01c21eea383c145028e052438380e10df53e8624582790b1616b27cfc49104fe13142924f9d863e3b441828f4d1a7e0a4a6fcc3bf1c09191e26f821f08321acc2d886468d430cec69d8297057e0c243508df89f373d54249444f889e3c1279ccf8b1e713e661608df29f2f08447cac40501b93e4e0298f2a9f23084c2a285889f1f0ec41d984929f1b0c741824069867e06740344f8b85760da415e4f898a5a138c2ce4f87860a0d9c1834f31889634ec1b78f308b6b0a1c04d85b508623e1624e83969f070c7c18047638902120c15e8763056d3e06273823e9e170d9c298822d0a62385c78583949eff0e9c69d4f7d89ae19b27bdce9908d20c127bcc4a31a393dde25282d1099d3dd60bf84ce9dbf09f40a28273029200940628edf018d342e26e8d0a9d13135c7444f73818a032401283e48e0305140a48701016a1ec23edc4dd0fb53dc600e807a9edf05140a48023012e07c40624f6d85861ff2476c825058a23b27b5c14b028a3da6010834d00f51e9e0a2814901321e9a7b3c5ed1aed3d960b78f63891e121425584ad07d93d862bd84d09ebf0b1c16088209ebb082c0b74f5b841e081c0b74ee7832e0552040c44908ce3b9a03fc07f00020202656c03d024232b404b80f5089e044a452c8a503ca222273dc20702a535ce26f8e7a87df08141fb80d51ae6022a1f5c3ef09020faa7acc3fb07c9050e10281429eaf105c1bf4785863e1e127aac40107f20aea7a9c47f09120d627a8c19503220a027a7c18f03260a026cac34906a20a5424982cf0575164e1228d948a7f0a1418e84e505260a5c2508501059e0b34229853f032a124c2d5834b0b260bfa7a6c03f069a0c0a14ac285054e3cbc149845105293d2e7928e430a453d2625680271e1e0af41fd82e49e2306ec7888f251e1d3d1e2558d2a9e8b008c0f581709e870f041be4f4186da3cfe234835a9e7b129c0b74f3b864a065c02c468f82de097c1038e5a8bab17543474f3985ca0aea79bc17f0426054a79ac40708060a52799c59d0a5216ba798c46709260fec1fc82949e5f363c236829507f2124a6c6c297060a0a4c2008469089236326cbc4671b2d3cb6209837e9e5711640894f2988aa044a793c155041e054234ec37f0d3a3792787c0271e1d3c961ba85228c5f18bc3318e089e47054412081529e4305fc0a84f1f804e0af278ec5650ada0ff42c44e91895a3a42746c4091d193c6e12482809e3310bc70b4d9787f6365a78bc33f05e5174618d82cf092501a617985d100d13c560de823b0501164620c85908e3705fc25384d0819b12a40664705844e03d2367c14b028a052438d86cf00c61c12789c501048a115c2d54f1186d606ec2914f0f895a0ae2786c0bf054a179e2f386389e170fe4784c46d09253c1e21783049e0b091c088455b9c62156c2ae8d269e07157c7184d2f87fa161a308c09907ba14bc1c94217842e34ba0c6c61103193a6618e8e988817092427f85ac8433102c10c80dc9e0305d425e868102b53bfe1fd840901953bf677e84a1097e))) (q (ReplayFast.packedGroup 6 0x188c13586910f761eb4081876d011204143158447088a1d9c3da84f9051e1dac17284af0cb104160bb80d301c205143ba87ad020213ac248827f020a145c3b584c70a45041602f814502ee034c0708485028e12441a187b306b60a9c3db84650e71022609d80d30466188c08185c70b96052c0a2817701c21b6c080814701120124025871f09fe1d9a081c14b028a05dc06980e10db608cc08084eb028e0d841b287670ed613f438f80490319034e0a4871302161e341fb85b9020e040c0a586eb028a1e840bb813b028e034c3fa82570209034e0a287a102ee051c12b80d2823314b469340d382921c4c085878d07ee041c069810302961bac080813b092209fc08c84af0a4504662dc813f0d5a13ec31681af0fa1042e08380d30206052c37581490e2605dc08084eb091e09f409d8f67021620242c484af0cb21fd46a787c5006220aa085c1771ece041c081814b0dd6052438981450f4204ec0a387390b6e042c3fa810507e615043f9410b828a051c0bb81010b3e131439c410782921c4c10282010f1a1f842a181490e2608143c681ff0ea21b14080848f04f2122c2ad85aa81a7052438986c50202123c13c848b0a6616ac06981ff040a1d442ad878c81a709e429981490e2609f406980a10215034e0a586eb020e1f440d7810302ee04ec069847b08ee36243008f6704d5034e0808279091614cc2d584e302961bac08387d1009206bc0a487130d8a05dc2478145028e124432e87ed01a611e422384451aea1d9c3f98031051e1f1417283b50a621302069c14b0dd6052438981070fa219743f68049035e14cc08181450f4205dc247813b1b1217ec2fe8601006217b43e280d3042e04643c685b904d5041e29981068217076c3f041078206052c37581490e26040427d84ff0fea1fbc0258447020e17fc085850501421f82083c14b0dd60d940d9810109d6121424885cb0c9a1a443fc83110a2e017c19f82e706b21fc2081c1770202099c1348237020e08d408187d10fc213ec3fa865b02961bac1b281490e260404275848f011a35d42ee83f307ee1a543f9878d0a3612bc7c8465b82961bac0a4802b0e2519660d983651a29192e0a3814b0daa1d740bb8101035e06cc3a184fb0ed518a61b0804b0c52192c1884087828a051c0bb81010b3e18741d180e30e7211842db814b0dae110c37a8533027615042a1879d0f0e0fcc0518201010d0e8e0bb861d0dea04042cf85330296051409d81470da61c9c23187390b6e15042a1875b0e9610fc1f982010152021e43d8419082e21bc1d184e50cbe196c32c88330be618a404380d68c3b04042cf8177028a051c07280e70e7216340a28149028e1bcc2a085430e5e1c8c054887a83a705140a381770e66094c38385330276087410f85410a861da43a782010152188c30e81d28ed705140a3876b01c21ee23f2c145028e1cfc0708774898b1f94247827d0b0e052c37581490e2613143e28031105e20b42d888288fcb124413f857b0a451e360bb878d0fed1f7e247827d04f2122c05180a103b60ee43ef478d828a051c7d1475182ee05140a387e50f1a038c3a84f338cda199429e4d7f80760c126aec3bf1bc532f625584a0912314bc1ec83968efb052c0a2877c900f09fc13981a88efb0024002807a8ab316c42ac472189ca197e01d8325060917c62bd84ca8b9315ec26645198826331a278c4d909e1141613e827903b505de0a2814701f2224208fc02100f104060a2814701f2224413c848b0b5e14cc0bb81470202047c073814b028a03943688fab0e6a0d942dd81490de604ec28285430a8e1cdc397820507ee10fc32f85c9027e12bc7d64505891609e42d68177028e040408f80e70296051407286d11f561cd40d985bb02921bcc7d0813b092209fc1398723045e080439c8f3304aa139c135862d0bba1afc2bb85050e4206a402f87f9008a0cd40cc872b009a1c7a0bbc101028e0514305411f82960514248827f023e1b5c0bb83650a421e8a0bbc49104fe148408086f502ee3e9c1fb813b028a051c08f87270886146439c846108fa08140a586d71f5200ac0eac5f30b9e3eba0bbc519028a047c08081470be205dc0ea860b88c21ce228cc145028e09462db873882ef051408f814702021bd4247827d07e60fd43ce87970e72201c0bb85410b1105de1288fa9028a1e8c2f8814b0dae09fc13984af09921dc40188203011a17642ee860b0d2a05dc28c81570a0a06943be4807828a052c36b81470e4e12442458045009635fc3cc4251892209fc12845f1828a052c36b849104fe0d941b187a30f2e0946261852483ab04040a28147023e1c9c221813b08fa17cc080811f0dea05140a586d7028e1c9c13c848b0b5e15042a1879d0f0e08047da411f82021bd40a581450276051c13c848b01c6118c36987390b6e3eac3af83650b5a16bc799853309ce047c7d385410a861d6c3a5843f07e602a4314886f0cb210541d1411f828e04040718fab0ebe118c0a287390b6e122c13c85af0a6616b479984e70dea08141fb84971f5a15bc0a581470da61d7c1b2813b0922122c25784cb027e1aac2e68441087e1d5c65e875a821300ac04541018202124413f88070292040438981d50fee0fdc1028d5d028e1d740a586eb028a1e8409d81b306ca3d9c0828235046e040c08387e10fa235d4018814d0f89) (q (ReplayFast.packedGroup 6 0x8141fb85b90202052c09d8147020e118c07186d3009a1d7c0d98365008e1d04030811d088213fc3ab4061828e02240bb810701c6052c369802b0de9011e0448177020e038c37a8103020205dc0448061020e038c0a384410eae10fc3ad814b0da601343af83650366012437a820507ee13ac045811701aa17bc2e580470119040e0a3814b00561b4a045c14b028e1b4c1b281b3091e122c04585dd0d2a355c25883bb051e1d52030c14b028e02240bb810701c61b4c026875f06ca06cc23180490dea08141fb85b9027611f42e7802b0206022a026c147011205dc08380e308c6012437a83f70b720404275813b02f2042c39d806108fa19842e7864d09f61d04084814b028e1b4c2478491035e0134046831300660a2c3aa84c705c901860448177020e038c0a3810b0e76052c36983630eaa131c030410b820205dc04480e302f2052c0a386d308c6012437a820507ee16e409d810b027d05e60a38441021104fe01881b1023b040c23e85cf0115046e0a581470da6042e1b0810989f21d5a083c14502961b5c080810706c20d943cc84f90f45041e0bb8089028a051c39c84610e4e110c02486f50b720404247848504fa09e42458273029216ac2718f890b3a14c43ef85db015e07dc1f4879e81a700cc1b1808783aa11f2030c49104fe148a024c08902ee0404275848f04fa052c0a2813b028e052403080e30886039436b86fd0f4a012404382170b12353c3cb84af01a61e8c1fa85bb1aae1a5430585cc810f01840bb808901ca038c0a280870f490126044817700c2038c0a280e50f4a1dc40438177011201840728149028a038c37e814b0dae00c40d887a5020213ac247827d028e16240698107011a0124025871f09fe1e62083c14502961b5c13e848f0b12034c25781490dfa00c40d8848b0bb217742f6863b0d2a15e428d879d0f46130c3cb83f51ac5034e1b283630f46130c3cb4061811205dc08084eb091e09f40a5814702120e8c083858901a6046c37a86d300c2042c1b283630ebe130c3aa410b8296051c369873b006206c408e808a80c3052c0a386d30e7600c40d88203028a1c9c13e848f0b1212bc275805f022e018403187450eb204fc085875e827f128c242849104fe09cc26181ab06b6204c1f18ec0823b052c0a386d30e7600c40d881450e4e118c13e848f0b1212bc09d848b0bb217742e7863b0d2a146c3af84c30eaa200c1fa82cb08fa0a2c21f83bb0eb5046e13e848f01120e8c2c484af02ee052c0a281470292039c36886f30e3a080c0d8803102361cd42618729105204743068178823b051c0a581450da20d8c0a486f307ea121424885dd0c3e022c164805f05320d041ad872c823705140a4814702ee022407386f302961b4401881b104060404275810b9aae183c34b40d382ee0224084827d091e0e8c2c484af020213ac06982170236052c0a386f50da61d7c0858754823709f42478089074616242578177020213ac0a58145028e052407386d10de61cd4394810b83660d946ab83f500661a542ee861f011a005c1654109828a051c7d380e70e6d041e044848f04fa0e8c2c240d38112123c13e814701a61d841d18d4e81a702240bb848f04fa05140a380e70e6e18746a740898112192c0694103822e04746b880d481a705140a380890e66052437d814b0daa1d740bb8107022e042c1338231045e1d0c3a781030f1a0fdc06980d50062053439f40d38202051c044810700be0514399814b0daa01843a4875d021608bc3a781030f1a05dc118874309f61dac39c8109023a034c12984eb0bd217bc35d86910236146c25987e4821705140a381770112041c39987390b6e042408e81170eba094c0a486fb091e09f409d813f031a1e3408586211aee1aec2f685b301aa152c1f985850a821da20c6c3f7040a189209fc1470112052c36a814900561bea08dc14704fe09cc2d9854f1a961d4a084c1470296022436a81450e66041c0bb81170eba094c0a486fb027609e4245858b043a16ac39c85b703a61e341fb82051aee17b401580d4820f034c0a380890eba05dc0a2873304a6052437d814b0daa04ec13c848b020e162c10e85ab0e7216dc0e9878d040a171c2e58108820f051c04481490df6052c36a802b01a6051c044875d028a1ccc129814b0daa0404247827d0276022c2ee810702361e342c2810b1b22167c3a7880b045e09aa08dc1470296022436a80d3028a1ccc0a486fb04fa09cc1f780af016207dc3a94107828e052c04486d501a6022c2eb86bb0bba1d740a2873304a6052437d81770a96041c3c683ef023616cc39c4107828e02243ae81450e66094c09d810b027e09ac1178106827f051c0bb814504a1042e0a4814701121bec100810782061d3a069c14701121d740a2814b0daa05dc080836106ca1d9c27c876a811305dc06981070216093c044410b829605140bb80d301c21b6c08081470b761dac27c84fb0f5e01740258804820f052c0a2817701a6038436d81b30ed604040a38105835e13ec38f4089828a05dc06980e104661c1c09d814704f2122c044847507e60fdc1fa87b50f1a1eb43ca87390c5a1e0c2c585410b5502260a2817701a603843838089040a08043c6878b020704042478279091636442a18f890b5502260a5814502ee034c07086db04661c1c08084eb091e04ec0a384910b8e) (ReplayFast.packedGroup 6 0x1ca626d86d48e4f15ec2b1472588320bc2391c57b02aa040608085488e3f15242d083b68e3b0b4c290471389b21b52383c17f0d1e05bc0a981511e4609cc248827d03b6394c10e81f68dfb054c79181da8d1f39040bf81530d1e054229ec1d10a791bae778815a8db73d6c72d46d599d21b522e1c419043e045c2e146d583be3a8c75e815a8d831b0404386d5019a11c474746d796b6077c5d646b789ce1ada309c6130cca379236ac0cd0d8201dc04346d3989a02645b546d196de1b1604c8c508d8307c41f1836302de3a3406446bf8472076a2eac117067e175235dc2bb027e15a2356c1d11d451aae26b850c8d4f366c70443a187422bfa311c4db0c451a862498e1f075a0e3a34bc3510692124a34ac3df06a20af22fcc5f903991a4626f8c608bab067426b85d50a1919862b883c30d710b1e16382668c9b05e4326465f83be338a32ec30706060bd47878d9702ed196e0f185588cb30f3415d464d9e9a0d3478782eb02ed192e10685888c7700444df46318136025c5bb462f9576026457f462d9572026457646299c5e2cea313cb6301323082312cbcb01322d42311c4d71889188659780991585187e00b89fe8c3b36e4046460f8b7618c47a1460d8c1a005c00a8b288c1b292400c8a108c0b0e74302460b873e3d0a302c39b160d17e607585f90c31180e1e281e31e1918061e287928bff0ea41c745fd89b235b225ec56f097917ee61284d7184d17ce2068cee8be318e432b83b48bdf2b7404b8ac68bdb2b1404b8ada8bd3025c56f45dd9826135c60a45db8c5e0a822ecc1e31add175e4da80191275174616287fc88ff11fc24483528b9f135c62745cd986a135c61b45cb87820a922e4c3c119fa3d0a09ac2630269171e1cf86a88b770f0415145b780aa016422c81108b6711a474b459b94b200444924579877a05da2bbc2bf077a050a2adc1a91d21154e1ed82ba8a9f01546e9805a8a8f084c2c4454389be37f228dc14702960152220c2c108810c661218241063209dc1218241012601521ddc3f90775145e26c8f328a1f0c0c234843a89f70ef42b444f999ca0df227ac01914b11316353805a830309c413d81811d610c6602d837300a90c4618c8310844705c4111816c89873c1402c44af84b212ba259c5710d7112c61128d23095f096c748447d89123d4c7a4447b83c63a8a23cca7b09be2a0a23bc3071f0e3c2223ac47f09020eea232c489091a0eea231c4d709ba2ac2226c393089a0e5a230c2630271116e26b8494889b11241dd4447878e0b540a14445901e0044422444381ea10f2220c2c31251104620a82f0881733cc05e43f7804a0b541e782ba87e71124228830487df026452643b5854a0ce46da8306820f0b0408343a3885e06cc785830686cb180c1be436387c6009415d436189c22a221abc35709c213645514357954a136c5584343882613846764313877a07742b7856886230c8c249430b887600aa175cd97060d0b2e01d82ca85d32a2426c8a80859710bc0d9872106463e02164c4df0d410a7626b835684d713742a9406989be01a2134c1bb1df9099e26b8ee884af136c18542558072381a129c03b1f3909461418f30849f0a0c797423b859a174211bcd8d060503561b380d4846b08ec0194209841239ea119c31d1ef508c625185f0843b128c2e4421789ca3e32102c2d91efd080e01f8f6883ff026476e41d580763e0a0e9c03b1e7506ce2738f068363139c77d40878046021a0d7c2471f25063601287a682f300fc7b54177895a3c7a0a1c4ad1d8104fe203821682770a0c79a411d87fa3c0a08dc4570815042e0118e128213116c6cc41078736041672283bf1bb9040e20683bd072d040612484530b5903961428d1e81ab0da414940d3868206746d1408d878a0a8a045c19d19c6135c28780899b621812043c4ab03e205c2030c44d0b55013610881da8093065c0a84047892e0c541498369060500ce2cd8226805705140a381770e7200cc12a808908c21634024817701ca05140a4814701ce1bcc102814b0da216e408084eb091e04ec248802b088210fc395872f09f213fc39a871f036608c432c862d095e12c435f87290aee16cc14785030a9a0b6c39682a70e6100ae0808177011200cc07280e7008e0954230858d009205140a481470de608141fb814b0da216e413e813b04e6189c23e86bb0be616cc2a5854f0e4a00ac06a80af03ed011e0a3814b028a1b441b083650e5613e439a4033809216e404481770202052c0a2813b028e1bd41fb8205009a038c22186d70e721184023803301a604140434047811205140a381770202011c2cf804d01c61b0439c846102961b5c221853300921bd41fb85b909d604ec3cb806106120d8402586290b9a106420a82e905d61aac42188f10f36050c02e852b053a13d425082a911c501860448177009a038c0a2814702021ce4230844300921bd410283f70b721e6403084f9010f05140a586d702761e8c7d48365010d01860a2814b00561b5a026c17701121bd40a581470da600ac0a2814702ee0404044872708c6052c36980490dea08141fb85b902760134030875f011606bc27d87408117051c09d86f502961b4c0a2872708c601843af811b023901860d98365023901360a381770202011c2cf80890dea10fc208875b0a8e1d2c052887a808f01240bb80890dea)))) (q (q (ReplayFast.packedGroup 6 0x9cc04d87770e0913ce066827f04e6069414284850296051413c848b044a00ac21e84390a62349c0cc884b006e047a1c6c079088907ce36c886b00222072066c4850922017c1ac84f3019a12a413e8279091609cc0f9888f044e0e342b6802b07b210da447c4850922017c1ac84f3019a09f413981f309520a1413c827f0a5a223c1ec8ce11a1a353e69381989a1b001c242848b0072353a670c4850922017c1ac84f309520a1429680cd04fa09cc0f9888f07b2337415c827904fe128427181990662329c3eb4cdd8942000c0008485028a051c13c848b04fe138c0cc8ce31dd610e2447c52d19c11426142827904fe349c1688331033113ce242849100be0d64142848f04fa09e413f888f0a12148c72984a509e612841c685290a620fa415a84c719b90e362428145028e09e42458273044e00ac21b843d071a0e2c68680f4911f063476f887f890a09e42458273012e1d5a284c273090a2294248805f06b209fc0d2827d028a05240fd85090e161e043ea80b1111e21fc0f08882914b09f413c827f04e6358a3ebc4850922017c1ac827f04e6069413e82791166205c450833f033a1b8a284c27d04e607ec0a58145067e142447588a50fad358e0ce88a08dc7052c0a4870b0dc600c43e14791822e1c060a287010f21347e247849101ca347a6b0c14b028e001c02b4d5786760cfc4284d4f8872338a6a5c485091610f446e4d49802221ba3abc2250ead34ae011848f090a05140a4828500160a2455280c703e20f9268fc4a705c5346e1a082a49a2b052c0a28f709a03003c41942b3890a1244159835a99fb004c40740658296051403248dd805609e413982268dc33d7c41382c311b91b660098019102101960328cfd0dc2019c36c4cfd829605146cf4cf7890a052c0a28491003e0d4c03d4ce5881a086c0154443890a05140a38279091609cc67185990a62089c2214599890a05140a3848b087210dc2cc80f499c7123c242814504f21244139802b04aa08921c6c27904e6026c1c68cdb844a00aa662c1bd031132f609d813f05a2151c0a94ca785a20622651c451077132860a9815502f63c6a64bc46d07d1322e09d858697a32eb40b8826305012f2e2f382a2975b05bc0db8170970b070c04a413384c2032c0994b77848a16aa59dc2871ac12bb60de8e928227090c08948ff84863ca21d6c3ad11fd2b861038d4895af07c4011816e958312942504ab19f360d6a552c02301892a8e22582f50879292627e8e5293ff084406249b587d60fa41fd82b882231154088493b84ee0442492c52b0006200c1c948ff8a560e52478c57b0a4e12ac0b2856491c7072430a8cb3011906ee12f81bb050122660bf8152911b140443dc2491b25210e29583af072520be24c8497060a0e541cb845107f211da405c44907f2119c2494803900634ea404c6851a361042402cd970636363c1834803852e365c1ca42d385a6390c26543a1863e0a4a1cdc39b07411ff60ce8c148ff3181c30c87a68fef005c009801911fd1d0625187408d4314c435047f580423652399c3690e65108e02084228303129c0c0426986ea09a235bc691188518c614386b685d700fc17546258c6218921d1c4e707450b2e29882ca84a3094414b413d895604f23f9c4e718891a4626d86908d2b008434a423389ca08ca1fbc4a507ed0d8e25483628fe30a1c0108e948fdf0a14662477582aa1dd40a8472b850e1caa3f6c52909c603923c1c1df0f051f961ba8e528fc30dd41fd82dc8ec30a1c25387608fbf006458447db800a1a3a3e8c4d7192d1d0e01f834d00421d0a3e2c2871ac91eee1a68d008c9b00fc32647b789ce002c00187b70eb11ee65c2809717a114362868db305410c9600383248f6f1a3c0bf84a7021609e40a98d4503b51e5626f87948f5b1eb459a47af8f5e2c123dac6350c72185c3d9c5c51c99071e1df81c68f5f135c58147ad89ae2cca27cc4a31a55071e27c837d0c9e195c655861b038e395a2abc557057e15bc26847a783be3842375c17f1e79071e0e781c70dd513e61df84f919b105060a9815502fa3d3a09ec1ed034205c205cc13d028202e23d2c2bf0b751e8e26881c50a411e8656b809715811e7e1df87da8d6b31947738a3c8d1f129c347458f8d6a163a3acc4a70eb11e762938cbc8f3730f42708c2e8f3330f426e8c368f2f0f04209833b19ed1e561df833b1b75131626f84e119150c963908325032e131477347938386024a211c4e508451e36679837c8f170ddc172478789be30523c1cee700921dd60e7817319b51dc65b9809717791db60058e9c8ed7121424783e91e711da60f08ce28ecf004c4ca476189ce35123afc88d012e22623aec0d101791d6e5cb809717a91d660018e788eaf10e4015475589ba267a3a9cc3f09c2315a3a8cc4b09ba31123a7c74f09c2137c653474f99461374650474b8caa3d5a211c3450696124c190842306090c2e2548562845309cc245827904520c2a360c4a90006025c36047499e26055236bc1e30dad1d160ee80c88e870ae417582bc8e8315ec11884d1038a38321b2cdf707860d92277c4d709dd1cfe570809715951cee228873988aa06fa39bc4e7060d1cd64038e408e671224241836f08760c02398cb5d012e2e8a397c0190e5b004c49a44ef8a2213ba383c0030e0d1cae2738d2a85d705e41a682eb1e99) (q (ReplayFast.packedGroup 6 0x28400080f501ee086c2f940a1828a05240628779018d018e13c827d03b6122c24783b9010a051c0a48063113a07441cf874d013e1c32031c48b091e0ee4042814504f209cc0a4816103a2238403180a101561c0c07082250e21018e0e8848b091e0ee40a3814900c6029437c406384f209f40ed848b091e0ee4242814b028a051c13f8149073a02a446b86cb0de60a5c69d8153194e039c37d843905ea05e437b806310b9039e0a48147028a1bcc13c80e709621bd20b0c27904fa076c245848f0772038c1cf80111055038e0a281470e9a1e2407180e119dd02160428870819b02c40a2814704f209cc3bb8227008203d205bc77f0167139c08f40b1890a08a2042c011104901d63958442809f05140a480c50002146c025c011104100c603a80cd006212ac242814b028e09e4248827f04e60d4c04281a9009e00040018005009605fc38080b30e8a337469381990a42015c2668f750abe35041c9404b816e123c248807505c612141a980850296051c429880f10ae216c23c88510162355c16281971a0e1bbc3b2804b1061013e13f8273090a124403a8353010a06a406680310956123c72082e30a4602cc17984a102c21d14027829307da0194429885b1aae1f62179c49104fe148c24782e305060fb436386c30d920194283885a82c3033401884ab00ea12142488353010a09fc13981a91c8202cc69380b1016f09fc1398485092201d41a980850352205c45886e9116d02c6248827f0a46123c171848506a6214c407885710b6216442882c50ff5021606680310956052c0a2827904fe007c03d877d007a00dc6a58119033101d606680310956062c13c827f04e60a1401380b1016601d411282271a4e06641988ae91ac20c2438380b680eb00c40598285019a12ac015807509aa128203ac0cd006205841ec8177028602cc01384ab090a12441ac80851c8201d42848744810b121424880cd006205841ec817706b20ce420684f305e6190434480b3004e0a14255814b028a02146a58d270ef6001c03c819b117622e435588b682c3033401884ab023e0a1405987771a4e0cc4013827904fe066457480b10e0e052c0a3803900ae0c240c580b7917622e474488b6816714bc29687768163009c0a281490d820f8c0634085819a009c24284911d5100c60668085003e0fa40188d531a9500c61f4853105120334042801f090a052c0a28279092209fc0a4855b000e00dc3bd81991a4e138c1a984a71a3e01fc27f816702c20a4c5528f6507da02c44098835110a00c41868888816305140a480b10e1e1bfc05b8718816302c43f480b30f1d02c605a80b10f55156e1f4853105120334042827904e61c1467b8225095a00ac2ca84a087d30334042801f091e121413e814b028e09e413f82730eee047c01e8cf70ab60a1425681f707d205bc0a1814d02fe00342c3876b0d9a1db4294854903320a3c02b46cd8d9a2202018c14b02921f1c38b80310dd91dee00f827904fe0a142568cb91a9d1b86242849106aa05143eb86cf0fd602c43d843ed8ef61b844654085819a02141f68d2b004633ec2adc0cd004634ac43f800c87db033413e827f04e607dc2ad83ec8d9b22bc45f88b5117a376c43343ed84e609fc0d4827304fa07dc06687011162123c24882e3090a0fb4139827d03ee1b34423880f109a217c42b81e3078a0b143f446cd8d9a0cf441186e911c91c060bf84a702d51b36242849106aa123c1f686cd04e609f40fb86e9118a222c6d288f48d9b09cc13e81f71032204c6d2882c810b033413e827904fe09cc00086cd100e3904042881303ee211c73b8e910dd2221a042c807010a00040a48145000e031c1de80cd154a0774720827904fe212c40b88b70dd222c40c68d0d0eee22d40cc87ed117a367443346f190260044430408584fe09cc0d488c9109a1b3444180cd10320004247827d029609e4245827f1c82161c46286e91182063468687771186066441c87ed010a0ee44638869073e15c437846e9891e12142488299058a0d5417180648d9b09f413980af03ee1b34373c819002221a2366c0cd0d9a22c413f82730ab51b36057848f090a052c0a2849105320d541f684450d9a0cf447581e3078a1ba2366c48f015e121414c83ed0296052438087911b4a20b444f80391082021436680b10dcd208600a880c8fab15c4780477b8dc22344162881c819b03343ea877a8faf1f5c46d8d5711bd1f5e19e834111cd1f5613f8273034a12142488353028e052445988bb1162219c19e88a50e8e027c385477b82960514242849106a609fc13981a500fe11123abc86d0022208227bc7d71175013e13c827f009e13dc0cc47459a961c143bb46df828a05246598cab054a05741de87448b3320ec00a886e8887026443f40cd819a110a279cd4910450cc613c827f033200e4198444390ea0044414438d8faa1b7c031877a823f121413c848b04e61d5a066c0cd04fe09cc0d2814b028a0e3408f884a871b09cc1c680cd04fe06940a5814504f2212c01b807f03320aa427f829303e50e3606684f3071a1664382438d888609e413f819909e60334142838d0b3300f4425438d871a12140a28147091603dc21b85991a4d110e27980cd050a00e43828777071a00342218cdc871b09fc13981a502960514001838c8eef1214245843711b91c160a2814704f2) (ReplayFast.packedGroup 6 0x33f442740a1816201d4004804b053202bc247827d04f21244245827f0142025c39783b903b60d8c251852301460e7c0e880e30fc6224c44d88970a220a5c05b875e8147122c24783b90922028c43540b7863a047a050c0e10162028403a8145029203140f880b70012123c24583b91022052c13c86d9001e21ac4198283052e357c2db40e1816202840a5814710221b64007886b1066360c68640b7828a052406281dd018e0ef41798039008202dc41b800f102902de01887748163012c004848f09161cbc1dc887711ae23dc69d8297057e0c2405888e90167137c3e740b18296051c6c180e080eb00240258299091e12140a2848b02920f9406481dd0452025c1dc80b10672021439780b311f6235c1df8d3b057e0a7c31a86170ca60734672807481670214245848f0772121405981cd1baa086c435802b1a6e0a5a059c27904e6186432a8075081a336a058c08500960a640bc80b302920514247848507ca0324114809701621edc025829902920514247848507ca0324114872f02f2008c0a5800700f6122c00483b9012e077421c802b0436073430a86191966195403a830d1a760afc05b829b113e1054475429b85323bd46fc87d7108902de47d889d11d20efc34240b3809600240f9848b091e0ee414c849101470b8c69d407587020dfc1df88fb073e21e2004c04b0532123c2428145029201d404b833100ea025c0a281470012000407a80f70b2e01d404b80cc801301d404b80cd00ea3dbc0258009114e05240a28097018e0ef406281dd029609fc13988ef034a034c42a803d1b1500260a28149012e03140638561077a07747b7852705321214248848b04fe0bcc0048039008200f4250835509c6148419a80a3057e02cc6f0829681670a64247849105b9028e118829307da039a03ac04b0162028c0598149028a02dc06483bd0536031416d807509460a642478491010a0b8c6f08d3a85b701d425180070296051415f8d3b010a0e6416d82c51d720ce403d816085b70fa4413429b8292051405b80c9077a02cc051804b0532123c2428491004600741ce835b05c634ec073839911da3ae4221816185b6203a05bc0b30146012c14c848f090a124413f827303e202dc00e839d02c206ac1ad82e30a46039c476829b08f1039e248827f0a4609f40c4827307c502de05980a3028a052405b8007018e15840b040b7892209fc0738523016602dc05140e78166028c0258299091e052c0a28491016e0b8c0738d151b16066c19c81f103ba0a64242849106a60a4c17a831d0056086c0e686150d121b7c45588a90d5622b2073c0a30166039c05bc0b1094602da073c27d016607c413f8189091e012c14c849105c6121413981ab06b60edc02580e708f3203c162885681cf012c4768491053212141ad827f04e602cc0f881ab0146123c171827d031202c414d80751a760e6472880e6853709f40f8827f0312123c14c849105c615742b08d3b073211e414d84b1058a1b8c454819d11e512c613e827f0312209c40a8829033a1f0c25a87dc88f3052c0a286cf0dba3ae401a82db868220a2059c0a3016214a40258299091e12140a58145092209fc0a483e502f20324011822902c2001c059849702ce148c03c8d1f1a760e6416d88ed088620b44078829077e0d0475c4443858a0fa6008887285b7124414c848506b6123c1f2806510aa217c42d83bf0fb21ffc2818800814702c40258299091e12140a2814901460b6c198c2291ee50b6e0258299091e121413e849104fe09cc1ce82db0662008c00e83ed0312148c1ad83e383560ede032884910b6203c42b81750f9a1f0428387c8866305140a480b101460314063856106610e76251836381620cc6395811e8147012c14c80a3016605e4251807482f3123c242827d028a09cc0a483e503ea0322059c7610885028e247804b0a520a64242827d028a05241f680a307ca161c064871f03ba073c0e4861519661b644678e4511b1028e14c81490922123c16d83ed09160edc13e814704fe01d4255872f031221ac468881d114605d439e870901461f2a031c17504cd012e0318179012e1cbc0588757009612a41b183e3016e1db415f88d3016605cc19888d104ce2352198c57b0d7902ce2548003091e124413f8f390a420872025c757010a05e439780970006001c031827d0296051413c827f04e6052405981f50192012c43c886b10ca05840f088110562129443a807b10e606240d5884502ea06743df404b81660ef4242827d0296051c245827f03e6058415684a51a7606241cc837d0cae186c72881cb043600ac21c8d83009502ce058852901660392114c48f090a09f40a2827302920f940fa8023018d05e63ab8063010a05140a480251dbe031406381dd077a05e411481f2861b224c20a88cc85e705140a382f2845312b40a2814702c22ba411482f381ea339c07b4229895a0584248848b019a010414b87ed066905e60a48145004a031c1de80c503ba3b7c2568063010a123c2458399076e0df432b861b039a086c01580cd0b2a1dfa0b0c0b70161039e0a28149018a031c0ee83bd1ad5018e031886681570b4469d406380c602ac0e888e10cf6038600a883e8157025c042848f090a051424881490156238401280c5018e07741de81c90c3219541c0840d04aa20fc007882a8157025c0a28147073e))) (q (ReplayFast.packedGroup 6 0x82c23680ce84bb097409c455b88a2154e1b781488a7f30cc61a8511186d149629783d5072d148e73a80ce8a3708e412d81468a1b009c256816d1d4a054c0a8850984be0d8a283ce99042e0584058450599e20bcc0ea44ff863e07ea27ecd671c890c461d7831089f30c347c383db004a0d341a5839107e60aca27bc5d91cbd13ce20384d386d20522260c3df057912d610f899e8963077c0f08aca89271f7c6154133826604da210c42106090e6e1cd8c21073e2be2248c605185106960da81a4891f11a43b1448b895a05dc7c58469029112166fb8479822e174a23bc46908920e9c13c814902c237ea229c00700020af424c83928147031c06784050145111600e8121018d038e00e80e2888700942a9443989ba3b5a211c6150c9e375a1f6c36705af0b5c14943e988da0a4c1b381f287c70e4c2d98396876f14ac1d7800487470a242988d26873b0fe41f2438d8826330a1c5c68b0e9e136c6254005800a0e4a1c1cd0502b10016002880286c7001436d4355800a32820ddc00503750cc6002847686230014492430d800a20ba179c00510150bbe0028ae085b7001440242b3800a2ac2154c00517a10a6e00287da828300140a04295800a1a3a140c005084509fe002865c84fb00143504279800a1a5a139c00507450956002831084a700147c74251800a094a127c0050fe908ee0028f4e846f00147a84235800a0942114c0050529089e002853e844b001478a4221800a093a109c005047507ee002823683eb001471441f3800a37c20d5c0051c69068e0028e1e831b00141104179800a363a0b0c0051a7d052e002856a829300142494147800a0a020a2c2cd062a0a4a09fc0050696114c2494127863a0a5a08fc15102a60a4c69d84fd099e134c25184030a8a084c2c240f5807e08ca073c03d024e3a0a071c1211b5e038606380a384160372050c2830f39027e2718f46810b1294687404f85520a4a019c3d91ccd00c6298838e8057188c35b400987b205da002c0a303e6051c0a58d830062146c01b8445001200ac051814b028e07cc6c180311a72146c0038037001200cc0a880a1000a12142488359010a058c7b184ad0fae1b843c8804f1129021605181f3028e052c6c180310a36000401b8d39000e0024019800504e609fc0d4817104fa07da019c1f30296051c6c18d4b050600ac7a3859519c500ae13e827904fe09cc450400983e60214051814b028e360c018851b1a7200dc0008151014212140a2849104fe09cc0a48157034600241ac803300561f5c3c0870b0e8e045c04f8862805707cc13e827f09520f6465382ba801309fc13980a303e6051c0a58d830062146c01b8157034605440b9802b065e0c240508005090a09f424881fb06b200cc0ac80090c0e079466488eb11f20cfc070408583e6051c0a580a31b0600c469c808481c31a4417740cd8732183a05bc52d1a11028e051800f002a2042051c83300222032015c14b028e00aa050c0050de102160a581471b06047a040c52d0ad101d626b850c80cb136c349404f800a21f41e2889e8097137c6e54033914a22ea004c14b028a0e32002c6e7000a06343ab800903e500ae018805c8013001404c8009031a123c13e8145092209cc0a482e300661114025802b070603240638001004607d41c4848f09220b8c7bc828f0296051c02b838304f209f41d781db090a09fc382804f1d2e1394772404f891e124417184a3085e1af409f84f6805700242478005031a12441718033088a02640a2827904e60524015821b044a089c38280411cce000406281dd0fae340a025c0050132020400280990c22123c0c6849100120b8c0198289090a09f40a28147091609fc1398149009607d414b80c9018a1ea41c580010e0a013c21e80310a9e0cd427184c102a1013e0a28149018a00040a5814704f209fc6c18e990332013c68088108097123c002818d0922002417180230e6a00ce00280990512121413e814504f2124424582730292007406380c507ba07d42538d8500ea02041c5804b006632b4032803f052e10f46938334806709e41398032810309e4139802b1ab20e5203ac145000a052404c801d018e09cc144827907061a6c66d4009800a02640a28149001200040638075088a09e4139803d010901d60028099001205240a28001018e03140ee8075067a34ec1c1802b0436340a03ac48f090a05142488d3b070601d412a80410b3101d613c82730706336a004c14504f209cc0a48009014201d40648cdb010234ea03ac0a100120194002818d0132121413e814b028a09e42458273029207d41ee852f072e210c063843d003a01d405180310b6d028e248848b1d8501d613f848509220d54247827d09c63be47bc85890a4601d2050c065000a02640a2814901420f7429783971086031c00e80a301630c7414940a384fa14bc0a3814b1b06123c248827f05260bd417d8f790a4a162403a40a180120194002827d028a09e4139814903ea0324042ccdb070634ea03ac0e708f209fc13981ab00ea12c40088d0080eb05841a0800f1079019600280990512177a025c4a71a3900263828005810a028400e8023000a000c00080750012012c14c827d028a051c13f827300ca03d407b850502a605540c4823509f20332032c48f0922122c13f827306c6128c15981ab05c60ee469d83ed00ca) (q (ReplayFast.packedGroup 6 0x2ec23f1c00f13e5177e490800f13d912ee0ba84ba8aa7177c6aa83e10aa50b5616a81488633001c0a3831902811f760bd817d028d1d7e0bd817d0f920502372c03f063a13cc10b82971a7a1d7c1dc420d823a083436682ba8aef059c2bb86e48ccf0ca433347db9a76328c1494669877e19a21f9c3f30802052227ec2c109f9112601384488dc3138433b45c18832170225ec3bd097917c6020809b04e515561df85f088f3067423c40bf878202fa28dc01d0105127e107851a84d3125c0c18581099a127c24e8f210df209a438d42fd850e3b4a128c5710aa9013e0018007063e33c41d082511ab6013c7aa82cd069a0d2c39c814884a3000c128849705fa1b823ecc00719e20e8476887cf87e610041e4c34f02910ea61d483c9071d13060018659000e0ae42608213029234f41804423884602f23d1c2cf078e0aea06cc7a301b10a766748e2682e305bc0b8817303360a723d3c01112dd196616786588f4708547ae46a796260054521429d853a366c133465f9efa3a8c33181dd02e205bc0cd81730d4e0a7223cc4790cbd1c9e00889208e0f00444c646f382ea3ab2265c7a30995106e20d8148830f169c0c38185028d030613080c08daf2894516821f147d15861f6828f1a8200842b0444988923d5424546cf82fe3a9234bc0d51c011586241856089f3026427c46958d2a1f3a345c03b0d150fe604d83f887fb101c1fe451989c21462071c09701c5039e24180e68d2b02bc36b4231846205520f7c48303dd142604d85088917009c245468f894e3dd232bc5270d2d16ce012868e8b2714c42d94445812e11122adc00b094111a622586ce87db10042ad43e789521a520b5c4a302de23c40b543e59df20cbc0cb80491dce131c696823086e70ddc3c942a59e2207da118c593052d06e60018159894a0fb205dc29309461c9c118857b09061e8a017c64f1a6a0f0465983e50b7600b405d8115054a0d046548ded015e32ac01782bf0672003c008872f15f2056452c83a113c905661498003000e020c03d819b03720dcc0ac809507423be45758b31094e1c1a1f2c0110c9e32cc1e08ded0cae186c6558003167e2c5c14a87a715dd0bd6225846905ea10dc04d8aa283df12341f381ef07c90de61bc86f28faf0fec1bb814886cf0d9c1ad87d5879a05223e7cb4b03c22d6a3e6cb0f0022268a3e5c1a31c2d1f260ec81468f8f112c233814887df298c00c83ee8f8712a41ec82b48f831d34214c42902911efe0128f8a8f6f07b40f48146890b067424246c989ce10bc17f44f3863a02c420082968807000c36482ba868b0f641a583450952052427984030576000c34247b186e229223d5c2bf04cd1ea629783968ad7100c2b5479d86ee0a4a0fbc0271af907060fb8147038208723c8c42d03a91156011829487f310c40208ed5060212741a58345072a0e5c12e83f908aa05223c7c4a505a2132c20180aa8f1b167c2d0833481a70f140f280d28f13084c14b43ed85a20fb209ac07b026a01f23c0c007076d10ee17f8303008210ea3bfcd670119124639789b887370e6c2488c528efb0fec1b783d508ae05221f3c483091a0f9a3bdc4e705fd1de61a48021059a0ada3bbc31502911a2e2738ed1074233c41b4868a8ed7067414e476585fe0bcc15e4763868217223b0c905002a24d23afc0f5007e094c1a38e988eab1d544cc475789ae39ba3a7c03f04e51d361cb83950e8f0f4c3a2c3ab02911d0675f8de48e7b0c6c18a834b042612a432c8148889f015c22780588e7712742a4473589321522260c4a909811c9e69d823106e2094a38fc45b0682344a38ec4890e751c661a3830287db0aec15c83ed0d911c5e15d8c9705711186238807708c107ce1b881f28e2316ec15f8c8d1e850e36270838c8e1f00746c24219819608642b444bd897a15a2386c3c30f1a380a385c4e1067a0e32384c9910e0b136c4cb470382de054c0b6816502a104f600f813c8dff06847a246fb83c6238a37cc4ab02fa07a40b5461d8ae20f140f1861c8def0d0403a46f582f60542379c3730a011bc60f080d28ddf1fdc376c6ed1272003c50046ed802a004448446e9802e1b9e47e801113c91b8e19e8cb5052d1b8615e8e010a091b7e26f8f168dbb04541de80ce8db700fc77746d989520f641cb840587260af47c5846908923d540a443338812101424684871a760cca177c147046e096e1228154844b096c112423984720bba367c46906ce0522366c4070b091b2e25284d10e3a1332364c46d03e51b0e16884a507b214bc15d82b5000602ac23b83968d8315ec29384a30ac60a9c3a046b7853634a2355c28515811a8601d82728d2f128c3934693960600444cb468f87c20d2c15b461383a2184c72b468b89ce094c147842b06091a266df8dc31cbd1a1629783950726106c1e481488a130104218830d1676142414782af0721142618a831b1a760e9c0a483d306960ad20b3c5711d4105960b281670a1119762568ea48cb707a40f6823a8c470dbc17146079e1e050c1b382288c0b139c29480e484bb03dc12e80fc8be707843ea45df804a0ae22ecc09100ad174e75f853a8b6710bc1ca45999b7e0f1431a86a30cb51086273842087fb12341fe814306b5165e13682770351161e2348358898f07142638f248ad70b6469d456185ba0d443b1455f88d604da2aec0dd0292) (ReplayFast.packedGroup 6 0x11c40a541838b0a38c40c1865c88171064661414b9c4a052a1e7cdf51bfe0ebc1e983cf06b10df619f876a814f0f0c0538d6b06fa02942054349869238022e4c2c907321722211c6351966178c211477980262c321b8c53103fe10741ed877906e11f6620a88628f9f1a6c4da43ad89be309a183c3070fca08720fac4a5075a07d413c478589be136c64f46ab8a521aaa36dcc390b3e30d2334c0111621180e6b386688643128c190404b8676012a2afc33f1b910dc61d3880e856b14c401281ff07b6109c1c9813301463e54137855e8357129429886c305a206ac1d783a70f1e0ad41b88e1c8bff2c1423cc33f08f116ce26d8862871f045c30143218af6195c6e08564860f128c7b042cb89be386a0bcc531085e139c00381b3060e0c8418d838f02f234ea031c2c500c509f6318803b04fa0b2a215c4a90e550ed624a86550c6e0efc1da44218076139c2108303060e10ac12a442180760d3c1a38255084104de1378136812706fc49d809288a300444c5433586821daa190c31508a20c742178334826b014409a42eb89ce1b6c21585b3069a3d3401082eb04260ada158c31f0e321f620b0c2bf1cb1011e0238785063e3b440b08d7e808f00ec3c28cf11da2011c3e7427d893210bc19084e7060e3e1c158834b04f90c861e385fe85b70b6c410422d845a0c82440c4df1b9d21fe1848d7290fb0a4c0c583091d11214e26f885290f30b1474f470f81321c3a407c099101d21de0ce8da68d330cec26f869890eb0efc6fe465f804e197a439c2bf1d9521c619d8eb907320b22437c01f1b0921b670a849490d700444ba44058a621012434c3bf0a85219e1ef830a90cb18dc6df486390c633b21a1c4130686218e1cc8ccd052d2186133897290bf0cec1c6485d802225ca311c6230a5e16541d4485b8eee0f64297885790ae0e4a42cc77707b214bc3d1864a8bb70b1419d85da90af0e9c325485580420562429c33b196d1fd62bd85271ad10f8e1ec852f11220f8c1c987f51d2d21461ec86568a3314646f48342909f078414e478f9eee33ac3c78e2083570f3c0d547778eee11a2426c2831a4d09e601082790575101601283db03fe02642024749846e1d22303c60705251c4632a8710909712ac3db85648af30ce42bc484987323b123dac12b1b1513c627883091cd1071e3da81c71bde39122d3c02502b10e0e1a0819d0705061e2d38187028e147410e4269895614bc14484a102fe0a5413481531e460c440ed45e7878a02342f3875c88d711ac05147e1894e05fc26687e10e35188e1d78e190c4634ea234c311104238643d1846905791dde1e983c7075e1ddc1e7814884f309e415c4847804e0a52422c96b00222b6237bc19d0ded0eb620e83ac84af0cfc12b4337833a342a059c3af1c3234ec18482bf01650cd62988337066a0ebc7c0484187b602641c8483f80222b2a13cc3c704f115762ae80c6907b11b40a4483b9762004c4b24587843e29a2099c133018d03ce13080f30abd02b674480ad04cd11d61ac858708e9192e2b1864b0ad91d16012809907b6353415b880d09320b3423587450725082e1ed8099004a038206dc0dd01b6082c419405d83b6090c02e48399a5a08c21d8c3b119e11a162978685084a0e5241bc03b089d20d604d8f851da920761ba80b0902b087c0e5406189ca085c0308500879313944464347868e0f22124c293052e0a5420082e280c3092403043f9903a20521ebc0b10a3d04b604c83d7003a04b40514301808210c476a830119620fe23fac4830fe920ce04c8cfe906300ec283482d8756106c0a48305102e001c1cb42b587561d1c3e587c107c60ad240ec3a7059e0a4240ac82d028a20741a58814905b0c5c24b849d052e0e9c1d58293059a20ac0a483970696000c15e4827904e3d32070c0e1019d10a604d882d06de0a3c1678429072120be04c801d014520960d180308e6b209439a482d889611441c8482b874e106a414c6db104f125c3dd425b8236096c2d64825848a16b2411ce63048309040cc4821875e14ac1c74475872e0e442958474868b12a429783450ac515ae2b586c88d7f055479386be862f0f4c1e3831710420b34149482187a60f1c18b8747052d20760a2841b05fd1ac601d804f001a0abc1d041bd837a1ac240cc17907411f5e02782fc8fab00fc20d814906020954116809b01290c3604d830c87f30d341fc47c7807e008409a87d705711dde22b8e188d03388c0a444bb86520a4a21ac68109750f3e1668d3a85d7139c0a28021007e1b6c1a68f4d05d6119c21a8ed1079e02521efc3df0fa91b2625282d10995134e18b83ab0d92134c149432186b61b2216dc7811c320b6c7154095826a025474082711cb90c5e18d87768503010418b84e500820a04181431789ca0c8418b87c706610bce25283a2854f1394093831d028a0bcc17f82a70161205e233846d05fd1c6601f8718902b38940a445b39e9a112c36d43cf804a0d342d98315056e0f3c0a4481393f60044481481186563892407c5310292068c1eb8396901b07fc1ed84991aa9202e22d83411d65201e256839308920e5a402c75d19e6381216ac4a51f160b5415d430d808210c4186423585e608d2401ca150fff003c4a647fb80222c9a393c72714a91fde397895100222afa3fac48108ce0b9415a441b884a106a3f5cc2d1a62))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc17381ab03460ad4445836103c6102c15685a901363a1c2198e6707560e9c3a683d3059a0a4c1f48327047e125c70080010dbe09743ba82471e5516a62d48011002a204c4808479121d16a61f184930aef137c36a44939416003c4a143e38aee27ea1b0c4ad0a1a181c072877702e60afc26a87be834703cc03481a3055e0f941b0891d002229421b0c36100220b9c01586d512ed0abe298809b1d0e10cc7338d81074e1d3415784ba834701a40798531095a009c42687770f4614343038e2302f605f416681a30e9a0c6413685ae86c32b442ff8ae283e733a43b440858ff62702034c2e700d20214079c72f01b721644c640858a5e0f6425486c308d202141f180030cb2192a042c4a907b211a4361852f0136215a034c08505ce036c3a3808505ce036c1428085004a026400683db00d212b442381431e723d542048eff108203cc0634069810a0a741b0867b09261fac0348bb1185630b40f081f28927021414e83610cf6004c4c5801312ca12d44ce8dc5133d0d8644d860d09c21bb4727861e86af36ac75e8ea2853b25dc0098be0822f1cbc4bd800f1455021608b80851232004452640858c32045c1ab836108160f94042849315220a7448f449386c21b52205c6e7002a003c48b43578c32045c173849307ca388c1ab808508ee16a425680270a1a181c3d18d8102e60afc166814907a605dc19c88610816247c0088a528817102c4478ab48b53186424983e5022e246c5398a7114da29bc00881e30bfa16a2249c619022e1a9c359849313d6005452944938c0e0afc2868173095a211c3bb849309c21efa359c85b125d1a9e48d800f13cd186608b87468bf32a2c009891e82cf1ba42ef4117822e059c2dfc94f00222af20f9c41919b216fc2fc861900ce33243594167822e1a9c0b387f707ca07cc04286770b8a1de44af8b970de62e823bcc6770b8a1da45b741678d4e045c3fb83e5010a11dc0b3883f12bd059e1f281f30dc214343038173057e39b40b3895d00222b22370c94b00222ae2353c1171005052e4a5800f1425045e08b814b1366004458e414b822e1a9c455877907ca02140a589b1190e05d41658c8882971b842e2814a8ef3045c3bc8c7b002626c23bcc6a7022e07943bc843913591de600887789157045c453cd19120e005449b46a789c2045c35388a107ca021423b8e731146229c286860702e60afc454c167135e004458c48a792f222960088ae4914726c40088b1a91431cbc394c9a100222c32353c72f0e521e0c423850d0c0e05cc15f86a7112e12b43bb8167135e003c522489790b626c23c1c979001e28a2394c9a1001e290208bc11705ce225c44f872907ca0e2c36a472991421e0c39489dc9143004c3c187291925227e44e8915002a252244ec00f0022284244bc897022d226e44d89c1002e244a44dc00f0026291a44bc4e10da9225648280171319045e08b8492911f223c00889d70aba278a447cb410aba2d222e1c98900222bd2249cb0b0022267a08bc49309c2223c1f28e23010a045c25680270a1a181c3d18d8102e60afc166814907a605dc19c85c310c3224c008897110c225ba449cadd15b6099c56f4117822e261c0088af2822f13840f181170b5200444b18d8106221ab44c245a9959e388c1f28d81062216a2042c15906220212447c4e10dbe12b4423850d0c0e1ddc0b982bf0f7e222e42d8913002a251a42dc00f0022283a3dfc7bf10b6005448681671221216e49f816712891efe0078011141a1574503478f92c6003c51146df902600542bbc00f1265124e249872f10b5124e24981e3022e1b7c377872f12f615dc4b446df801e00440098a0115ce2b542bbc0271b01045e08b821f083217e22aec1e30aed11de12d8e18853b2a3c0f2829c855b38641d787771a763a2c1b782ad104911d60a98cc502a901a61738c7900d2103423a849903fd01a60ce86df00d2190408a8cab198220ca23ac09908e9036e012809907b6036c24c839708ee001206dc02501320f6c3df8d4d01b61e8c7a984710ab9022e2d881e1011515ae0a98aed02a9052e0f28c111c4e262a09bc4df09c231b206dcd4d0886009404c83db0f46052c09980db026e03720f9c4db09c22e7a042c1f30f1e15ac042836b0d910b562438481078e0b52444c99d110f0044584488593b600445a1485b9386004459443e390b60f8a19fca53067e2c5a23bc477074e1d1407048839e7212041ac42b587b6026473382b490b3004457c44d3874e134a416c3a7105905c601381708d7712a435d47238a4e1c8a0f9c31703e5160e25488588ad712342b544f9863a0f22030c31d00c1130625484c086cf11b41b341b989f220320c1c1830b0506ae0dc81aa8feb12943fa478f894a1e3a431c315052d0b4e25282d28e8f1cbc3934457874e1d1a1ebcf2507ad096e22b825a8ac310042b043fd89020ff2247c467091d1b6629786d8906b10c441a46b1850a1ac23e0c31b052d112625684488e4b0a246e343a98a5e0ea232cc4a90cb11b3e25386ce8a131384392449f8a120c020dbc1b7093d107e2558ad6827f0da409f43cf8136107a0f9c6c3094a0f3c3c783d303e50f3e18883ce83e70b440f98e1c8d9312943c786c91c1a09ec2c2476b89c2137c603447587b635543df847488530044590441f8f82107c3a6414b804a0f6c3d184290416) (q (ReplayFast.packedGroup 6 0x8416a84a503560b446fa8dff08ae0a440728278804b02b400480211aa60094582803380222662012c0f3012a00cc0d38025035e092c0c041af835e2d3204ac009004200fc1a68145062e20a43eb80948497009472741a7806603cc00482eb0496069c5b985771891069e00482eb03c209ac5b38b7109be069a135c00905d609ac2bb8c4084d700241758e4f09be311c4c8826b057e17ca135cd3b0daa0e6426f8c470c262bf2125c00905d6167c0158e4f1111084e0088994806700cc0dccd2512ed069e3568aba812b109404a419d8b6216420c0cbbd18e6077c6b64033830206740198e6b00662dbc0c08033095a1ddc1098c4518d6316c63481a70d2204dc298884c834f15740b9850c830338fc019c181033a00ca072c32b0d9100ce0728009004200cc0d340e58012008401980e51aa62d32072c0090042354c07284ad03021ddc1098025006614340b98bbd176a15745dd4183824a03fa0c0c1ff006620ea072c033095a00240108531055e060407281830f4621340d5877700560f3c5ac8b4f16a62adc0dc8b5483070394019818303ff3aac00441838e5e2d42072c03303020abc29884ad0012008407287a3109a00ac0d583cf030614343038bc3178a07d60b987aa835700841a44183895a1ddc286860702e60afc449818317aa099c5ed418383c6060c3568bd28307099c2ae8bd8830300240108181088e0bcc0c1800881cb00cc004802101ca069e6a98bae81cb00cc004802101ca354c5de40e581ca069a0c1c17f0eb2060a072c53109aa03920d3c1e30066333c10d81a683071b2c0fa8182834f0024010883b007a026c2198d81049603f2019c1a7035600cc0d7c02516ce2d845b98b75043e16c42e041ab834e00cc2568531035e06ac4268777005612b45b08b6b15762db45b881b983a2197a0d7c1a700661fda0d3c0df095a0024010834d0e861eec24e83c707a61f1c24487d4806703cc01984ad004a002401081a718e6312420c8cc719860c2419c81771c02115c14b41a781e600cc0ce84ad0eee00940d38c0d1836304460b84190ae2330c2bc826a834f03cc01984ad0eee00940f18e2d19ae087c30b8c711baa2c2a0cec4ad001200843d1877703060b4416982791022132a019c0f3006602b62288af6806706ac29884ad109a14340b988890056078c75181cf02aa062c0198011160202b45814033932e02b44ca402589be1d42004c033033a00240dc8a69033a2a0c0ce8a75006606740048099004a0f6c78c8a8909ba087c6678cd703ba17dc419811501d610340ff880d108212647aa813f0885002601981a7051e0674723819d14ea06740d381af00122984019842b15120db453541a7834e06740d78a68834f067401981a707f20c7c20541a7833a29d40ce8a83033a00240d3821f09ba09f45338cdf14bd09f610f80df067e0db453841a7833a09f45444009833a0acc5348033033a084c2fc819d0066084c00481a71505084e18b821307f1069e0ce8847034e059a12ec5b109ed069e01982af004e1f5c17e832508c6069c10f8677199e186c0ee825d1cbe298212ec4ad155a05c455741a78e5e2a7a0cec03301e6127c18b83f905f20c7c18e821305ee06740d38bab17ba2f1c5ab871317ad069e0ce80f300660a3c1fc831704260be424f825d034e2f245d282b5169d069e12e819d006603cc147831707f20c7c10982f9093e1a5421c878e833b00cc07983f9063e068c0798033062e0fe418f82f7093e08ac10981a7051e0be40fc825d033a1e0c5b082b5112d067610f82811de6077c0ce428197d6052c10f81e30b621f9a12ec03301e60c5c1fc831f05ee227a0dcc431008232c40dc419d96ba2dcc5b78b7503c2067410f87d2801314bc1ec84a9004e0a54004814306163e2c1fe82e4835f00cc21883010136010414085b5072e0d2c295825d035e3c9c77b8154850300cc020809b060210c41e383d30502095412e8459066212741ca88ff0ad50ace013803301360104159427d806609f4377447980222692234cafd03a2311a019c0331322004457e44278e5e26dc20ec011163d101600b8a4a87db32943568b38868b19a44d2431b98ee004c4d2428f862e0fe418d8145068a13043e1828f0d090e464e7830d80222cda17cc3f9062e051404c82f9093207fc415839285f3009404c82bd08860be41554213828605dc1a5821285ef05e478c42b3861a10c418082f7093a09fc7c3834b04ba11641598149078e0e4217bc3010862201c072839507a60bdc1f68f0e87d3078421c436d89ba161c6d443618d9a133219fc4dd1c590ad60f28438855f139c29880e48347124c0088015121d01a616684ba80670b9c0348531034612a41ec8033055e1bba019c1a307b212a4034853105ce00cc45082af8356160c234800310ad00ce1738069034600cc1ec8531055e06ac2c18001000622441c98427083a0e9c0a482cd06521f0c1b6844e855f1cbc03481a30952101401982e70fee1d1c41d82af053a11e472542af87b212a4013884700123e2c44141a38346229c0d18069056a16fc17380690a6203cc0d581a306c20abc1f2833f002226ac4d48979123e26b42ea8966867f0cfc5694361895a143430380e5114639cc3bb8173057e1354454433f94a62c6c58b8ae5067e12120d1c069056a068c156cabb002225320d1c0690a62) (ReplayFast.packedGroup 6 0x2a04174820b0d5a29f40f0843104fa2a1a105c4d91d7e082a101c583157506961a684530fe101f6010834d040601f413181a485a30b4405d45a986560ecc14b459180222c0a2c4c3af076e386469d817906de1e32211c1df0782108c38887f8887b12041fd843d1041161e272831d03f5160e34d8ad08b03242c00a893c8ac30b042b0457995fe00444c9457784be0322081c009183a14bc13e81030862307a233c48108ce192a2b4c37509991586161899489ef393c624406d89ee0c9417e8e9b00da074a2aecc09184e29dc3788c2a867b303436a8b66851b0cf4669828d1d9d155e27386aa8aab1b545b145438476054227fc2bf101513de74d81d31e821c8226bcb6f09ae2db2278ca31002e3072270c0250aa9137601d84c889a728c4007898e899f1b541418c31185e1f64267437d986a30dc53c837d1865133e5d9869b16c9132627384fe898b00dc19485d889872dbc260cb6b097721e44a6430f861e383a25ac9ad066a26aa239c2a305420ef419c8472893f142434688148933137c19d82a1197e0bb21b2c70d00ce0d9213bcf2504ee16aa0d5c3e7004212a432c81ab0291125e4fa800f125106f60aa81530ad606f407e44939bd23cb2247cc73187a071c62b4485988230bc19a8c4488c704ec2c443379b6e0cdc33c817308b3054c0a881cf031613c20b8c4ad02e1115e004871685f304ac17c40a783c6029a229c1450981106e1d587c0827f100409f43218a4e0c82203c03b063e013c1498cf105560e6471d81d487af049c18e84f91c3a0f5c13b8d9285b70484144852b075e0b6c25088630f82106c39a84071c55112604d800487930484272831d052e0f2440e882c888f0024222c98f0887004457d4439984e13746164437933226744348990886b21e455344258b9e3142208cc6509ae31aa205c99109c2267a204c3af1c3221cc69d44059892357461f44039466137c51c43fd9a421eb21fcc3ab085e3e021fbc787181902860508c5c87e701042834103867a21b40818cc287db150c0818cca8143308c0508c5e8127024c26181be808f125c02340eb8bee185c07543dd875e33c213cc31f086220d4711881903a903ae329821f082e36f40e6827901d50b8614284e5063a049c17083c887b7008c6bd43d989c6009c2568145063a049c1498f5507b105860b9816084ff12b400384e7028a09fc1a5840307e61e221ecc13f0ec90f4e3968af8879f262c43c8c10878f00243e6435d840a1a0207fc35d01fd0e5e4d5801116290e5604785b6871b004459a43878f0a1f4464c4371882a16ca1b6c3ad183d0d8620884151bd50d261e084950d5218dc1a44351939200445974065867601921a7c99709ae26621a4c3990f4a34ea19fc4c5181904de09b8750866300444c7431b971e21e44aa4317858a37ca159c287056502361e2855701190c065e5875c81ff03fc630423d86c2133a07fc4d918d903de07f823d01ed0be60f581a104c909f604c827c8433026410c42b18e9e139c1588178854b03ec14b41c5804e12b415281c51e950bde15382170892049a179c5110e290bae0ba85da85af0ca416b42af8512026415742e586b60386240846d08e2038216ac487090210da169c2c504cd0aee20b821f0f3d09761c38568833b0f1412e40898ed202240ce42b7894e0e8a15ac3bd1bbd0ace272876e855f00fc65d428f8586202a140c023167509f61ee87a8843312ac297802303e20f7410c427983ba1b72135c3c10b9106c618e84e50a6206c4416848309a509466f381d481d3087c20b80e884170e7c29e40cd874233c415f80cc83ff0d3c3c841a78af615920cec34110ed060600386e50a0d048618e8e1882330e9c3e540e5886a389a071c2c5101501ce1cf8072818f1b545b440a3850a12a408c4077871a3734753407383a21d02012c61b0f650026012809907b600240108073069a1eec41382b7093215841c9407383fe031c422802501320024010828501be01cc063831b0012008401280990db2031c03b81a701460a1465c81170ea2038c2028c8e81c707840728cde818f0024012809901c61fbc30f82e7001200840128099050a07fc0908073818e01cc00641218e52038e0ff80e280e700941ed800900e61d141d38452818f009404c83db0012008414280c7041620bc6a3884081c7038c0d380090042009404c86d9050a32e409b81211c9e2ef2090c88b026e337c25a800f0dad038e39781a70012008401280990db20a140718eab001a06045ef8ba3026e19c46888bed17d604845f44181804a0f6c0048021095a05dc3d180730415038e17381a70012008401280990db20f6c03b818117fa2fdc5fd8bef01462fe40ce8bf5094a0fdc6a6833901c6191c5d3419d8b6219c41288d1103ba36bc5d38121843e0672051c1a7004a02641ed8009004214ac6578393091e3a5c09080a280ef00941ed8009004205dc13583f71c8201dc105426b804a02641ed8009004212b40bb81431e720d442438f550812111431e41a78012009404c83db0a620e4c1b88021034d092e203826b0c9500960048021004a12a41ec82bb0a5e092c2b1885104d7160426486fc84970024010802509520f6415d852f0b063ce4203830a835f005c51341a7850a32e437741818ed6300426e8c0281cb087c1f6409592fe00445754025804a03cc25287770012))) (q (ReplayFast.packedGroup 6 0xae11c8033017600ac27b4239806611e205dc033017630ba0f7c0810af6128c2938657056a159415f81ef099502ee01980bb084d087612f8564834f128c2938239034d02ee040821d030a05cc05d82bf056b15ec25185270cae1dcc2b240ed81da195a10ec033185e00cc6208c451886018c4c8420b8066109a080c52702aa040423a40338102082c2cf803301e506161838150806702042c8820b005600cc07282d7030a0cc410e808084d731542118b72843b00444cc8437067610244c9418584e2148429484a30af602ec35e821d057e0ef42b2817303ba182419840ed87aa0d72072ce3d0476150c0aa81850f9100ce072803301d9039601984510b220f941c380e5099e0df2072c3e501020edc1d780991a760afc619853f16ca263c0ef80e4806700cc105826b054b1d9c611426b8102167c00c8c25131a0bac61341bd8032308a019c59107ca1144019802b042609ac1f282a508460f9414184c30fb200746bd81bd12c90a966278581132509f662f81c7189900ce0408e19075e0c241948d3b057e0b8c1fd8821081a1264019420b84160cc2128c3b7075e026c69d83730b6d082e10582510022267c48e870b13250946105825100220064205898d13260a0c211894d0d36031a105c591041609ce00c870684c726a425a891e84a322842c8820b067e187a105c3e508ee0202081c3111c320ebc7118d8106520fe469d41018afa0402025c33b009619043228cb30ca60a846f78eda81f7003c50440b7990a269c63f8063190102060408103016e164407d83d2816f040c040859101f602dc3978c28816f0204128859100da040c07d8009073600640e88009041617ec61085d30d5a171c2b7855103ba0ef405b8c2a81f7002407d4251820600240408c15181e18640368c131b6e194c203833c820702040818afb0b2201b45818b0508b618dc131825107a5098e081808115ee164403687af00760dec1318b0b071609ca131c103160e02042c88b0507a601b45818469066e2942081c0810a2e1644036810309ba098c1cd8357003207442fd8f3284c7020428b859100da040c26e803b06f609cc00c85fb0daa189a081c0810a2e164403681030b6a040c04085170b2201b407f803b008e0c7c67883a103f60e6415f849d04c609f46298c39056a0a92131ccf1073201b40e885c1092a18dc12841038102145c2c8806d01fe121400c86770c360dec1438c2d185207443568cd1102a077c0f087eb0c4a2d8c61581030d36098a242c0810a2e1644036803b083609e4234831f19e20e842428399057e14f46318c3918d22a1437b8c5c8a7b03fc33686650a7916d600c820b985a30a4612820b1841145e0408c0b182a186428b853b89ba0cf228bc08100da304c22d8637003230241288c1b010201b46098c17181211a419b8a74854b092c2b1425180760c7c1d081fb057e0a94128446988d233c2242c2d7012511a61d3827908360c7c1a381d51056024441b43fd8512191a1c5c6d50c5d0d5e00c8c2881030204079433d80323022040c59107ca0204606846915fa0cf461f802b188e0e7c799433d867a16441f2802a867b16447118009010230346238afd08d20d5c53d83e518861ab419e81e1189218441cc83a70b92203c16b848486af1c3c19e40818b22020400483e5015a0d5c1fe8aff0daa1f6455d867b15a10d5e2c883e50c1a0204004859106ae19ec2ec4357815a16441f285168103164404083e506ae0ff42da8afa86af0cc42c883e500560204135c1fd00222472040c59107ca02046908af715f61b541358abb0e1e2bfa040c4510cbe02042c883e50056133a040c59107ca114432f802b07160a0c32c80810d360044063c9930fb22592040c0c7038e1b541ab8cd716e22dcc0ee867903a20e7c2e384a30a760ef42b780808cb316441f284510cbe00ac14186590d36176600885d91325197e228859107ca1c3c28bc0110a2d196601584c38daa130a28bc70908931b544a6438b88a211242c883e5071600444cf8343132511262c8870f0b220f941c58cd70cee1b5430b85c516e22dd45b68e4d03a22dcc28b88150a5e0e642248b4c8c8f026431ec01d1971187e00889a7068626ca30cc0151459184e1c689cc883b1cbc20e460d80221c222ecc5d9082a25922c0c2eb18a1136626c85808be700442f940d581aa0d4a199cf9701ba0ccc14b43799eb20e7469d41d3802a28fa036c32500da074c024819709ca1fbc1bc45ff802a28f21bcc3790f2517f618e829710f608c22f9c00f14050a9617d8d3d054a0a4a2a3c13b0a8d03ee01d8cf1028a1ac4023831f074203ec3dd87388bb7049403c45d99dda266a2ebc9c500222caa135c28304d5175600a8a588ad715ac12185cf9e523cac14b45c9988e312c28b8c42864f0c9c11b82308b8330f428b8c3488cf119c29245bf80222cca1caca971536395454e40ed8022175a03fc0ed00fd00de01b823b072a051a2dac1fd14a116c61418aff15fa09ae582833b04d607f4101ca510fb2080a20bc4170b1d16be62484df18d516ae39784388b2327f43b04583857e13ba26cc011001e2812174c179076e0ba21fcc43d05c50ba629881b102f20fe42c9427d987231bc0e38c52837b06f413e8bb700c62ed213ec69b0b22018c5b541bd96de1a6c5dc40fd8836010421881bd1046044c35f80fc84c7) (q (ReplayFast.packedGroup 6 0x2ae1dc8ca31a7a0bfa045cdad1c660552044c015144d020604083e512060054499408187ca01fe00883e280fb3b840a9406b89ba052a031c3051e7e0c0a02cc50f060900ae0a283d70466094c0934025810200ac2c88059020601f4040802b00c601642ab859100d6129442a872f0f7630ac6138c2d077a07842ac80250d4901f60158059010216440d2806300b22154450406b894a0394138803b00da149c2bd8185043a10ac36087230fea053403f800900421fbc04181250139016603180810056164401d806d050e016426a85dd00d601f421284e10b9901f626a87bd082101ae031802b050e020402c84d50f7a164403685dd0076104407f85cd0d4210bc04c873709ae0ce443287f880b30224727806b0fbe0162035c08100561644035806301ca09c401d806d050e1ef40c284e70175016604480810056164403e806b00c603941368e3d007601b402c80c70d160c7c67883a105ae0ecc24781bf1f2a044415f82530f220ce411080ab187630d461b808b14f102ae015842d0102164403180e50252037c1388e3d007611cc31a86390c6e185c2e287f91c9a2dcc3b880f701910166044808100561644035806300da0a1c29387bd094615ec0c284e702e61c8c0a680590eea307453b8c2703ba13ec1c140898056164403e806b00da304c6058c0f14ea02246048c15051e262a044c0810056164453a806319e20e841cc82bf182a1ff408283410642306203ec06b010200ac2c880630a5602ac03e808901a6139c217859d0436337c3ef40d380d60204015859100c601f405580d3187630dc61e83e914f1034e0558e4f00d60224040802b0b22018c03e8c6b150e0d047b6899c81130204015859100c601f405583dd06f63074615855d14ee309c0698089077a189c78c8c2c80fb0394138803b00da061403e80bb8e46053403fc1090a9d01ae03f80ad0176055c040802b0b22018c035872f018f00ac2c8803b1842307461581e109c20efc01284e70d4a30b42ac8c2681770204015859100c601b414385270f7a128c2bd818509ce1c8c0a6877503ba159203fc0810b22018c01583dd07fa01fc05d8e4f0daa2dca05dcaf71812302c5b0898b058630640f285e680ff01b41ee80e504e2061403e8723034e053414387bd09ce15ec251826d007601fc2db809109960b7424385ac80ff10c404d818280d738f4072803b0d160c7c67883b105ae0ecc7ca8253068e07fc09881d50a0a08ac227806b0aee146a035c1f9013a099403582fc80b300ec18f83a106e60162031c07f160206f4040802b0b2201fc6088063008e0f7413e8c3302021ac43dd407f8e5e01fa05bc0b70b2101fe015859100da01fc05b84dd0bf502de03680fe80ff01fc01580630102164405b80bb020230ac61381f314ed02ee015859100fe018c05b80210fae26344278c2a816f0204015859100fe02ec34583a1016e0afc7278063005616440368c65187631ac37b8a868177018c7278c2a816f01fc727807f0056164403180b7050e2c246158c3b18e63154678826b19ae108c1cc863d0ca63d5c3b840b7805602042c883dd07fa155203fc081005616440368c0918260e8403f8101057e305453a880b181501fe0158591063e01fc358882680ff1644015808119e20ecc1d8834703aa10341ee839900da177467680b680fb02ec0634063805616440ab807f00c601f4580808100561644080806d126a05d45818b05058e2be2031c07f160200ac2c8807f00da2c0c582893500c62bea0d2c101114101fe040802b0b2201fc0ab807d020703cc080c03b063e33c41d0804f028a0ecc15582530f22024a03ec4a900760d3401083e7034a1eec15c83cd0f16095403e8058818f139c293803b0be210bc0d980c71f0e1cdc1918367104a040c2ce407f842600442c8802b00da01fc48e8999131e0cd44cb407f802201fc00c802b0b2213744c640c7885e0ea203fc081005616440ab806d0202031c13981d703b20e841d8807f05c608ec01b80910ccd031e2c883fd00221644015806d01fe112406380110056164403682631345040e2d185411a46159a063c02b0b2200ec0ab80c71e4e05440c481c300b20c7c45040c78056164429d8591005602ac040806d02ae04040eb823b00fe228205bc02b0b2201b405b8c8280ff149c01d8047063e33c41d083b1076615141718347043a1314048873300fe356a05dc42f07521082055c0810b2200ac1ee88a0811f087c20b402b8056023c2c883e507a5023e0158afd00560f4c0158b03017600ac04084db011e002406380ab0b4e387442a839906120b4457f8abb14a22c241b280250c91031e04784db050602ec01580c7160224d4582817505961b5410140c780122bfa047c4db0b2202ec015808f018e2bec04080e515fe071c584808103de05cc0c240c780562bec2c880811c320edc01582d7040a03b404c80bb09621dd402886810f020ebc18886e308ee2094236846f00f62942047c08f00562bec26d802b0b61023e2c88081075e34ec70c8329061214ac26d815702060b8c09d83fb0a9220842d181d7081a023c0c585bd05e1023e1db809b0f0205442db8189011e094205dcaf7005700ac0088990806716441f280f2805700ac2c883e504e500ae2c88451005600440048705006619ec00c80c7131900ce38284488057164401583e50415) (ReplayFast.packedGroup 6 0x12b40bf86cf1c82083412f807e834b004c7638e8481170f0c045418d80263b220b0c60702c214320c1c0130cdd05d600789f481a7034c088c11115260f940abc9ef001e248a088c28b0e8d034e069872f022104de0098ec4822329f40888137153904fe00789f8826f0f94359411182220efc09b817f0e4e0a5408f815308aa000415f81cf0a0e04fc37d887114c904fe4388a8c826f004c1df8137152e0c5c4904137822204dc2cf80b0826f004c1df8849052e34ec18e82bf026e0b245504137802612542b88cd70cde18dc351866b053e3ad428184b68223138c5548ab302222a64099c0131b9d00ae1f2802b13ed044600983bf09fa3abc55580b10a521ada069c4e31e8e12ac39582830536391c14182df035a04444908a9501a60cec363411185060b7c0d684410d8e0cec27a4105802619b2080c013092903f6009867281ef227449840b7816e02c2078c5d513e102de078809b016d03c60128a4f002e002405b800700060a543a383af1c3234ec1b782e3090e10f42c3825a81a70b0c1628a96816f0edc3a340b1925a2972045c1e30bc1018e1eb831d1d3201841b5806280ff06a428e84cc808310c4020809b076e085c13c80fc80b30264144800d00b20264298800507560edc1f2808a80b3026429880050756034c24183b7008610cc02c81551e4e09140ed405980b2138c0454059847e064406f859d031a03c40a58aa4802f005c0048e38802f005c3a38699125500ae00a8a5a802f166c00480170212295a00bc109005601fc35085df00b20444015807f0d423c641de80a3002e27d2051c0131f3101fe084809907dd00ae02c802b09ce10bc084853100fe028c00387370672167410d86890bf1028e08486a102cd00ae08484e70a6212ac392855b005501fe051833900fd028e0848a9d085e1cdc01d86e880ff004c02c8109153a044475b8aac80b30094535402b8a62002421785931e321494232822d0775004e07b801301ee003c01582e7020a100c1f283ac805702dc03f810500b202c43f68009014600ac07b8b67181a312461f8c4703c60f0c4028afc816f01fc0828059016201b41ec86ee816301fc02c84ad020a1d4408084390a1a02c4263822680b302dc09b8105016e01fc01580f7027e055c02c82b7188230bc1fb85af058a1bec5b34059816e04cc02c4157816e073c0828ee702e904fe05b807f020a027c1418426824f054c0aa81950fb9016602c80b780fe02dc082806d024e0414036813f0be603da09fc001052a04fc0828287013e01b40ab86ef020a00ac18e82970732183c6ae8b7282af041403680f7001e1bbc1748a34827f041407b82bf05860b140588c2282670414099832f02e904ce03f810505060a4c14b82bf073204cc04f8405185d04ce015879b0ea6183c5b3407f80fe060a08cc02517c5016620e80f6805700ac02c80f7083a016426f8e3e81a7026440783cb01a50166082802b02ae03da01cc14b01b900ae08284d5050e04640158001000e00fc01c831d052e13cc1498133027e0b8c02c84f9097e128417280ab85fe0e240554059823200e4082802b063a0a5c149813f000e000426a825301c2205c02c413f820a0c7426a8489090620741b484f9024210ea099c10500720c740158293052e001c000811909aa051415383d7027e094c02cc46b05fd00e6099802b8232041401c8799005616aa01cc1a5023200e408284d50532040421c831d1d32018c1b5848910c601841d78058834b046407b81a5002610e20d2c1a50209069e16c8276834b0abc372418583421ed2098c5a503b504660828131023206c4099c03b0ddd04c608c803b00fe1bbc082803f08aa0a1c04f803b000e000401c84eb01ee0c741ec80b109e60a5c2cf82e3057e0e642418369073a04cc3bd8f97081a054c0b9800f146a0dfc327866b14761ad472c8a3680ff046401d807e823304140368127020900e60988105030a00e40cb8174807300e408c81a50dea008c04b814703d6048c2918aa4834b16940824185826e04c604b8281007300e40c1810500da04c20c1c10500fe0f9407b801306d9055e1f28156807300e4020817581ee055e007840280ff009403f80f68297084410a81528233009408280f7023205f41078ee700fd04c60128587022d049e2c386ee823303dc01281050092046403f4125840e27fa08cc27b04de008c0f3816f02d2126c75d4111894e18c2084c4dd05d1041e0078a36820b03dc00887ae820737643af85428203004c07b40ff863a0e9c14840f7804a0d3c3aa859f12ee03dc1438755013e1354080817f01fe040c18e81b1052e0f6405884f307320afc171836905fe1034082899d123a264c67c898e820b27844e98105138d040e08380f681ff25dc080817f01ee0a1c3aa809f09aa193401f8587133a266c4c6898b131e040c07f410181ee040401f8587020f01b444a4103856e0abc4ca85610c3a2532080c0f700da22544bb80f7050e1d5404f84d5063a06c40c0850d052e161c058815309e60fcc1cc8f9700020afc0e7829505c6120c1b4837905fe04cc206898f0202040c4ea89df0d3a274a081c10319ea264a081ca6119f22da2080cc5519ea2dca07fc99d132a263c4cd8993020e263207bc99109be266206fc20903d608da069c53102320e4a063c81503a22b8a05dcdd9046e05440aa81d90fb9)))) (q (q (ReplayFast.packedGroup 6 0x2520b3c5f50bee194432281f68287009414e413b9e4604d2073c0e701ca1bba090c17b1cc9039e0cb812080430084004828501ce1f3c15e4085810a04ec31d8b248277004c0d38abe826b007c0a981a904de076a098c52d095607b478e41218b3e046e7738f2702610206012808080ef025c03b40ff83fa273a07bc26d04c20aa201ec03d0342176a076c2e30fb503961f2859081830f140e340b383fa0252050cf37099901ee7358109078e1a641a24051879e303200bc00906220ebc03d8e19002e009469d83fb00a22f7a00bce19061200dc03d83bd002e0ebc1888009004a0edc69d809901360afc1fd8051012a1df405081351751028620c80a080f7005c2c583af10420a5c0dd807a814314240d8864480f7210c04d8e2b002e162c1d782971042112c21e831100120094028809500f6073c08d815480f70ebc14b8309004a210c04d8017001201ec05080b317e50286012849f174501ee5f8849f175100c65c382c512a5005e1db8031075e0c440048d3b1c32005c028c36f052a0b8a00bc3af1a76026c01b8017090e10f201bc017024211da018c0250b86005e01281cb0062005c01b83af1d0e00240508095108a01ec02883b70132175c1a08c4916ce0e3c60640a19c320c240188017062214cc00480c1052a02842af81670c8218fc33586830db613bc61940c18062005c70c83090012059c35740a1802e00240b38c3680f700dc3094051862200241418f47052a188a01bc3af0b260f740bc40318b3e0ebc74387810a560c4400482b10b120edc70c8d3b06120dbc15f803700a20a540d082e309020d4c04180c102d205cc0188e6b1ce603941cb4031856216241db870f1c320c241d78d3b057e0c440768051052a00242958e8706de00dc1378c8b05c60fec018840d0f0206842408353010603040b4817300f616542a481cf0b3e14cc1bd828b01421bec07b86d301ca1b4207bc59f171202cc5cc40a198d6028463280e59c12144433e867501fd01ee1d785330012175c0a18cc90db630cc07b8c3680a316240768311075e34ec70c836f0e1e0ac43c08009012a039416c835d104a11bc1de846d00f601440aa81cf0d5e34ec15f82c916be2fcc37d8c04826b2e945a58695159e0c044b140e585620ebc2c48d3b1c320dbc004852b1d0e00dc3878781062204d201bcd3b01ca00dc17140ed875e34ec70c836f0e1e0ac474387810a560c44004813d01da0b8c09a80378276168c2a481d7006d03b61d78d3b1c320dbc076413584e209bc1b782e3031212040a88353026904f609e810283970afc71541bb85f60b6a0d8c21f0375047e659818280af0ca43ce805680e7047c0e5406183620182009c01300e5023e009808e8407004c18b41ff80260ed20fec01303f907e6009847a83ef004c1b041f380261dfa0f7c0130fb1079e0098e2c83cb004c30141e18026174a0e3c0130965070e0098cb6837f004c2e841bd802620220ddc0130b1d06ce00986ac834f004c330419180263a8a0c3c0130d7105d600986a882cf004c76641618026335a0abc0130ce1052e0098cd08287004c178413f80260bb207fc01309d903d6009850a81c3004c66740ab80263db2031caf100222612030c4e5063a3b540908009027e00fc527806307920004003852f09e60a5c27c83850156207419c835b01c211c40fc8061180a2fcc5af8bff0c022eaa030c00f12fa26244c389790b32252a01fc12109ca0c7420d803f0e3203d40308149034e03fa09fc81308d220c203ec3991a760afc0e7853500f904be0098348823f004c66a411181fa3812085c0131dc503de343867f052e34ec184858281e3004c14640b7891a161438d407f9e7239fc22b40499a5e34cc0a1402b809200ac03f8110805700ac05b40498e5e00ac0588009009207140658a7681a711f401384ad1e920d64240883d1e71032e2868027095a1fb400482850c0e0f9405d85a90d2e0b841678e8d04da12bc0a485cf019e04a4021800d01960272067c2350915032e09783e103d60322024c07f02fe0124286815680ff0a64069807f005602c43a384ab05660f946ec80f702fe061c0f6816a80ff01fc1f2874680ff01fc0b08167063a3574445407f81e21364009888b10ea068a015c02b123901de01180cf0196048c0a58333024d00ae03b807f00561d1c00b853307ca17f40ba82c5001e27c474f81a280ff00ac299807702fe012403f810b04d2047c0a982bf039e06440d9813f14c106ce00789ea827f1bec09f4191923e246437d892e821705fc024816680ff05fc2538023043201fa015c0770532034c08583e503220a54000850701e229f422a802b10a629820c8c53307ca17f407bc0f101ee2aa421a892681ef004c1a180f6821701dc0b3806d032e3c843978a9912422a5443c8a9680ff3b6408586eb0b2e06ec11e407780ee01fc036816680ff14cc03b8111032201fc23e8b771dce059a0c8c17f0322197203bc077022104a609480f8835b14340bd817d0c0e131c65e82cd004e12b43a48237093a20e40d4832b10ce088a03bc07f0a6617f41f2800900ee05863f1892680ef004c01384ad19ae194c07b807714f501fe009853309c60a147a3807f0e5e335c33786790cd606b40cb8167092e058454341ad8a6605540e783950a720f9424b85710d6506460fb825f03520644732407f804e) (q (ReplayFast.packedGroup 6 0x7e4009405587be158a01bc4ad002602bc005876f013a00dc0e384e9009712b40a24047895a000c14a876d05aa0bd427281c50a0100de30382cd059e033c2d480bb02920f9413684af0b9e04a2018c14d02de05940b64013804a00c404c803700262604008862c806f009402580130b2200dc1f28be6806f0094009803700961644027809506e2011a025c02500260a7201bc047004a004c0258095082a00dc397805519962fda02ac047004a004c0bc804b802600940238ae3006202643978be103022f9c3978be1000e02242648cf117d22fb41cc874b08b5011e01280130e6100de08c801381e600dc009804709a60f9461a404781e600c4256850d02fa011c37f87dd048a0d52023c5910a1a05ec0be86071d1a0b3c00184ad0d2e001c04740138062004c04c85788027011c0098037186d011e07980310006001c25686070a1a1a5c1678e8d02fa05ec2c8808f095a03cc01886ff00aa01aa009c591009600dc079803100060a540038069008e040c0a0854700d6015400981f1083e1f74121805700de0f442b3406f813203b202ac1410006001c25686070a1a0d8c16787dd0486016c02a832d00de154a035c0310282040c0798007010e004c256850d1d221f740a680c30486355402d832d049d004e01b80f300620264001829500ea01ac0f78c9d192a31f45958013193501ae01b803100060a5404b87a1179a2f043dc8013179d011e001800704de07ac37f81a1030a04ac25680470122020c06a847f0442120406e80c880d3000c14a8a7903ea29fa025c04b00be03cc0188003000e01ac25686070a1a01a4167817d02f63a34047c31903d603dc06483e102921c746e8406b806e01ac4c74075800e1324077406b806e110a025c03701e601ac0b9804b057e181c269406b8a1a134a025c26700060a5401eca37001e265201bc031013203cc01e8037053203bc2c8403d806e03cc0188099007a012c6258c57082a2c2c2d98c6707ca074a025c0310132012c1a8803d009605840478c0c8097012c42f8031013201aa025c0310d8a00f40798075133100f60188097108a00c404b8099006e2efc079803d0a3225b201ec003052a00f400885ec807b00c404b8037177e00f40888030807b0b14079833b00960a8420986330c6a190c3298493027d00de0188037007a04dc079814b13220c3409b813301e5052e0038099099206044fe800709ce07ec1848003052a26744cb8995077e05d40c18105073219ac3418d3b0b06266209bc0310132264c01e80f300620264003801109b21324310403d806200f404c8137167a02644e941378062026401e806b9326012e43c80310132000c14a89d10c5100f60188003052a025c035804b0f2a00f43d385ec807b01ac02587950062025c01e404b80d600dc079804b0062000c14a80970eb621e44ba406b806e03cc018809700d607bc435873e80d703cc01883bf022201ac0de4111812e21742f4406b9bd204da01bc031083e05cc043819b01e612ac0058f47013e1cac0018295006e01ac088899706e22642088c0750fe6310c1698c4080eb012c68b406b806212ac3958003052a025c4228bb5177200f643c8964806f000c14a803101321b4c4c98c4f0da230fc162833b00e900c63fb8031001200dc5b3814b16c900c60128b69006206c401b8003007a2e2404a8b8d052a2e1c0808637171607d45bc83bf1bda254a01ec1b100d62db2010c607059a033c28684ad000615ac5c2802101f200f4230822280d700c40018b5d16e60a545b58b6f03ea22045b24031806201ac5b4851912c20044566403196c21b842968031036214340e38003052a0a640d68b6f03961aec1de81d100060a5408841d180062b1c5cd81bb83760582088c1f5172a044456241cb83ba071c00182950362072c0fa8b6a83972b1c0d98b9a838f14340bd8607059a071c2d187b6838f12ac296856d0b420f7a0ddc6170ca637540ee8e05077a1aea018cb6f036200c40358003052a14b40dd8b6b095607bc25d8b830f420e7c0e8811103660c4c0f0403180060a540d88037038e2de45c48b8b00622b0c4058a65002a04f450b41c780060a545b784c116c906ee18d81ad972207dc5c9417788e211bc0bb40cf8c0e0b341678d3d019d06ae0018295038a181c005809f197a06b419581aa835b181c65e800b013e0a5c118888d032a127442541ab83560f7c0d681ed0acd052e34c8b6e80d700dc5b3403f802e018a01bc03703761fdc01f806b16c2052c0e58b9d17322e7c5c881c716fe03bc15d8a1d002a17ba0e3c7f7009e071a0e5c14b0fee075c10281ff1702013c0e5420580060a543fb8b7d009e255c0078a1a83ff1fdc0fa8b6483ef2dec5c781f58c0e07d4286419984f609d40cc8f2683af1fdc0dd814b053203bc03587ff144204cc50c41bb8fee052c13f81bb16c9072e4ad800f143d071e50e800f12b106ee3fb84e70212001c0358b6903fe2dca0a5c0250dc101ae035803796c21fdc04d803702120dec5ba8b710c5e2d3410f814a80d700943fb800b0376139c7a3806a837706ec01287f716ba05140778802837700942558b5c81df000c003831f0742092402b873306d203bc0ea41458006001c0a2860708a61cf4114834b052e07ec129849d04960c2a01fc1810212001c0c0803f0a0d06c61f28802831300940dc417983de) (ReplayFast.packedGroup 6 0xc65c403180061f12017c0030899008600183928033000c062400d8006003200ac17d094e0282009c00305f9002e1378130800f009404a4003804a06e400a84ad00d6000c00980af006e0084111826d0032002c00382f7009e39840238154803300dc0178391002602bc00c837b0016005400184ad006e0084111826d1d22096413080cf013a03e42e781dd015a02441cc829700a601d40aa402f802600640568031014e00540058607059e0b340018013015e12b401b8021044609b4748825904c2033c00c837b013a03e42e7810d02921174018802f07ca2c0a017c035002600641e180150016181c15f8003015e12b401b80210446093474881dd00d605cc05685b3030e00bc0c88161031a103c2dc85730aea08bc2f185150a2602e43154031802a12b400c837b0006002c00980af006e0084111826d1d22096413080cf013a03e42e783e5006a00c40088b4303ea2d1a018c015001600dc01a89db03ea2782005c0ad00ce006401b80150096008474881dd00160dec256806b02fa01240018013015e088c136807f090e3d542468261000e01e45c2803100ea3b9c39d8d450b59011e74881dd008d012e00a80211d2207740568075002a008400c837b002602bc2568003006e019c03f848d01a6121c111826d006218142d68ee70ddd00c601b8019006a02b43978013015e0212010c0310042073c02a4047839e064405640318042004c0e780ad03f2005401b8035009600c401b88848063004c057801500ce00641bd80e5095a000c01b807f090e00840738b7700320dec00980af013a005403380e5095a000c01b807f091a3d24230848700d600840db803103b2011c3ee80f90342044c19280d280ab004c00c8037015a1cbc4c68c2b0116034457c4021802a12b4035806700421f740d081c500aa3b9c37780cb006e006401a80ad0026015c42d800f034e28ea02bc037003200d40568013133a069c4cd4055802a12b4035815f00aa00d400a872f184a05c4613405580320dec0aa8015095a000c035815f004205f411282a9019e004c057809d01f2361c14b839901fa39c401b8035002a1a4c025c1f518d5008600c837b002a12b4035817d02aa089400980af04da064c0ca82470096027400a80cf006e004c057802101f205dc09c404b82aa064c3774037806e09cc1e98037802a00d40438089006e25040fa8942806f012c00c837b002a021c256806b02fa019c01b80690262181c65e82cd0a5a01540bd884b002602bc04e810f00ae00d4041801906f6005401b804b010e0224034852d095a01ac056800303762762044c01906f60054256806b02fa019c01b804b010e01a40988607197a0b34296805502f6212c00980af013a043c02b8089002203ea044c01906f6005401b804b010e01a42568013015e181c65e82cd0a5a0154035817d02f6212c0338131013a043c02b8035010707d40d1406980d2020c2df80690106005401a81f50719020e0418015006a07d468b4083803214640088b4480d3006400a803500d226640fa851913b901a600a8035139607d44e6404b8096005202dc0111601015e00a84ad00d605f4003823b065a016a01ac067132a00440338b00802b0054222402f815a079c0094015802a01a40448034802b022400c80130782019c397801500ae00bc0418c910c162c82041c01300320f04101405780321cbc4df8175073e24e200ac0ad0032004c0e183c1020219541c0845f02ea10fc31b85bb07e20d7c2f285330e5e00540418ded1036207c4e083a503c6015c05480bc802b006400981010c6e16ec00a82c50105005600c801303860f0408086550702117c0ba843f0c6e16ec1f8835f0a661cbc40d881f074a023c4dd89bd002a1c7c484813d1241023e04180190026167c1e083810532019c39782df131a006439780130022023c25582b316462ca43cb8b1e811f004c00c83c11bda18d430b8011058a0a64056872f06f602bc1f5808f03ba0734400858d1651023e0098019078202b439782c500221fa40f18b268107019c24880670e5e10a2034c01900d20a72033c00300ce0564012808f0d5e023c0128e490032004c012808f0106214c04a4083804a023c36f8067003203340094067811e050a01ac0ad0026077c04b815d02b604040cd801300320f0405681df0e5e000c00386370bca0a8c2e580bf017a0ce408a8067006a020c49040979956060a048c0190216004a047c00305290226009812f0031021e30382cd0a1a05ec00c837b002602bc01b81aa80d304bc0094019804a15e422380ad037201a400c8003052a084a00cc0110032021c160899d002603040374019810e0b0415f8003052a12ac035817d003214bc037898d0a66118c12e8d3a803307740d98018810f021c255852f00d605cc0448019803201ba044c1b303060774659866b097a0a8a043c01303e62672037c99b002e2632035c0030e0501a6034857901362b42034c1b900d215e422380ad002601ac58483c50182028c0374075839e0642035c06b0af22c2c5828447037212ac318893510f22bf2035cb050af2111c0dc80ad0136004c005858b043e0674034822b161212ac297806b094101be57c8017160d01ae49a8013015e000c06c8295020221e4070863715fa07746f684e5175a02d4581851f05e501a60018295160100fe01f8be080af))) (q (q (ReplayFast.packedGroup 6 0x941418ae3006a27f2006c91d00622642005c99701ce267c4c580e9126900260c48283004e16443eb805700160044004400b932207bc4b240018002308c012800b088a016c00b400b801604bc5b5400b804a2f940118283132a041c1ed8013176a07bc620400180020622003c4ff17d1000600080db08aa2dbc0bf850d025e1112000c00701b605fc14a850d08aa007c222800100823574005894d03ca003c5b3831f1429000622a8b6102fe0a5400f800108aa129c28684450a9629d43b181e50732303414b831f0b0e021a003c17f00320a542868455003e11140038b61078229d408f8d1a800f05fc2868445052a007c22a800700162dcc1a0800d002a020c149401582fe054479181530f6200540ed400782fe054c0e7850d088a05441e08de30f621a3c15f85bb0c6a185c0e481dd0e02001c0068888803305fc615800d083e30246148b63108e11141e08019003e29dc1a081c280331bac0ee8d9d15f1005e4bb88471329001e0bf8295000e3c82006c17f083e05ac0f481ed113207640e08f208017298422a8a7e80132bf40f78ad0800f06d409d4005804a002400284470052001c60a8bdf13161bac00f804f14ea00cc6044009804a0024002802912f20014014802511490026002800700120114005852f04d2005c38d87e1001a100401040178a5e04742bf802e801b1c6c16e817f094e15a438d400b82fe129c0348121029e081c11e800b00d61482005c23d00f21342002c007001200140068017181614fc61a8c37186630e400581050cc600945f18219187615c40d284b702e60afc43e8150801b0014004800d18ea002473e400d800a0024144800d003200d42784019800a0212006c00500122cb400280090232002453c8c1d000e30d4005802304ae30bc00984f0800b0094003800d003200145f382190016304a00ccbe90432002c60a4005803200342978005074e005c012801b03fa202c38f82bf077a0a4c024864b0956025418a882a803700340c48219001629d40188050801b001c00c8101199200940068289003600746358a8717d6319401a8031147a0194624401d801a0064003801b004a00746308be7150200c434c8c42803b003400c801b004a1cbc144801d17d22a0c01a81a2803b055c6d881050cc6040431b80170a22007401b84b7005a15c419d8c47006202c201bc511057e0b1414983091d12062c0a881731d0a01ba016c757053d007628881050cca198c0808cc9004a00fc5278571034a12dc0b982bf08b20a4c43f80468037006c6358341037e267200dc007003631841a081bf132d006e08286650cc6005c00d8c690ae2395403e85368037055c6d881050cc60d04405871f0a2203d415f854d052612e418481731b423a2200cc00d0e5e001c0168c2702020a240128be1006a28bc0038c25199201940188c1e801b1cbc6118c5b001a001c62c802517ca012c0188a37061e3102006c72f1846316c53f800718b2202c0fe82bf18820e8401e40078012001c08c8007003200340048c3d1816006c5d981610c2e20540e78ee709e1006e00380091816002c01180190512015c27840078032006c003872f0016003414486ef1dce0f6c0e787eb00e5001e00d8019003a0094003803717c2002c1fe8025035d00de0128a4f01e200945f0401d804a01b408b401b9142006600c83e5114d0066006801701020f94005802308aa01fc2fe80190086006c03b801d006e048c0938e63035205a40be82ee803b0ffc01c401b83ba07ac03a8126801b0134040804d0512027c006801b00f5003602682890212008c02c800d00760072026c72f0b3e1bb40cb811a803b00740a88f2302a6037c0b4806100e2019a00cc00b003a005c03f805502a2054c79180df009a05a4038801880ab0a24001800b02fa05ec01d822b00aa005c69d80051e4a127417c874880ab0eac1d3812d02920be4193403b82f605f400e8531074600147ca816305de04ac00c4033868202aa014c02503721154005c0290b22006c005817f1e420a54791818f0cb61c040b58134801700a400d8591006600ec1528017001500ee01d8045802e03ca01dc03300360a2401484470b2200d4397800b005b1d1c613898d01c63092005c2890a5e12ac2508055006a001401d83a709d21a04005832902820a4c731837703521be411d805c80371cbc2238591008a0ab404483c503c6018c0c18cb31a6a0a8c05e802d040202941fa801b0bd6035a020c1e3094e05fc0a981cf03921854659869f00810226014872f0512111c2c88035110e2704497803b01fd021e0cc815102a63c8c1208d4304e2382a031c1f9055901060f1808c807700ec020831f08360a4c049837706d2113c0ea404f802e09a40274061833e06840a3404f80d23c82014c02517d2013c014801700c2018c084804117ce36dc2e18ba30c2e031a014c117009e0024009802908d20a72027c04f010b002408c404f804a025404282ad030632cc4c1804f1c6e14bc4c34085804a3492023c095008e170a01ac01f0069020e15f811f054101fe141800c80f30dd4290406980d205fc253823d0fca02dc729406b891a1612034c0151e6e1f9438d400380063542033c0030249015e0018d7880ab000c2334053800603aa027c00307d9012e001886e8093000c3d4404780061d3a002c003000900de0018aa4806b) (ReplayFast.packedGroup 2 0x4c4228c0d00a6312a006c009088a002c00681331612312426e85fe801b0a0c255809f0e56310c622899101c629ea005c009088a0a0c0fe81ef02ae002c0158a690c862a041ed89e900ca2a0a005c1fd025e2982001c05f0506003c0088035000600344828965082a059c2d9800a802300944bb400f8022)) (q (ReplayFast.packedGroup 1 0x2c52780b3001211140058025149e1b7c01283e50742001c5f3400b801a002c0048445025e05842c8800f129a29840df834116dd003e141802307b6) (ReplayFast.packedGroup 0 0xe5e00142bc80f30002002422280250006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23434 : (runProg 6 (evenMask 217) (s23434,get4 s23434 0) p23434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h68 h74 h82 h85 h89 h114 h119 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R u112 (R u96 Z3306 96) 112) 126)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s23434 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z5778 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1425 32),(R Z6907 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),(R Z7608 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3456⟩,⟨⟨Z351,(R (R Z6246 u21 21) u85 85),Z351,Z351⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z7113 u21 21) u85 85),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2473 112),(R Z7712 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3800⟩,⟨⟨Z676,(R Z6716 u68 68),Z676,Z676⟩,⟨Z1919,(R (R (R Z7232 u21 21) u74 74) u85 85),Z1919,Z1919⟩,(R Z2783 u114 114),Z4929⟩,⟨⟨Z1022,(R Z6811 u68 68),Z1022,Z1022⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7366 u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3087,Z5227⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5994 u68 68),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1502,Z6930,Z1502,Z1502⟩,⟨Z2329,(R (R Z7645 u21 21) u85 85),Z2329,Z2329⟩,Z3614⟩,⟨⟨Z471,(R (R Z6402 u21 21) u85 85),Z471,Z471⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7146,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z7808 u119 119),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,Z3854⟩,⟨⟨Z761,(R Z6738 u68 68),Z761,Z761⟩,⟨Z1958,(R Z7251 u74 74),Z1958,Z1958⟩,(R (R Z2890 u119 119) u128 128),Z5059⟩,⟨⟨Z1191,(R (R Z6829 u68 68) u89 89),Z1191,Z1191⟩,⟨Z2156,(R Z7393 u119 119),Z2156,Z2156⟩,(R u126 Z3190 126),Z5263⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6094,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1556 96),(R Z6982 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2350 48),(R (R Z7661 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3663⟩,⟨⟨Z550,(R Z6498 u89 89),Z550,Z550⟩,⟨Z1821,(R Z7179 u74 74),Z1821,Z1821⟩,Z2664,Z4212⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6759 u68 68) u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1996,(R Z7282 u74 74),Z1996,Z1996⟩,(R u126 Z2984 126),Z5091⟩,⟨⟨(R u96 Z1242 96),(R Z6846 u68 68),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2204,(R Z7435 u89 89),Z2204,Z2204⟩,Z3322,Z5330⟩⟩,⟨⟨⟨Z308,(R Z6170 u74 74),Z308,Z308⟩,⟨(R u96 Z1604 96),(R (R Z7056 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z7678 u21 21) u85 85) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3759⟩,⟨⟨Z621,Z6590,Z621,Z621⟩,⟨(R Z1868 u68 68),(R Z7200 u74 74),(R Z1868 u68 68),(R Z1868 u68 68)⟩,(R u49 Z2698 49),Z4816⟩,⟨⟨Z969,(R Z6778 u68 68),Z969,Z969⟩,⟨(R u48 Z2045 48),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3045,Z5145⟩,⟨⟨Z1375,(R (R Z6879 u68 68) u119 119),Z1375,Z1375⟩,⟨Z2233,(R (R Z7568 u21 21) u85 85),Z2233,Z2233⟩,Z3424,Z5603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5943,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1444 96),(R Z6912 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3506⟩,⟨⟨Z377,Z6262,Z377,Z377⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7117 u21 21) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2478 112),(R (R Z7728 u89 89) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3820⟩,⟨⟨Z680,(R Z6721 u68 68),Z680,Z680⟩,⟨Z1924,(R (R (R Z7236 u21 21) u74 74) u85 85),Z1924,Z1924⟩,Z2807,Z4942⟩,⟨⟨(R Z1040 u68 68),(R Z6817 u68 68),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2115,Z7372,Z2115,Z2115⟩,(R Z3104 u128 128),Z5240⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z6014 u68 68) u119 119),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1515 u89 89),(R Z6960 u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2334,(R (R Z7649 u21 21) u85 85),Z2334,Z2334⟩,Z3618⟩,⟨⟨Z475,Z6426,Z475,Z475⟩,⟨Z1797,(R Z7154 u119 119),Z1797,Z1797⟩,(R u113 Z2615 113),Z3861⟩,⟨⟨Z766,(R Z6742 u68 68),Z766,Z766⟩,⟨Z1963,(R Z7256 u74 74),Z1963,Z1963⟩,(R u113 Z2924 113),Z5063⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z6833 u68 68) u89 89),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2165,Z7414,Z2165,Z2165⟩,(R (R u126 Z3205 126) u128 128),Z5269⟩⟩,⟨⟨⟨Z261,Z6118,Z261,Z261⟩,⟨(R u126 (R u96 Z1560 96) 126),Z7000,(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,⟨(R u112 Z2375 112),(R (R Z7665 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3670⟩,⟨⟨Z561,(R Z6526 u89 89),Z561,Z561⟩,⟨Z1843,(R Z7185 u74 74),Z1843,Z1843⟩,Z2674,Z4576⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6763 u68 68) u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2010,(R Z7291 u74 74),Z2010,Z2010⟩,(R Z2996 u114 114),Z5110⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6856 u68 68),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2218,(R Z7442 u89 89),Z2218,Z2218⟩,Z3333,Z5374⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6190 u74 74) u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1633 32),(R (R Z7070 u21 21) u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),(R (R (R Z7682 u21 21) u85 85) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3763⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6618,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1873,(R Z7218 u74 74),Z1873,Z1873⟩,(R (R Z2731 u85 85) u119 119),Z4843⟩,⟨⟨(R Z983 u81 81),(R Z6783 u68 68),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u112 Z2061 112),(R (R Z7336 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3049,Z5173⟩,⟨⟨Z1395,(R (R Z6889 u21 21) u85 85),Z1395,Z1395⟩,⟨Z2238,(R (R (R Z7574 u21 21) u85 85) u119 119),Z2238,Z2238⟩,Z3432,Z5666⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),(R (R Z5962 u68 68) u74 74),(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u96 Z1451 96),(R Z6916 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2305,(R (R (R Z7637 u21 21) u85 85) u89 89),Z2305,Z2305⟩,Z3528⟩,⟨⟨Z383,(R (R Z6302 u21 21) u85 85),Z383,Z383⟩,⟨(R Z1759 u114 114),(R Z7126 u89 89),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2485 112),Z7756,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3829⟩,⟨⟨(R Z720 u74 74),(R Z6728 u68 68),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1948,(R (R Z7240 u74 74) u89 89),Z1948,Z1948⟩,Z2841,Z5005⟩,⟨⟨(R u82 Z1134 82),(R (R (R Z6821 u21 21) u68 68) u85 85),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2131,Z7378,Z2131,Z2131⟩,(R Z3131 u57 57),Z5250⟩⟩,⟨⟨⟨Z158,Z6030,Z158,Z158⟩,⟨(R u32 Z1521 32),(R (R Z6973 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2339,(R (R Z7653 u21 21) u85 85),Z2339,Z2339⟩,Z3644⟩,⟨⟨Z518,(R (R Z6458 u21 21) u85 85),Z518,Z518⟩,⟨Z1808,Z7166,Z1808,Z1808⟩,Z2645,Z3868⟩,⟨⟨Z770,(R Z6747 u68 68),Z770,Z770⟩,⟨Z1971,(R Z7266 u74 74),Z1971,Z1971⟩,(R u113 Z2936 113),Z5067⟩,⟨⟨(R u32 Z1218 32),(R (R Z6837 u68 68) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2176,(R (R Z7424 u21 21) u85 85),Z2176,Z2176⟩,Z3222,Z5286⟩⟩,⟨⟨⟨Z289,Z6134,Z289,Z289⟩,⟨(R u32 Z1574 32),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),(R (R (R Z7669 u21 21) u85 85) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3701⟩,⟨⟨Z567,Z6546,Z567,Z567⟩,⟨Z1847,(R (R (R Z7190 u21 21) u74 74) u85 85),Z1847,Z1847⟩,(R Z2678 u114 114),Z4751⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R Z6769 u68 68),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z2021,Z7297,Z2021,Z2021⟩,Z3009,Z5127⟩,⟨⟨Z1317,(R Z6863 u68 68),Z1317,Z1317⟩,⟨Z2225,Z7459,Z2225,Z2225⟩,Z3384,Z5459⟩⟩,⟨⟨⟨Z340,(R Z6206 u74 74),Z340,Z340⟩,⟨(R u96 Z1645 96),Z7105,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),(R (R Z7686 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3769⟩,⟨⟨Z658,Z6650,Z658,Z658⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7224 u74 74),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R (R Z2759 u50 50) u62 62),Z4886⟩,⟨⟨(R Z988 u81 81),(R Z6788 u68 68),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u112 Z2070 112),(R (R Z7340 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3054,Z5197⟩,⟨⟨Z1406,Z6893,Z1406,Z1406⟩,⟨(R u48 Z2253 48),(R Z7579 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3437,Z5727⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R (R Z5986 u68 68) u89 89),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u96 Z1458 96),Z6925,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2315,(R (R (R Z7641 u21 21) u85 85) u89 89),Z2315,Z2315⟩,Z3560⟩,⟨⟨(R u65 Z447 65),Z6330,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1765,(R Z7133 u119 119),Z1765,Z1765⟩,⟨(R u113 Z2512 113),(R Z7772 u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3842⟩,⟨⟨Z736,(R Z6732 u68 68),Z736,Z736⟩,⟨Z1954,(R (R Z7245 u74 74) u89 89),Z1954,Z1954⟩,Z2865,Z5015⟩,⟨⟨(R Z1145 u85 85),(R (R (R (R Z6825 u21 21) u68 68) u85 85) u119 119),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2136,(R Z7388 u119 119),Z2136,Z2136⟩,Z3150,Z5259⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6058 u89 89),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1546 96),(R (R (R Z6978 u21 21) u85 85) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2343,(R (R Z7657 u21 21) u85 85),Z2343,Z2343⟩,Z3651⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z6474 u21 21) u85 85),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1814,(R Z7175 u74 74),Z1814,Z1814⟩,(R (R Z2650 u50 50) u51 51),Z3875⟩,⟨⟨Z775,(R (R Z6754 u68 68) u74 74),Z775,Z775⟩,⟨Z1977,(R Z7271 u74 74),Z1977,Z1977⟩,(R (R (R Z2968 u50 50) u57 57) u62 62),(R Z5072 u127 127)⟩,⟨⟨(R u96 Z1235 96),(R Z6842 u68 68),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2185 u74 74),(R (R (R Z7430 u21 21) u85 85) u119 119),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u48 (R u32 Z3283 32) 48),Z5303⟩⟩,⟨⟨⟨(R Z296 u66 66),Z6150,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1599 96),(R Z7045 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),(R (R Z7673 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3708⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z6562,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨Z1858,(R Z7194 u74 74),Z1858,Z1858⟩,(R u49 Z2686 49),Z4774⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6774 u68 68),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z2027 u119 119),Z7304,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R (R Z3025 u51 51) u57 57),Z5140⟩,⟨⟨(R u82 Z1351 82),(R Z6875 u68 68),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2229,Z7480,Z2229,Z2229⟩,Z3394,Z5543⟩⟩,⟨⟨⟨Z347,(R Z6226 u74 74),Z347,Z347⟩,⟨(R u96 Z1650 96),(R (R Z7109 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),(R (R Z7693 u89 89) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3793⟩,⟨⟨Z667,(R Z6694 u119 119),Z667,Z667⟩,⟨Z1901,(R (R (R Z7228 u21 21) u74 74) u85 85),Z1901,Z1901⟩,(R u126 Z2774 126),Z4914⟩,⟨⟨(R Z1015 u18 18),(R (R Z6807 u68 68) u89 89),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u112 Z2076 112),Z7362,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3078,Z5217⟩,⟨⟨(R Z1410 u89 89),Z6899,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2269 112),Z7594,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3447,(R Z5746 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z5875 u68 68),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1430 32),(R Z6908 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2280 112),Z7611,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3500⟩,⟨⟨Z352,(R Z6250 u89 89),Z352,Z352⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7114 u21 21) u85 85) u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2474 112),(R Z7713 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3810⟩,⟨⟨Z677,(R Z6718 u68 68),Z677,Z677⟩,⟨Z1920,(R (R (R Z7233 u21 21) u74 74) u85 85),Z1920,Z1920⟩,Z2795,Z4930⟩,⟨⟨Z1024,(R (R Z6814 u68 68) u119 119),Z1024,Z1024⟩,⟨Z2110,Z7367,Z2110,Z2110⟩,(R Z3099 u128 128),Z5230⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5998 u68 68),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1508,Z6933,Z1508,Z1508⟩,⟨Z2330,(R (R Z7646 u21 21) u85 85),Z2330,Z2330⟩,Z3615⟩,⟨⟨Z472,Z6410,Z472,Z472⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7147,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2603 113),Z7811,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3855⟩,⟨⟨Z762,(R Z6739 u68 68),Z762,Z762⟩,⟨Z1959,(R (R Z7253 u74 74) u119 119),Z1959,Z1959⟩,(R (R Z2891 u119 119) u128 128),Z5060⟩,⟨⟨(R Z1195 u85 85),(R (R Z6830 u68 68) u89 89),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2159,(R (R Z7411 u21 21) u85 85),Z2159,Z2159⟩,(R u126 Z3191 126),Z5264⟩⟩,⟨⟨⟨(R Z244 u85 85),Z6098,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1557 96),(R Z6986 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),(R (R Z7662 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3665⟩,⟨⟨Z554,(R Z6506 u89 89),Z554,Z554⟩,⟨Z1822,(R Z7180 u74 74),Z1822,Z1822⟩,Z2671,Z4384⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z6760 u68 68) u74 74) u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1997,(R Z7285 u74 74),Z1997,Z1997⟩,(R u126 Z2985 126),Z5097⟩,⟨⟨(R u96 Z1244 96),(R Z6847 u68 68),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2205,(R Z7438 u89 89),Z2205,Z2205⟩,Z3324,Z5332⟩⟩,⟨⟨⟨Z309,(R Z6174 u74 74),Z309,Z309⟩,⟨(R u96 Z1606 96),Z7058,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R (R Z7679 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3760⟩,⟨⟨Z622,Z6598,Z622,Z622⟩,⟨(R Z1869 u68 68),(R (R (R Z7215 u21 21) u74 74) u85 85),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u113 Z2712 113),Z4818⟩,⟨⟨Z971,(R Z6780 u68 68),Z971,Z971⟩,⟨(R u48 Z2048 48),(R (R Z7333 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3046 u127 127),(R Z5147 u127 127)⟩,⟨⟨Z1376,(R Z6882 u68 68),Z1376,Z1376⟩,⟨Z2235,(R (R Z7569 u21 21) u85 85),Z2235,Z2235⟩,Z3427,Z5634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5951,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1445 96),(R (R Z6913 u74 74) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3510⟩,⟨⟨Z378,Z6270,Z378,Z378⟩,⟨Z1712,(R Z7118 u89 89),Z1712,Z1712⟩,⟨(R u112 Z2480 112),(R (R Z7729 u89 89) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3821⟩,⟨⟨Z697,(R Z6724 u68 68),Z697,Z697⟩,⟨Z1930,(R (R (R Z7237 u21 21) u74 74) u85 85),Z1930,Z1930⟩,(R Z2808 u51 51),Z4971⟩,⟨⟨Z1095,(R (R (R (R Z6818 u21 21) u68 68) u85 85) u89 89),Z1095,Z1095⟩,⟨Z2121,(R Z7373 u119 119),Z2121,Z2121⟩,Z3105,Z5242⟩⟩,⟨⟨⟨(R u2 Z152 2),(R Z6018 u68 68),(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6961,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2335,(R (R Z7650 u21 21) u85 85),Z2335,Z2335⟩,Z3619⟩,⟨⟨Z478,Z6430,Z478,Z478⟩,⟨Z1798,(R Z7159 u119 119),Z1798,Z1798⟩,(R u113 Z2616 113),Z3863⟩,⟨⟨Z767,(R (R Z6744 u68 68) u119 119),Z767,Z767⟩,⟨Z1967,(R Z7257 u74 74),Z1967,Z1967⟩,(R u113 Z2927 113),Z5064⟩,⟨⟨(R Z1199 u119 119),(R (R Z6834 u68 68) u89 89),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2167,(R Z7419 u119 119),Z2167,Z2167⟩,(R (R u126 Z3207 126) u128 128),Z5271⟩⟩,⟨⟨⟨Z262,(R (R Z6122 u21 21) u85 85),Z262,Z262⟩,⟨(R u126 (R u96 Z1561 96) 126),Z7014,(R u126 (R u96 Z1561 96) 126),(R u126 (R u96 Z1561 96) 126)⟩,⟨(R u112 Z2376 112),(R (R Z7666 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3672⟩,⟨⟨Z562,Z6534,Z562,Z562⟩,⟨Z1844,(R Z7186 u74 74),Z1844,Z1844⟩,(R Z2675 u114 114),Z4733⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6766 u68 68),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2014,Z7294,Z2014,Z2014⟩,Z2999,Z5116⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6858 u68 68),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2219,Z7446,Z2219,Z2219⟩,Z3335,Z5375⟩⟩,⟨⟨⟨Z332,(R Z6194 u74 74),Z332,Z332⟩,⟨(R u32 Z1642 32),(R (R Z7095 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z7683 u21 21) u85 85) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3764⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6622,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1879,(R Z7219 u74 74),Z1879,Z1879⟩,Z2734,Z4854⟩,⟨⟨(R Z984 u81 81),(R Z6785 u68 68),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u112 Z2064 112),(R (R Z7337 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3050 u127 127),Z5183⟩,⟨⟨Z1403,(R Z6890 u89 89),Z1403,Z1403⟩,⟨Z2239,(R (R Z7576 u21 21) u85 85),Z2239,Z2239⟩,Z3433,Z5681⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z5966 u68 68),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u96 Z1452 96),Z6919,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2312,(R (R (R Z7638 u21 21) u85 85) u89 89),Z2312,Z2312⟩,Z3553⟩,⟨⟨(R Z404 u68 68),Z6310,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R (R Z1761 u66 66) u114 114),Z7128,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R (R u112 Z2487 112) u128 128),Z7762,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3830⟩,⟨⟨(R Z723 u74 74),(R Z6729 u68 68),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1950,(R (R Z7242 u74 74) u89 89),Z1950,Z1950⟩,Z2852,Z5007⟩,⟨⟨(R u82 Z1138 82),(R (R (R Z6822 u21 21) u68 68) u85 85),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2133,(R Z7379 u119 119),Z2133,Z2133⟩,(R u126 Z3137 126),Z5252⟩⟩,⟨⟨⟨Z159,(R Z6034 u74 74),Z159,Z159⟩,⟨(R u32 Z1522 32),(R (R Z6974 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2340,(R (R Z7654 u21 21) u85 85),Z2340,Z2340⟩,Z3645⟩,⟨⟨Z519,(R (R Z6462 u21 21) u85 85),Z519,Z519⟩,⟨Z1810,(R Z7168 u119 119),Z1810,Z1810⟩,Z2646,Z3869⟩,⟨⟨Z772,(R (R Z6751 u68 68) u74 74),Z772,Z772⟩,⟨Z1972,(R Z7267 u74 74),Z1972,Z1972⟩,Z2946,Z5068⟩,⟨⟨(R u32 Z1221 32),(R (R Z6838 u68 68) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2179,(R (R Z7425 u21 21) u85 85),Z2179,Z2179⟩,Z3234,Z5287⟩⟩,⟨⟨⟨Z293,Z6138,Z293,Z293⟩,⟨(R u32 Z1575 32),(R (R Z7042 u74 74) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R (R Z7670 u21 21) u85 85),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3703⟩,⟨⟨Z588,Z6550,Z588,Z588⟩,⟨Z1850,(R (R Z7191 u74 74) u89 89),Z1850,Z1850⟩,(R Z2680 u114 114),Z4757⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R Z6771 u68 68),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z2024 u119 119),Z7301,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R (R Z3020 u51 51) u57 57),Z5133⟩,⟨⟨Z1330,(R (R Z6865 u68 68) u119 119),Z1330,Z1330⟩,⟨Z2226,Z7476,Z2226,Z2226⟩,Z3385,Z5521⟩⟩,⟨⟨⟨Z341,(R Z6210 u74 74),Z341,Z341⟩,⟨(R u96 Z1646 96),Z7106,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2453 u127 127),(R (R Z7687 u21 21) u85 85),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3771⟩,⟨⟨Z659,(R Z6658 u119 119),Z659,Z659⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7225 u74 74),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2764,Z4904⟩,⟨⟨Z989,(R (R Z6789 u68 68) u119 119),Z989,Z989⟩,⟨(R u112 Z2071 112),(R (R Z7341 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3060,Z5202⟩,⟨⟨(R Z1407 u89 89),Z6894,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2255 48),(R (R Z7584 u89 89) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3439,Z5733⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u18 18),(R Z5989 u68 68),(R (R u2 Z61 2) u18 18),(R (R u2 Z61 2) u18 18)⟩,⟨Z1466,Z6926,Z1466,Z1466⟩,⟨Z2326,(R (R (R Z7642 u21 21) u85 85) u89 89),Z2326,Z2326⟩,Z3561⟩,⟨⟨(R u65 Z450 65),(R Z6334 u119 119),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1770,Z7134,Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z7773,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3847⟩,⟨⟨Z737,(R Z6735 u68 68),Z737,Z737⟩,⟨Z1955,(R (R Z7246 u74 74) u89 89),Z1955,Z1955⟩,Z2866,Z5030⟩,⟨⟨Z1148,(R (R (R Z6826 u21 21) u68 68) u85 85),Z1148,Z1148⟩,⟨Z2144,Z7389,Z2144,Z2144⟩,Z3151,Z5260⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6070,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1547 96),(R (R Z6979 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2344,(R (R Z7658 u21 21) u85 85),Z2344,Z2344⟩,Z3654⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R (R Z6478 u21 21) u85 85) u119 119),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1815,(R (R (R Z7176 u21 21) u74 74) u85 85),Z1815,Z1815⟩,(R (R Z2651 u50 50) u51 51),Z3880⟩,⟨⟨Z777,(R (R Z6755 u68 68) u74 74),Z777,Z777⟩,⟨Z1989,(R Z7272 u74 74),Z1989,Z1989⟩,(R (R Z2970 u50 50) u57 57),Z5077⟩,⟨⟨(R u96 Z1236 96),(R Z6843 u68 68),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2188 u74 74),(R (R Z7431 u21 21) u85 85),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u48 (R u32 Z3284 32) 48),Z5304⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z6154 u119 119),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1600 96),(R (R Z7049 u74 74) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R (R (R Z7674 u21 21) u85 85) u119 119),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3715⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z6570,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨Z1865,(R Z7196 u74 74),Z1865,Z1865⟩,(R u49 Z2687 49),Z4779⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6775 u68 68) u119 119),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z2028 u119 119),Z7305,(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3029,Z5141⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z6876 u68 68),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2230,Z7481,Z2230,Z2230⟩,Z3395,Z5548⟩⟩,⟨⟨⟨Z348,(R Z6230 u74 74),Z348,Z348⟩,⟨(R u96 Z1652 96),(R (R Z7110 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),(R Z7695 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3794⟩,⟨⟨Z668,Z6702,Z668,Z668⟩,⟨Z1905,(R (R (R Z7229 u21 21) u74 74) u85 85),Z1905,Z1905⟩,(R u126 Z2775 126),Z4916⟩,⟨⟨(R u82 Z1016 82),(R Z6808 u68 68),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2083,Z7363,Z2083,Z2083⟩,Z3080,Z5223⟩,⟨⟨Z1411,(R Z6904 u74 74),Z1411,Z1411⟩,⟨(R u112 Z2273 112),Z7595,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3452,Z5764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z5879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1432 32),(R Z6910 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),(R Z7628 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3501⟩,⟨⟨Z354,Z6254,Z354,Z354⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7115 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2476 112),(R (R Z7714 u89 89) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3813⟩,⟨⟨Z678,(R (R (R Z6719 u21 21) u68 68) u85 85),Z678,Z678⟩,⟨Z1922,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z1922,Z1922⟩,Z2796,Z4931⟩,⟨⟨(R u82 Z1028 82),(R Z6815 u68 68),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z2112,Z7368,Z2112,Z2112⟩,(R Z3101 u128 128),Z5231⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6002 u68 68),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6934 u21 21) u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2332,(R (R Z7647 u21 21) u85 85),Z2332,Z2332⟩,Z3616⟩,⟨⟨(R u2 Z473 2),Z6418,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7151,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2604 113),Z7816,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3857⟩,⟨⟨Z764,(R Z6740 u68 68),Z764,Z764⟩,⟨Z1960,(R Z7254 u74 74),Z1960,Z1960⟩,(R Z2892 u128 128),Z5061⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R (R Z6831 u68 68) u89 89),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2162,(R Z7412 u89 89),Z2162,Z2162⟩,(R u126 Z3193 126),Z5265⟩⟩,⟨⟨⟨Z247,(R Z6102 u74 74),Z247,Z247⟩,⟨(R u126 (R u96 Z1558 96) 126),(R Z6989 u89 89),(R u126 (R u96 Z1558 96) 126),(R u126 (R u96 Z1558 96) 126)⟩,⟨(R u48 Z2361 48),(R (R (R Z7663 u21 21) u85 85) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3666⟩,⟨⟨Z559,(R Z6510 u89 89),Z559,Z559⟩,⟨Z1828,(R Z7182 u74 74),Z1828,Z1828⟩,Z2672,Z4536⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6761 u68 68) u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2004,(R Z7286 u74 74),Z2004,Z2004⟩,Z2988,Z5104⟩,⟨⟨(R u96 Z1245 96),(R Z6848 u68 68),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2209,(R Z7439 u89 89),Z2209,Z2209⟩,Z3328,Z5368⟩⟩,⟨⟨⟨Z310,(R Z6182 u74 74),Z310,Z310⟩,⟨(R Z1624 u127 127),Z7060,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2407 48),(R (R Z7680 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3761⟩,⟨⟨Z628,Z6606,Z628,Z628⟩,⟨(R Z1870 u68 68),(R (R Z7216 u74 74) u89 89),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u113 Z2713 113),Z4822⟩,⟨⟨Z979,(R (R (R Z6781 u21 21) u68 68) u85 85),Z979,Z979⟩,⟨(R u48 Z2050 48),(R (R Z7334 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3047 u127 127),Z5149⟩,⟨⟨Z1380,(R Z6884 u74 74),Z1380,Z1380⟩,⟨Z2236,(R (R Z7572 u21 21) u85 85),Z2236,Z2236⟩,Z3428,Z5658⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z5954 u68 68),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u96 Z1446 96),(R Z6914 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,(R (R (R Z7635 u21 21) u85 85) u89 89),Z2295,Z2295⟩,Z3514⟩,⟨⟨Z379,Z6274,Z379,Z379⟩,⟨(R u2 Z1725 2),(R Z7120 u89 89),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2481 112),(R Z7737 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3823⟩,⟨⟨Z706,(R Z6725 u68 68),Z706,Z706⟩,⟨Z1931,(R (R Z7238 u74 74) u89 89),Z1931,Z1931⟩,(R Z2810 u51 51),Z4984⟩,⟨⟨(R Z1119 u21 21),(R (R (R Z6819 u21 21) u68 68) u85 85),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2128,Z7375,Z2128,Z2128⟩,Z3121,Z5247⟩⟩,⟨⟨⟨(R u2 Z156 2),(R Z6022 u68 68),(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2336,(R (R Z7651 u21 21) u85 85),Z2336,Z2336⟩,Z3620⟩,⟨⟨(R u2 Z479 2),(R Z6434 u119 119),(R u2 Z479 2),(R u2 Z479 2)⟩,⟨Z1799,Z7161,Z1799,Z1799⟩,(R u113 Z2617 113),Z3864⟩,⟨⟨Z768,(R Z6745 u68 68),Z768,Z768⟩,⟨Z1968,(R (R Z7261 u74 74) u119 119),Z1968,Z1968⟩,(R u113 Z2930 113),Z5065⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R (R (R Z6835 u68 68) u89 89) u119 119),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2168,Z7421,Z2168,Z2168⟩,(R (R u126 Z3208 126) u128 128),Z5272⟩⟩,⟨⟨⟨Z263,(R Z6126 u89 89),Z263,Z263⟩,⟨Z1572,(R Z7037 u74 74),Z1572,Z1572⟩,⟨(R u126 (R u112 Z2377 112) 126),(R (R Z7667 u21 21) u85 85),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3675⟩,⟨⟨Z563,Z6538,Z563,Z563⟩,⟨Z1845,(R Z7187 u74 74),Z1845,Z1845⟩,(R Z2676 u114 114),Z4743⟩,⟨⟨(R u82 Z920 82),(R (R (R Z6767 u21 21) u68 68) u85 85),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z2016,(R (R Z7295 u21 21) u85 85),Z2016,Z2016⟩,Z3005,Z5120⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6859 u68 68) u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2223,Z7455,Z2223,Z2223⟩,Z3337,Z5378⟩⟩,⟨⟨⟨Z333,(R Z6198 u74 74),Z333,Z333⟩,⟨(R u96 Z1643 96),(R Z7096 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7684 u21 21) u85 85) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3765⟩,⟨⟨Z648,Z6630,Z648,Z648⟩,⟨(R Z1892 u33 33),(R Z7220 u74 74),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R (R Z2755 u50 50) u62 62),Z4859⟩,⟨⟨(R Z985 u81 81),(R Z6786 u68 68),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u112 Z2065 112),(R (R Z7338 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3051 u127 127),Z5184⟩,⟨⟨Z1404,Z6891,Z1404,Z1404⟩,⟨Z2240,(R (R Z7577 u21 21) u85 85),Z2240,Z2240⟩,Z3434,Z5712⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R Z5978 u68 68),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u96 Z1456 96),(R (R Z6920 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2313,(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),Z2313,Z2313⟩,Z3555⟩,⟨⟨(R Z405 u68 68),Z6314,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R (R Z1762 u66 66) u114 114),Z7129,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7770,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3831⟩,⟨⟨Z724,(R Z6730 u68 68),Z724,Z724⟩,⟨Z1951,(R (R Z7243 u74 74) u89 89),Z1951,Z1951⟩,Z2853,Z5008⟩,⟨⟨(R u82 Z1139 82),(R (R (R Z6823 u21 21) u68 68) u85 85),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2134,Z7385,Z2134,Z2134⟩,(R u126 Z3139 126),Z5253⟩⟩,⟨⟨⟨Z161,Z6038,Z161,Z161⟩,⟨(R u32 Z1531 32),(R (R Z6975 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2341,(R (R Z7655 u21 21) u85 85),Z2341,Z2341⟩,Z3647⟩,⟨⟨Z522,(R (R Z6466 u21 21) u85 85),Z522,Z522⟩,⟨Z1812,Z7172,Z1812,Z1812⟩,Z2647,Z3870⟩,⟨⟨Z773,(R (R (R (R Z6752 u21 21) u68 68) u74 74) u85 85),Z773,Z773⟩,⟨Z1974,(R (R Z7268 u74 74) u119 119),Z1974,Z1974⟩,Z2962,Z5069⟩,⟨⟨(R u96 Z1229 96),(R Z6839 u68 68),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2183,(R (R Z7428 u21 21) u85 85),Z2183,Z2183⟩,Z3235,Z5293⟩⟩,⟨⟨⟨(R Z294 u66 66),Z6142,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1576 32),(R Z7043 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),(R (R Z7671 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3704⟩,⟨⟨Z590,(R Z6554 u119 119),Z590,Z590⟩,⟨Z1852,(R Z7192 u74 74),Z1852,Z1852⟩,Z2681,Z4763⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R Z6772 u68 68),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z2025,Z7302,Z2025,Z2025⟩,(R (R Z3021 u51 51) u57 57),Z5138⟩,⟨⟨(R Z1333 u18 18),(R (R Z6870 u68 68) u119 119),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2227,Z7477,Z2227,Z2227⟩,Z3388,Z5524⟩⟩,⟨⟨⟨Z342,(R (R Z6218 u74 74) u119 119),Z342,Z342⟩,⟨(R u96 Z1648 96),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2457 48),(R Z7688 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3773⟩,⟨⟨Z665,Z6666,Z665,Z665⟩,⟨Z1899,(R Z7226 u74 74),Z1899,Z1899⟩,(R u126 Z2769 126),Z4910⟩,⟨⟨Z999,(R Z6791 u68 68),Z999,Z999⟩,⟨(R u112 Z2073 112),(R (R Z7342 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3061,Z5203⟩,⟨⟨(R Z1408 u89 89),Z6895,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2260 48),Z7591,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3445,Z5743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z5990 u68 68),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1476,Z6927,Z1476,Z1476⟩,⟨Z2327,(R (R Z7643 u21 21) u85 85),Z2327,Z2327⟩,Z3564⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6338,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1786 u33 33) u51 51),Z7135,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2515 113),Z7774,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3848⟩,⟨⟨Z739,(R (R (R Z6736 u21 21) u68 68) u85 85),Z739,Z739⟩,⟨Z1956,(R (R Z7247 u74 74) u89 89),Z1956,Z1956⟩,Z2879,Z5057⟩,⟨⟨Z1167,(R (R (R Z6827 u21 21) u68 68) u85 85),Z1167,Z1167⟩,⟨Z2145,Z7390,Z2145,Z2145⟩,(R Z3157 u127 127),Z5261⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6086 u119 119),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1548 96),(R (R Z6980 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2345,(R (R Z7659 u21 21) u85 85),Z2345,Z2345⟩,Z3658⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6482 u21 21) u85 85),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1817,(R (R Z7177 u74 74) u89 89),Z1817,Z1817⟩,(R (R Z2652 u50 50) u51 51),Z3881⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6757 u68 68) u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1990,(R (R Z7274 u74 74) u119 119),Z1990,Z1990⟩,(R (R (R Z2971 u50 50) u57 57) u62 62),Z5078⟩,⟨⟨(R u96 Z1238 96),(R (R Z6844 u68 68) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2189,(R (R Z7432 u21 21) u85 85),Z2189,Z2189⟩,Z3318,(R Z5306 u127 127)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6158,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1601 96),(R Z7050 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2401,(R (R Z7675 u21 21) u85 85),Z2401,Z2401⟩,Z3756⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z6578,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R Z1866 u68 68),(R Z7197 u74 74),(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u49 Z2692 49),Z4793⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6776 u68 68),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z2029 u119 119),(R (R Z7320 u21 21) u85 85),(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3034,Z5143⟩,⟨⟨Z1360,(R Z6877 u68 68),Z1360,Z1360⟩,⟨Z2231,(R Z7485 u119 119),Z2231,Z2231⟩,Z3397,Z5562⟩⟩,⟨⟨⟨Z349,Z6234,Z349,Z349⟩,⟨(R u96 Z1653 96),(R (R Z7111 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),(R Z7697 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3795⟩,⟨⟨Z669,(R Z6713 u68 68),Z669,Z669⟩,⟨Z1911,(R (R (R Z7230 u21 21) u74 74) u85 85),Z1911,Z1911⟩,Z2776,Z4926⟩,⟨⟨(R u82 Z1017 82),(R Z6809 u68 68),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7364,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3082,Z5224⟩,⟨⟨(R Z1412 u89 89),(R (R (R Z6905 u21 21) u74 74) u85 85),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2274 112),Z7596,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3454,(R Z5767 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z5887 u74 74),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1440 96),(R Z6911 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),(R Z7629 u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3505⟩,⟨⟨Z366,Z6258,Z366,Z366⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7116 u21 21) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2477 112),(R Z7721 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3816⟩,⟨⟨Z679,(R (R Z6720 u68 68) u89 89),Z679,Z679⟩,⟨Z1923,(R (R (R Z7235 u21 21) u74 74) u85 85),Z1923,Z1923⟩,Z2797,Z4932⟩,⟨⟨(R u82 Z1030 82),(R Z6816 u68 68),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2113,Z7371,Z2113,Z2113⟩,(R Z3103 u128 128),Z5236⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6006 u68 68),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6959 u21 21) u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2333,(R (R (R Z7648 u21 21) u85 85) u119 119),Z2333,Z2333⟩,Z3617⟩,⟨⟨(R u2 Z474 2),Z6422,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨Z1796,Z7152,Z1796,Z1796⟩,⟨(R u113 Z2605 113),(R Z7845 u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3860⟩,⟨⟨Z765,(R Z6741 u68 68),Z765,Z765⟩,⟨Z1962,(R Z7255 u74 74),Z1962,Z1962⟩,(R u113 Z2921 113),Z5062⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R (R Z6832 u68 68) u89 89),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2164,Z7413,Z2164,Z2164⟩,(R u126 Z3202 126),(R Z5267 u127 127)⟩⟩,⟨⟨⟨(R u2 Z259 2),Z6106,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u96 Z1559 96),Z6999,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),(R (R Z7664 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3668⟩,⟨⟨Z560,(R Z6522 u89 89),Z560,Z560⟩,⟨Z1834,(R Z7183 u74 74),Z1834,Z1834⟩,Z2673,Z4560⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6762 u68 68) u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2007,(R (R Z7288 u74 74) u119 119),Z2007,Z2007⟩,(R u126 Z2991 126),Z5107⟩,⟨⟨Z1255,(R (R Z6852 u68 68) u119 119),Z1255,Z1255⟩,⟨Z2217,(R (R Z7440 u89 89) u119 119),Z2217,Z2217⟩,Z3330,Z5373⟩⟩,⟨⟨⟨Z320,(R (R (R Z6186 u21 21) u74 74) u85 85),Z320,Z320⟩,⟨(R u32 Z1632 32),Z7066,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2428 112),(R (R Z7681 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3762⟩,⟨⟨Z634,(R Z6614 u119 119),Z634,Z634⟩,⟨Z1871,(R Z7217 u74 74),Z1871,Z1871⟩,(R u113 Z2724 113),Z4841⟩,⟨⟨Z980,(R (R Z6782 u68 68) u89 89),Z980,Z980⟩,⟨(R u112 Z2058 112),(R (R Z7335 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3048 u127 127),Z5160⟩,⟨⟨Z1394,Z6888,Z1394,Z1394⟩,⟨Z2237,(R (R Z7573 u21 21) u85 85),Z2237,Z2237⟩,Z3430,(R Z5662 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z5958 u68 68),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u96 Z1450 96),(R Z6915 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2300,(R (R (R Z7636 u21 21) u85 85) u89 89),Z2300,Z2300⟩,Z3515⟩,⟨⟨Z382,Z6286,Z382,Z382⟩,⟨Z1749,(R Z7122 u89 89),Z1749,Z1749⟩,⟨(R u112 Z2483 112),Z7746,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3824⟩,⟨⟨Z707,(R (R Z6727 u68 68) u119 119),Z707,Z707⟩,⟨Z1934,(R (R Z7239 u74 74) u89 89),Z1934,Z1934⟩,(R Z2813 u51 51),Z4992⟩,⟨⟨(R u82 Z1133 82),(R (R (R Z6820 u21 21) u68 68) u85 85),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2130,Z7377,Z2130,Z2130⟩,(R (R Z3130 u57 57) u62 62),Z5248⟩⟩,⟨⟨⟨(R u2 Z157 2),(R Z6026 u68 68),(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R u32 Z1520 32),(R (R Z6972 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2338,(R (R Z7652 u21 21) u85 85),Z2338,Z2338⟩,Z3642⟩,⟨⟨Z512,(R (R (R Z6450 u21 21) u85 85) u89 89),Z512,Z512⟩,⟨Z1800,Z7165,Z1800,Z1800⟩,Z2628,Z3866⟩,⟨⟨Z769,(R Z6746 u68 68),Z769,Z769⟩,⟨Z1969,(R Z7265 u74 74),Z1969,Z1969⟩,(R u113 Z2933 113),Z5066⟩,⟨⟨(R u32 Z1215 32),(R (R Z6836 u68 68) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2170,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2170,Z2170⟩,(R (R u126 Z3210 126) u128 128),Z5280⟩⟩,⟨⟨⟨Z283,Z6130,Z283,Z283⟩,⟨(R u32 Z1573 32),(R Z7040 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),(R (R Z7668 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3699⟩,⟨⟨Z564,Z6542,Z564,Z564⟩,⟨Z1846,(R Z7189 u74 74),Z1846,Z1846⟩,(R Z2677 u114 114),Z4745⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R Z6768 u68 68) u89 89),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z2018,(R Z7296 u89 89),Z2018,Z2018⟩,Z3006,Z5122⟩,⟨⟨Z1307,(R Z6861 u68 68),Z1307,Z1307⟩,⟨Z2224,Z7458,Z2224,Z2224⟩,Z3339,Z5391⟩⟩,⟨⟨⟨Z336,(R Z6202 u74 74),Z336,Z336⟩,⟨(R u96 Z1644 96),Z7102,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),(R (R Z7685 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3767⟩,⟨⟨Z651,(R Z6638 u119 119),Z651,Z651⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7223 u74 74) u119 119),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R Z2757 u50 50),Z4860⟩,⟨⟨(R Z986 u81 81),(R Z6787 u68 68),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u112 Z2067 112),(R (R (R Z7339 u21 21) u85 85) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3052,(R Z5186 u127 127)⟩,⟨⟨Z1405,Z6892,Z1405,Z1405⟩,⟨Z2241,(R Z7578 u89 89),Z2241,Z2241⟩,Z3436,Z5720⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R (R (R Z5982 u21 21) u68 68) u85 85),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u96 Z1457 96),Z6924,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2314,(R (R (R Z7640 u21 21) u85 85) u89 89),Z2314,Z2314⟩,Z3559⟩,⟨⟨(R u65 Z443 65),Z6326,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1763 u66 66) u114 114),Z7131,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u113 Z2511 113),Z7771,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3832⟩,⟨⟨Z735,(R (R Z6731 u68 68) u74 74),Z735,Z735⟩,⟨Z1953,(R (R (R Z7244 u74 74) u89 89) u119 119),Z1953,Z1953⟩,Z2864,Z5012⟩,⟨⟨(R u82 Z1140 82),(R (R (R Z6824 u21 21) u68 68) u85 85),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2135,Z7386,Z2135,Z2135⟩,(R u126 Z3141 126),Z5258⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6050,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1533 32),(R (R Z6976 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2342,(R (R (R Z7656 u21 21) u85 85) u119 119),Z2342,Z2342⟩,Z3649⟩,⟨⟨Z531,(R (R Z6470 u21 21) u85 85),Z531,Z531⟩,⟨Z1813,(R Z7173 u74 74),Z1813,Z1813⟩,(R (R Z2649 u50 50) u51 51),Z3871⟩,⟨⟨Z774,(R (R (R Z6753 u68 68) u74 74) u89 89),Z774,Z774⟩,⟨Z1976,(R Z7270 u74 74),Z1976,Z1976⟩,(R (R (R Z2967 u50 50) u57 57) u62 62),Z5070⟩,⟨⟨(R u96 Z1232 96),(R Z6840 u68 68),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2184 u74 74),(R (R Z7429 u21 21) u85 85),(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R u48 (R u32 Z3274 32) 48),Z5298⟩⟩,⟨⟨⟨(R Z295 u66 66),Z6146,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1582 32),(R Z7044 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R (R Z7672 u21 21) u85 85),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3706⟩,⟨⟨Z591,Z6558,Z591,Z591⟩,⟨Z1856,(R Z7193 u74 74),Z1856,Z1856⟩,(R u49 Z2682 49),Z4773⟩,⟨⟨Z936,(R Z6773 u68 68),Z936,Z936⟩,⟨(R Z2026 u119 119),(R Z7303 u119 119),(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R (R Z3023 u51 51) u57 57),Z5139⟩,⟨⟨(R u82 Z1348 82),(R Z6873 u68 68),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2228,(R Z7479 u119 119),Z2228,Z2228⟩,Z3392,(R Z5531 u127 127)⟩⟩,⟨⟨⟨Z346,(R Z6222 u74 74),Z346,Z346⟩,⟨(R u96 Z1649 96),(R (R Z7108 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),(R Z7689 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3774⟩,⟨⟨Z666,(R Z6690 u119 119),Z666,Z666⟩,⟨Z1900,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z1900,Z1900⟩,Z2770,Z4913⟩,⟨⟨Z1014,(R (R (R Z6806 u21 21) u68 68) u85 85),Z1014,Z1014⟩,⟨(R u112 Z2074 112),Z7355,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3075,Z5211⟩,⟨⟨(R Z1409 u89 89),(R Z6897 u119 119),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2261 48),(R Z7593 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3446,Z5744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z5991 u68 68),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1485,(R Z6928 u119 119),Z1485,Z1485⟩,⟨Z2328,(R (R Z7644 u21 21) u85 85),Z2328,Z2328⟩,Z3613⟩,⟨⟨(R u2 Z470 2),Z6342,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R (R Z1787 u3 3) u33 33),Z7136,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2516 113),(R Z7787 u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3852⟩,⟨⟨Z740,(R (R Z6737 u68 68) u89 89),Z740,Z740⟩,⟨Z1957,(R Z7249 u74 74),Z1957,Z1957⟩,(R (R Z2888 u119 119) u128 128),Z5058⟩,⟨⟨Z1180,(R (R (R Z6828 u21 21) u68 68) u85 85),Z1180,Z1180⟩,⟨Z2146,Z7391,Z2146,Z2146⟩,(R u126 Z3189 126),Z5262⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6090,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u126 (R u96 Z1549 96) 126),(R (R Z6981 u21 21) u85 85),(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,⟨(R u48 Z2349 48),(R (R Z7660 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3661⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6486 u21 21) u85 85),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1818,(R Z7178 u74 74),Z1818,Z1818⟩,Z2660,Z3886⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6758 u68 68) u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1993,(R (R Z7279 u74 74) u119 119),Z1993,Z1993⟩,(R u126 Z2978 126),Z5083⟩,⟨⟨(R u96 Z1241 96),(R Z6845 u68 68),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2203,(R (R Z7433 u21 21) u85 85),Z2203,Z2203⟩,Z3320,Z5328⟩⟩,⟨⟨⟨Z300,Z6162,Z300,Z300⟩,⟨(R u96 Z1603 96),Z7055,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),(R (R Z7676 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3758⟩,⟨⟨Z618,(R Z6586 u119 119),Z618,Z618⟩,⟨(R Z1867 u68 68),(R (R Z7198 u74 74) u119 119),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u49 Z2693 49),Z4814⟩,⟨⟨Z967,(R Z6777 u68 68),Z967,Z967⟩,⟨(R u48 Z2035 48),(R Z7328 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3035,Z5144⟩,⟨⟨Z1374,(R (R Z6878 u68 68) u119 119),Z1374,Z1374⟩,⟨Z2232,(R (R (R Z7567 u21 21) u85 85) u89 89),Z2232,Z2232⟩,Z3399,Z5601⟩⟩,⟨⟨⟨Z350,Z6242,Z350,Z350⟩,⟨(R u96 Z1655 96),(R (R Z7112 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),(R Z7698 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3799⟩,⟨⟨Z670,(R (R Z6714 u68 68) u74 74),Z670,Z670⟩,⟨Z1918,(R (R (R Z7231 u21 21) u74 74) u85 85),Z1918,Z1918⟩,(R u126 Z2780 126),Z4927⟩,⟨⟨(R u82 Z1019 82),(R Z6810 u68 68),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7365,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3086,Z5225⟩,⟨⟨(R u32 Z1419 32),(R (R Z6906 u74 74) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2275 112),(R Z7601 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3455,Z5775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23434 ok23434)
