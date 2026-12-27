import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s32561 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539315) (lf 8590786602) (lf 57349)) (node (lf 1008911880453079192) (lf 963886881576763476) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1613893) (lf 9371981927318366765128) (lf 1613893) (lf 1613893)) (node (lf 68726792478765) (lf 738667307521572876) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828892453707914) (lf 878300893853155356) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 59926403915789) (lf 8486511163792654336024) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 76974404853772) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259515448) (lf 846754803861651470) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805780629) (lf 1008913530189774888) (lf 10805780629) (lf 10805780629)) (node (lf 2023615) (lf 9372062967922403770396) (lf 2023615) (lf 2023615)) (node (lf 15101141145) (lf 108861181181966) (lf 15101141145) (lf 15101141145)) (node (lf 3514795) (lf 81372451291156) (lf 3514795) (lf 3514795))) (node (node (lf 8117414157133615939724) (lf 1008913530995081268) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557187741) (lf 9371846803936382615596) (lf 106115557187741) (lf 106115557187741)) (node (lf 1585320401457348640) (lf 120958896275516) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3350935) (lf 882793494874718240) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3539325) (lf 891820486949388356) (lf 1335431)) (node (lf 125905692598437) (lf 1026938375871692886) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 9298276031209849946212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958547) (lf 882782500026875916) (lf 958547) (lf 958547))) (node (node (lf 18253725708) (lf 1134992877333479452) (lf 18253725708) (lf 18253725708)) (node (lf 12953444525) (lf 8486258964412544385052) (lf 12953444525) (lf 12953444525)) (node (lf 1843401) (lf 1112510064977739808) (lf 1843401) (lf 1843401)) (node (lf 16846250171) (lf 693635713455046676) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618171440365453450) (lf 864785695783780396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526453) (lf 9371954882630858309662) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 9932963860) (lf 14967070875) (lf 14967070875)) (node (lf 3375385) (lf 84669777657882) (lf 3375385) (lf 3375385))) (node (node (lf 122608365609119) (lf 963872584167505978) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905971869) (lf 9298276000423524368428) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789603) (lf 13288439878) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 87969521041440) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 783709907374686232) (lf 108860241936454) (lf 11074117765)) (node (lf 15503515811) (lf 1144037459983581280) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 12013830180) (lf 876623) (lf 876623)) (node (lf 8389599349) (lf 8117234003248553295886) (lf 8389599349) (lf 8389599349))) (node (node (lf 99516071190675) (lf 954849991749959710) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466515) (lf 9297942725255005323292) (lf 1466515) (lf 1466515)) (node (lf 16443416725) (lf 107764152860740) (lf 16443416725) (lf 16443416725)) (node (lf 139105000128700) (lf 738671709728833556) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 33537319477261) (lf 1144008872681259052) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393243) (lf 9150485872852442087464) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218709) (lf 90170691190816) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326245) (lf 990876587396923418) (lf 3326245) (lf 3326245))) (node (node (lf 35736342749213) (lf 963877535526600768) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228243487) (lf 9298194940028278063156) (lf 4228243487) (lf 4228243487)) (node (lf 134155788370084) (lf 1048684) (lf 134155788370084) (lf 134155788370084)) (node (lf 3178845) (lf 990882084955062308) (lf 3178845) (lf 3178845)))) (node (node (node (lf 891803995751956615) (lf 1035911486507892760) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 32438747504683) (lf 1135033563021803622) (lf 32438747504683) (lf 32438747504683)) (node (lf 1794187) (lf 1466472) (lf 1794187) (lf 1794187)) (node (lf 16980549813) (lf 738668407033200654) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893331) (lf 878296496611885096) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759972) (lf 8412670146501176623132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150857) (lf 103363488743436) (lf 14430150857) (lf 14430150857)) (node (lf 70927023808577) (lf 882786897804951572) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 103914386186381) (lf 1116988374428614702) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860061) (lf 8412499018511429255212) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664121374) (lf 122056797306916) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473717) (lf 846764694902751264) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293657) (lf 963880284506996808) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806492703664705601592) (lf 8486511185782886891584) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 57731273498665) (lf 6936669403027247153164) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178861) (lf 107759119401002) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 548871) (lf 3424633) (lf 882808888037507132) (lf 548871)) (node (lf 11208532131) (lf 1026937276360065108) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 8412724220483030745172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13429788191944845590572) (lf 738667311950757900) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3154239495) (lf 878307490923020316) (lf 3154239495) (lf 3154239495)) (node (lf 12684992653) (lf 7895918118056491204636) (lf 12684992653) (lf 12684992653)) (node (lf 7449862223) (lf 1112479277846396948) (lf 7449862223) (lf 7449862223)) (node (lf 2056315) (lf 891790798524825614) (lf 2056315) (lf 2056315))) (node (node (lf 32437673631771) (lf 1116985075893731368) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 8264916051025648255006) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253227672) (lf 9530343438) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 3195149) (lf 7305631313796454940698) (lf 3195149) (lf 3195149))) (node (node (lf 18144022454287) (lf 1116991672963498036) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021045) (lf 9298113870836938735660) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025212065) (lf 12617367612) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506497) (lf 8117459193125526880288) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 3178881) (lf 999906876798517316) (lf 1597579)) (node (lf 8412526040113757855906) (lf 1135024763170685014) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7896134315035445444742) (lf 12013633548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2023669) (lf 990868890815528972) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 756691608145297438) (lf 1543675923) (lf 1543675923)) (node (lf 1581231) (lf 6420241642551826022428) (lf 1581231) (lf 1581231)) (node (lf 1744981) (lf 98417297588260) (lf 1744981) (lf 1744981)) (node (lf 70926889607277) (lf 6936696429023057936404) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 18143888236557) (lf 954857688331354156) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526441) (lf 8486276985408123666472) (lf 12953526441) (lf 12953526441)) (node (lf 51133398294557) (lf 87971265249306) (lf 51133398294557) (lf 51133398294557)) (node (lf 3490073) (lf 846761399320805402) (lf 3490073) (lf 3490073))) (node (node (lf 122608365592731) (lf 1026927929907249210) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401697948) (lf 9298023799943902789678) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 57731139264581) (lf 14764802140) (lf 57731139264581) (lf 57731139264581)) (node (lf 3260747) (lf 90167201579044) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221798021) (lf 837753102903230488) (lf 122053173510238) (lf 13221798021)) (node (lf 1384489) (lf 1035953271707844708) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385855844362) (lf 12616958003) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 8389566565) (lf 7231817309306648477710) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136316053) (lf 1008893187278503966) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987297813) (lf 8412553052910864777244) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 122057804021854) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104597278908) (lf 999880487445282836) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 51129237020685) (lf 878304193596047406) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126003273486450842) (lf 9298113868637915480104) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976811344076) (lf 108862389141536) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 3457321) (lf 999883788262293530) (lf 3457321) (lf 3457321))) (node (node (lf 53328528793625) (lf 1026927930309902400) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 9371846811632964010042) (lf 12953575583) (lf 12953575583)) (node (lf 134155788124324) (lf 639588119879991308) (lf 134155788124324) (lf 134155788124324)) (node (lf 3342685) (lf 999889284612472868) (lf 3342685) (lf 3342685)))) (node (node (node (lf 221195) (lf 1135014318682636312) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 1135043454868357240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241755205) (lf 1466478) (lf 6241755205) (lf 6241755205)) (node (lf 9298276040562678857908) (lf 8191093037137563779086) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14429708439) (lf 878300894658461736) (lf 14429708439) (lf 14429708439)) (node (lf 466983) (lf 9150548916650155622428) (lf 466983) (lf 466983)) (node (lf 16711950551) (lf 122055186694156) (lf 16711950551) (lf 16711950551)) (node (lf 70926889394241) (lf 891794097059708948) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 103914654638229) (lf 1144009972192886830) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221912093) (lf 9371756731943835041836) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699579551) (lf 11006902308) (lf 140202699579551) (lf 140202699579551)) (node (lf 3408183) (lf 87967909888032) (lf 3408183) (lf 3408183))) (node (node (lf 123705863954589) (lf 1026930679290298440) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575613) (lf 9298185939426093072448) (lf 12953575613) (lf 12953575613)) (node (lf 66527500738633) (lf 693631315408535564) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309933) (lf 999907975236206634) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 891816087292264508) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 1117009268907638868) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172896167502018) (lf 9298185957018279116896) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13429788191944442740780) (lf 990868890009813004) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 81605370723245044522893318) (lf 963856091493089308) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61026049810447) (lf 9150296715071022415900) (lf 61026049810447) (lf 61026049810447)) (node (lf 1827023) (lf 135799618994196) (lf 1827023) (lf 1827023)) (node (lf 8523833403) (lf 78072708399118) (lf 8523833403) (lf 8523833403))) (node (node (lf 50031738740763) (lf 1144006673658003496) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825639449) (lf 8264925058224903012382) (lf 3825639449) (lf 3825639449)) (node (lf 6376104027) (lf 87970862596116) (lf 6376104027) (lf 6376104027)) (node (lf 3326221) (lf 720660610022637594) (lf 3326221) (lf 3326221))) (node (node (lf 52228882915343) (lf 1144013270727770164) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138605) (lf 9150593961442522431532) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843421) (lf 122058944790596) (lf 1843421) (lf 1843421)) (node (lf 3195205) (lf 990879886200242208) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 136348770959427) (lf 107760730308676) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 1026943873429831776) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 57729259987013) (lf 16577101844) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056439) (lf 76973062553612) (lf 2056439) (lf 2056439))) (node (node (lf 29139004465171) (lf 783713205909569566) (lf 29139004465171) (lf 29139004465171)) (node (lf 1581225) (lf 8264916049926136627228) (lf 1581225) (lf 1581225)) (node (lf 12544308434414017740820) (lf 12013387818) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 70926889361469) (lf 8191075026037589147668) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33537051025429) (lf 1008913530458210348) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622809) (lf 8412526037910170271784) (lf 16711622809) (lf 16711622809)) (node (lf 68725718556749) (lf 107762474844186) (lf 68725718556749) (lf 68725718556749)) (node (lf 3244315) (lf 8191237158922709663770) (lf 3244315) (lf 3244315))) (node (node (lf 8191075032088930599054) (lf 1135014320964337722) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564735) (lf 9298185929530488422446) (lf 1564735) (lf 1564735)) (node (lf 59930430971973) (lf 14899019870) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391829) (lf 846766897147379748) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764852231) (lf 900827138058944536) (lf 8590819432) (lf 4764852231)) (node (lf 10920940896786378440740) (lf 1135032458745249859) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1679499) (lf 16577495108) (lf 1679499) (lf 1679499)) (node (lf 7852564533) (lf 6051252710184853962766) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230220957885309074) (lf 1035914785042776094) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568007182266614972436) (lf 7822320292945868685340) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104422856248672278) (lf 12013535336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204511772894) (lf 7231970434992514236436) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 85837127663781805736280076) (lf 900827139535339566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026797) (lf 9150611973642008690728) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298154428528259072156) (lf 10738303008) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3309867) (lf 84670986158106) (lf 3309867) (lf 3309867))) (node (node (lf 2214830105) (lf 1116999922857476160) (lf 2214830105) (lf 2214830105)) (node (lf 17114325179) (lf 9298167921729048674362) (lf 17114325179) (lf 17114325179)) (node (lf 108203214755541699262988326) (lf 6051198665889813790732) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3318163) (lf 90167336337444) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1269899) (lf 878288799225069596) (lf 1269899) (lf 1269899)) (node (lf 33538124898341) (lf 1144052853146370172) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241755149) (lf 1112479277309526028) (lf 6241755149) (lf 6241755149)) (node (lf 974935) (lf 882783596853936142) (lf 974935) (lf 974935))) (node (node (lf 10330428900450345598996) (lf 878307491728326696) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564857) (lf 9150593952646429409308) (lf 1564857) (lf 1564857)) (node (lf 16711868569) (lf 9396289548) (lf 16711868569) (lf 16711868569)) (node (lf 3227907) (lf 990873289130475540) (lf 3227907) (lf 3227907))) (node (node (lf 121508719763613) (lf 864790093830291508) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810925) (lf 9150422824656682041388) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161129118) (lf 14764703786) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3359035) (lf 7305757417884556427296) (lf 3359035) (lf 3359035))) (node (node (lf 106113677893785) (lf 1117002671837872200) (lf 106113677893785) (lf 106113677893785)) (node (lf 869299194305118368) (lf 8412724213885960978504) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13282128667113555558440) (lf 6936696424625011425292) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244399) (lf 120953259130922) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 999902478349353020) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1144030866671910996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 9372081019704308629600) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13503584176538449985582) (lf 846753702739410956) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 927837190347636870) (lf 1026927927893983260) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11745419407) (lf 7379454319987958022172) (lf 11745419407) (lf 11745419407)) (node (lf 14966972559) (lf 135800021647386) (lf 14966972559) (lf 14966972559)) (node (lf 16980598971) (lf 6051225691885624573972) (lf 16980598971) (lf 16980598971))) (node (node (lf 85232590957988797898440714) (lf 810742500255236140) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120705081) (lf 9371846796239801221150) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 107762072190996) (lf 14832853203) (lf 14832853203)) (node (lf 3440913) (lf 738675008666370074) (lf 3440913) (lf 3440913))) (node (node (lf 122606352326811) (lf 900822189384204346) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472877) (lf 9150611975841031946284) (lf 139101174472877) (lf 139101174472877)) (node (lf 6913040483) (lf 13154385988) (lf 6913040483) (lf 6913040483)) (node (lf 3342661) (lf 999887085454999584) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 878288798956634136) (lf 999907975907491910) (lf 2483200005)) (node (lf 6912598055) (lf 1117015865977405536) (lf 6912598055) (lf 6912598055)) (node (lf 1646789) (lf 16577151002) (lf 1646789) (lf 1646789)) (node (lf 2056371) (lf 6051198666989325418510) (lf 2056371) (lf 2056371))) (node (node (lf 46732801187861) (lf 864777999202385950) (lf 46732801187861) (lf 46732801187861)) (node (lf 483379) (lf 9297933718055750565916) (lf 483379) (lf 483379)) (node (lf 14832804037) (lf 1112510066856788028) (lf 14832804037) (lf 14832804037)) (node (lf 114852565098911132447113276) (lf 6936714443421567451156) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569883) (lf 1116987274916986924) (lf 51131384569883) (lf 51131384569883)) (node (lf 67623924883483) (lf 8412580081105698816040) (lf 67623924883483) (lf 67623924883483)) (node (lf 105181121531399715726983196) (lf 10335617050) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3490077) (lf 891797395594592282) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140077751713934) (lf 900827140743299136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 9371846808334429126708) (lf 8523358271) (lf 8523358271)) (node (lf 107598678058756990325784612) (lf 884840) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408215) (lf 882795694300626980) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208351879) (lf 1008889888743620632) (lf 11208351879) (lf 11208351879)) (node (lf 1333122668064743460) (lf 1144039662764933220) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 1695883) (lf 14764925020) (lf 1695883) (lf 1695883)) (node (lf 16712114389) (lf 8117288046444081840142) (lf 16712114389) (lf 16712114389))) (node (node (lf 1237015) (lf 1135014319085289502) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 9150485866255372320796) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038103) (lf 84671790792716) (lf 14967038103) (lf 14967038103)) (node (lf 70927023841401) (lf 846758102396534804) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 121506840682651) (lf 1008901983371526190) (lf 121506840682651) (lf 121506840682651)) (node (lf 33539064504349) (lf 9298194933431208296488) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690001951) (lf 103365099356196) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440943) (lf 7305649331493499338784) (lf 3440943) (lf 3440943))) (node (node (lf 6509830173) (lf 1144021520621748288) (lf 6509830173) (lf 6509830173)) (node (lf 1581121) (lf 9371972912422530613306) (lf 1581121) (lf 1581121)) (node (lf 135255433986214) (lf 666609717644263436) (lf 135255433986214) (lf 135255433986214)) (node (lf 3539297) (lf 103361072824362) (lf 3539297) (lf 3539297)))) (node (node (node (lf 81000834017453136196747268) (lf 878296495806578716) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59927477723179) (lf 9297996766251510611992) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679501) (lf 1112496869495832588) (lf 1679501) (lf 1679501)) (node (lf 2023639) (lf 78073915850766) (lf 2023639) (lf 2023639))) (node (node (lf 88520954929301) (lf 954870334661230632) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466535) (lf 9298185919634883772444) (lf 1466535) (lf 1466535)) (node (lf 16711852233) (lf 90169483231246) (lf 16711852233) (lf 16711852233)) (node (lf 3326211) (lf 81371109064724) (lf 3326211) (lf 3326211))) (node (node (lf 121508719730829) (lf 954862086377865268) (lf 121508719730829) (lf 121508719730829)) (node (lf 95509714830349899919622172) (lf 8412616112101741101100) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010329693) (lf 901162) (lf 70925010329693) (lf 70925010329693)) (node (lf 3522875) (lf 846764699466301472) (lf 3522875) (lf 3522875))) (node (node (lf 864779649745649816) (lf 1144024265844047944) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1614019) (lf 9150611991234194735176) (lf 1614019) (lf 1614019)) (node (lf 7449960491) (lf 8191075021639542636556) (lf 7449960491) (lf 7449960491)) (node (lf 3342703) (lf 122053039210538) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 8590819370) (lf 286725)) (node (lf 1008911880453062808) (lf 1008922874092453972) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 55531042054213) (lf 9298276015816687157320) (lf 55531042054213) (lf 55531042054213)) (node (lf 68726792429613) (lf 6936714439023520940044) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7527046286980775231620) (lf 837755301926486044) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59927477723149) (lf 9371954879332323426328) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989319) (lf 1112479277443743758) (lf 6375989319) (lf 6375989319)) (node (lf 13872496543863466164280) (lf 8117450176030667472910) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393365) (lf 1026913083346157608) (lf 12416393365) (lf 12416393365)) (node (lf 1368215) (lf 9150341752166807830558) (lf 1368215) (lf 1368215)) (node (lf 16711950489) (lf 120955809267726) (lf 16711950489) (lf 16711950489)) (node (lf 3547567) (lf 720660605593452570) (lf 3547567) (lf 3547567))) (node (node (lf 8117414155484147122316) (lf 1026919680415924276) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472891) (lf 8265096202707324796972) (lf 139101174472891) (lf 139101174472891)) (node (lf 1585337444088905760) (lf 122058407919676) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3375425) (lf 882793495143153696) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 3359103) (lf 990899677141106756) (lf 1597575)) (node (lf 125906229469349) (lf 1035945571368353878) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768159698950) (lf 9372063007504822370404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007699) (lf 8117459182130410602508) (lf 1007699) (lf 1007699))) (node (node (lf 149535728975884) (lf 1135014318951071772) (lf 149535728975884) (lf 149535728975884)) (node (lf 1433773) (lf 9150341751067296202780) (lf 1433773) (lf 1433773)) (node (lf 123159128408264) (lf 98417028956192) (lf 123159128408264) (lf 123159128408264)) (node (lf 16846119099) (lf 693635715065659412) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618172539877081226) (lf 878307491996762156) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622761) (lf 9298185920734395400222) (lf 12416622761) (lf 12416622761)) (node (lf 16846119067) (lf 9932996628) (lf 16846119067) (lf 16846119067)) (node (lf 3408153) (lf 84670985617434) (lf 3408153) (lf 3408153))) (node (node (lf 87421577519247) (lf 1008908580441292858) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905906333) (lf 9297969756748374245422) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772475619) (lf 13288456262) (lf 15772475619) (lf 15772475619)) (node (lf 3162443) (lf 846766893926006820) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 878297595049787416) (lf 108860241985606) (lf 13221601413)) (node (lf 15503581351) (lf 1144037459110920259) (lf 15503581351) (lf 15503581351)) (node (lf 745539) (lf 16577232932) (lf 745539) (lf 745539)) (node (lf 8121131109) (lf 8191020979543525720078) (lf 8121131109) (lf 8121131109))) (node (node (lf 99516339658901) (lf 954870333990141982) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 7379535384781250838556) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 135802840219716) (lf 134705007206597) (lf 134705007206597)) (node (lf 1139548161054572732) (lf 738671711339446292) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 51129505521677) (lf 1144021519279570988) (lf 51129505521677) (lf 51129505521677)) (node (lf 855787295844221082) (lf 9298059825442386935848) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890928797) (lf 10737762336) (lf 123709890928797) (lf 123709890928797)) (node (lf 3375401) (lf 990876587665358874) (lf 3375401) (lf 3375401))) (node (node (lf 53328528793629) (lf 1008911878976176192) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341871) (lf 9298023806540972556346) (lf 8523341871) (lf 8523341871)) (node (lf 125909249589412) (lf 1048686) (lf 125909249589412) (lf 125909249589412)) (node (lf 3195229) (lf 990882085223497764) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1138699) (lf 1116976279800709144) (lf 1138699) (lf 1138699)) (node (lf 32438613270563) (lf 1144040757645852683) (lf 32438613270563) (lf 32438613270563)) (node (lf 1925259) (lf 2023528) (lf 1925259) (lf 1925259)) (node (lf 16443547861) (lf 6936714440123032567822) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671562903) (lf 783718703467708456) (lf 10671562903) (lf 10671562903)) (node (lf 9002857885867424759956) (lf 9150539909450900865052) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868629) (lf 107761535320076) (lf 16711868629) (lf 16711868629)) (node (lf 70927023611969) (lf 882786898073387028) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 121506572230797) (lf 1116999921649516590) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221977645) (lf 9150368781461153497132) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862871) (lf 11006705700) (lf 140202833862871) (lf 140202833862871)) (node (lf 3506485) (lf 882793492458586144) (lf 3506485) (lf 3506485))) (node (node (lf 6510092321) (lf 1008916277022687304) (lf 6510092321) (lf 6510092321)) (node (lf 96718788228421268288241696) (lf 9298167925027583557696) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500755017) (lf 7231817308207136849932) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195245) (lf 107759387836458) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 882808888305942588) (lf 286739)) (node (lf 15235063971) (lf 1035944471856726100) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115943859833552900) (lf 9298185950421209350228) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13429720636300764741676) (lf 738667313292935180) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3154370575) (lf 900805696709787676) (lf 3154370575) (lf 3154370575)) (node (lf 103915460010125) (lf 8264852999531353325596) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989263) (lf 846758101792555028) (lf 6375989263) (lf 6375989263)) (node (lf 8523849851) (lf 990869991937769486) (lf 8523849851) (lf 8523849851))) (node (node (lf 32437539397651) (lf 1116999921246863400) (lf 32437539397651) (lf 32437539397651)) (node (lf 1515577) (lf 8412490003615593103390) (lf 1515577) (lf 1515577)) (node (lf 1117010369560772760) (lf 9530359822) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 3244301) (lf 8117288053041151606810) (lf 3244301) (lf 3244301))) (node (node (lf 52229017165851) (lf 1116999922052169780) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399599773) (lf 8265105209906579554348) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843423) (lf 12617515068) (lf 1843423) (lf 1843423)) (node (lf 3522881) (lf 891800694129475616) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3211649) (lf 999906878006476868) (lf 1335443)) (node (lf 8412490009117514285188) (lf 1135024766928781398) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 16577036300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056437) (lf 990868891083964428) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 878294296917508126) (lf 1812111379) (lf 1812111379)) (node (lf 12953428137) (lf 6862963500321660567580) (lf 12953428137) (lf 12953428137)) (node (lf 51132995510293) (lf 135804584968234) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926889607261) (lf 7231844334202947633172) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 33537319477275) (lf 954870334929666092) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526425) (lf 9150359772062875484200) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057749) (lf 90170288537626) (lf 68725987057749) (lf 68725987057749)) (node (lf 3522841) (lf 846761399723458586) (lf 3522841) (lf 3522841))) (node (node (lf 122606218043535) (lf 1116994971498381370) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401632412) (lf 9371846805035894243374) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 57731139264549) (lf 14764834908) (lf 57731139264549) (lf 57731139264549)) (node (lf 3293515) (lf 90168543756324) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1105927) (lf 864774700667502616) (lf 122054381469790) (lf 1105927)) (node (lf 57727112241189) (lf 1117018061242564708) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695949) (lf 12617932860) (lf 1695949) (lf 1695949)) (node (lf 8389566549) (lf 8117261024846317568014) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136348821) (lf 1008913529518686238) (lf 117110136348821) (lf 117110136348821)) (node (lf 93089501971846011145191444) (lf 9150422815860589019164) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 135804585050206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 81370840121364) (lf 2089087) (lf 2089087))) (node (node (lf 51131384569877) (lf 864786795295408174) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126004372998078618) (lf 8412724196293774934056) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8265136760400524181660) (lf 120957017227296) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162411) (lf 84669778165786) (lf 3162411) (lf 3162411))) (node (node (lf 4362346527) (lf 1035933476740448320) (lf 4362346527) (lf 4362346527)) (node (lf 17114341567) (lf 9150539925943575281722) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 639588121490604044) (lf 1892455) (lf 1892455)) (node (lf 3162463) (lf 999889285820432420) (lf 3162463) (lf 3162463)))) (node (node (node (lf 352267) (lf 1143997877564981272) (lf 352267) (lf 352267)) (node (lf 90068884532267570048622602) (lf 1135043458626453624) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7315497029) (lf 2023534) (lf 7315497029) (lf 7315497029)) (node (lf 991351) (lf 738668411193950222) (lf 991351) (lf 991351))) (node (node (lf 7895918115861830975622) (lf 837761898996252712) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 319511) (lf 9371909845535072895004) (lf 319511) (lf 319511)) (node (lf 15101255833) (lf 9396092940) (lf 15101255833) (lf 15101255833)) (node (lf 70926620958785) (lf 891794097462362132) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 121506840682645) (lf 1144021519413788718) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311917) (lf 7379535393577343860780) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194702) (lf 12616957994) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3424567) (lf 87968178323488) (lf 3424567) (lf 3424567))) (node (node (lf 106113677910169) (lf 1035937874786959432) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575585) (lf 9150539933640156676168) (lf 12953575585) (lf 12953575585)) (node (lf 66527500738601) (lf 693631315676971020) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342701) (lf 108858631045162) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 990895279094595644) (lf 1106053)) (node (lf 29139809902597) (lf 1135023663659057236) (lf 29139809902597) (lf 29139809902597)) (node (lf 7822338331541218279556) (lf 9371972933313251541088) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826438291503) (lf 76972793610252) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96217938911367) (lf 1008892087766876188) (lf 96217938911367) (lf 96217938911367)) (node (lf 11142112669538808283150) (lf 9371657643955939688476) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1695887) (lf 882803943590625306) (lf 1695887) (lf 1695887)) (node (lf 17114833147) (lf 78073916358670) (lf 17114833147) (lf 17114833147))) (node (node (lf 85231410240267290920763402) (lf 1144021519011135528) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639541) (lf 8265006123018195828766) (lf 8120639541) (lf 8120639541)) (node (lf 6241869851) (lf 90169885884436) (lf 6241869851) (lf 6241869851)) (node (lf 3162383) (lf 6936714446720102334490) (lf 3162383) (lf 3162383))) (node (node (lf 86441664369572614550798358) (lf 1144021519816441908) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557138589) (lf 9298167914032467279916) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101304993) (lf 13154189380) (lf 15101304993) (lf 15101304993)) (node (lf 3227973) (lf 990879886334459936) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 702645114081869848) (lf 107760730341444) (lf 1409392645)) (node (lf 1368103) (lf 1035951068926492768) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 10335182874) (lf 13490512069) (lf 13490512069)) (node (lf 2023603) (lf 76974404763660) (lf 2023603) (lf 2023603))) (node (node (lf 29139004497941) (lf 878297595452440606) (lf 29139004497941) (lf 29139004497941)) (node (lf 105564794618024) (lf 8412490002516081475612) (lf 105564794618024) (lf 105564794618024)) (node (lf 14832804051) (lf 16576790570) (lf 14832804051) (lf 14832804051)) (node (lf 68726792364093) (lf 720657311219318804) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237069845) (lf 1026915282369413164) (lf 51129237069845) (lf 51129237069845)) (node (lf 1531963) (lf 8412553059507934543912) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 108861986488346) (lf 68725718556701) (lf 68725718556701)) (node (lf 3277083) (lf 882790196339834906) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627843104918) (lf 1144016569262653498) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592315) (lf 9371972905825460846638) (lf 4362592315) (lf 4362592315)) (node (lf 59930430971941) (lf 14899052638) (lf 59930430971941) (lf 59930430971941)) (node (lf 3490133) (lf 8117450188125295378468) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4764917767) (lf 954846693215076376) (lf 8590835816) (lf 4764917767)) (node (lf 1333122667058085924) (lf 1135032463510175844) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1695939) (lf 13289021510) (lf 1695939) (lf 1695939)) (node (lf 7852433461) (lf 720654008523685902) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230218758660702340) (lf 1116979578335592478) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 8265042150715703230492) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419007622332438) (lf 16576938088) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204511772862) (lf 8117414150532183326740) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 88521223397525) (lf 954858787842981934) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738222026781) (lf 9298185926231953539112) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976408625308) (lf 10738319392) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3326251) (lf 738678302637850656) (lf 3326251) (lf 3326251))) (node (node (lf 35736342732825) (lf 1135012668542779456) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819226783) (lf 8486529196882861523002) (lf 12819226783) (lf 12819226783)) (node (lf 135255434215622) (lf 6936642381429482881036) (lf 135255434215622) (lf 135255434215622)) (node (lf 3342687) (lf 90168544296996) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1155085) (lf 756690508633669660) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 1144052852273938499) (lf 24741897609229) (lf 24741897609229)) (node (lf 7315496973) (lf 135799081615372) (lf 7315496973) (lf 7315496973)) (node (lf 2040055) (lf 891790796242894862) (lf 2040055) (lf 2040055))) (node (node (lf 1261038683667218452) (lf 900812293779554344) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1515687) (lf 9371954881531346681884) (lf 1515687) (lf 1515687)) (node (lf 15101239497) (lf 81373390077966) (lf 15101239497) (lf 15101239497)) (node (lf 3252619) (lf 999880488116797460) (lf 3252619) (lf 3252619))) (node (node (lf 103914386137229) (lf 878307492533633076) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570810909) (lf 8412580083304722071596) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918370892693662) (lf 14898937898) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3391803) (lf 8117414157129253093408) (lf 3391803) (lf 3391803))) (node (node (lf 123705863938201) (lf 1135017066589290568) (lf 123705863938201) (lf 123705863938201)) (node (lf 1597507) (lf 9150593976835685220424) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 7231844329804901122060) (lf 1925227) (lf 1925227)) (node (lf 3260783) (lf 120953527566378) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 103361475838012) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 1008923973604081750) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 9150621013826612281444) (lf 1630279) (lf 1630279)) (node (lf 13503584176538181550126) (lf 846753704350023692) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 927837191354310794) (lf 1035913685531148316) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12819226767) (lf 7822176177757792567324) (lf 12819226767) (lf 12819226767)) (node (lf 1695945) (lf 84670986248218) (lf 1695945) (lf 1695945)) (node (lf 17114816747) (lf 6936669407425293664276) (lf 17114816747) (lf 17114816747))) (node (node (lf 102815008792731) (lf 878300894926897196) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825541145) (lf 8412724190796216795166) (lf 3825541145) (lf 3825541145)) (node (lf 16846135515) (lf 108861583835156) (lf 16846135515) (lf 16846135515)) (node (lf 3457297) (lf 738675009874329626) (lf 3457297) (lf 3457297))) (node (node (lf 88521357582479) (lf 900827140340645946) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472861) (lf 9298185928430976794668) (lf 139101174472861) (lf 139101174472861)) (node (lf 7181475939) (lf 120959567364166) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 999887086797176864) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 756688309610414104) (lf 999907976310145094) (lf 4630683653)) (node (lf 11745435815) (lf 1135030260728823904) (lf 11745435815) (lf 11745435815)) (node (lf 745549) (lf 10737836064) (lf 745549) (lf 745549)) (node (lf 1859763) (lf 666610812995141646) (lf 1859763) (lf 1859763))) (node (node (lf 83418980732527781374738436) (lf 878307491057238046) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482931) (lf 9371720694350722990108) (lf 1482931) (lf 1482931)) (node (lf 16443482325) (lf 1112511166368432188) (lf 16443482325) (lf 16443482325)) (node (lf 139105067049149) (lf 7231862348601457147924) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 18143888187405) (lf 1116999921515298860) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665770) (lf 8265042157312772997160) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 105181121531399715726917660) (lf 10335649818) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3490079) (lf 891797395863027738) (lf 3490079) (lf 3490079))) (node (node (lf 1318945) (lf 954868683447631936) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 8412724202890844700724) (lf 4228341807) (lf 4228341807)) (node (lf 125909316706469) (lf 901224) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424599) (lf 882795695508586532) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 13355835527) (lf 13355835527)) (node (lf 11342766245) (lf 1117019160754192486) (lf 11342766245) (lf 11342766245)) (node (lf 1794243) (lf 16577691740) (lf 1794243) (lf 1794243)) (node (lf 16712114357) (lf 8191075022739054264334) (lf 16712114357) (lf 16712114357))) (node (node (lf 2080579607) (lf 1144001176099864606) (lf 2080579607) (lf 2080579607)) (node (lf 134702859460773) (lf 9298059818845317169180) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430036119) (lf 87970325725196) (lf 14430036119) (lf 14430036119)) (node (lf 70927023841377) (lf 7305793440084505690132) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 86322065875085) (lf 1008913530592428078) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860085) (lf 9371981909726180720680) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701855) (lf 107763145932836) (lf 69825498701855) (lf 69825498701855)) (node (lf 3375413) (lf 8191093047033168429088) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293661) (lf 954873081494143048) (lf 53330676293661) (lf 53330676293661)) (node (lf 70922862567457) (lf 9150620990736868098106) (lf 70922862567457) (lf 70922862567457)) (node (lf 1108012517094375590) (lf 666609719254876172) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457381) (lf 103361341259818) (lf 3457381) (lf 3457381)))) (node (node (node (lf 774704907278172292) (lf 783712106397941788) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926403964941) (lf 9150449835259330035736) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832738501) (lf 1112510063635562508) (lf 14832738501) (lf 14832738501)) (node (lf 2039929) (lf 7231970431693979353102) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 963862688562855976) (lf 10268893333) (lf 10268893333)) (node (lf 1466519) (lf 9371972895929856196636) (lf 1466519) (lf 1466519)) (node (lf 14295834777) (lf 9529802766) (lf 14295834777) (lf 14295834777)) (node (lf 3416479) (lf 81371243282452) (lf 3416479) (lf 3416479))) (node (node (lf 6936696433977169445004) (lf 954870335466537012) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 95509714830349899516968988) (lf 8486403088396713525292) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690051105) (lf 1048618) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178813) (lf 7305793446681575456800) (lf 3178813) (lf 3178813))) (node (node (lf 1008894837821505688) (lf 1144024264971190339) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1630403) (lf 9298185943824139583560) (lf 1630403) (lf 1630403)) (node (lf 16779141346) (lf 720652913172807692) (lf 16779141346) (lf 16779141346)) (node (lf 3482023) (lf 122053173428266) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 8590835754) (lf 548869)) (node (lf 1335331) (lf 1008922877850550356) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904130) (lf 9372062992111659581512) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 59930162339885) (lf 7231862344203410636812) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1171471) (lf 878304192388087836) (lf 1171471) (lf 1171471)) (node (lf 12684992677) (lf 9298185917435860516888) (lf 12684992677) (lf 12684992677)) (node (lf 7449731143) (lf 98415820996622) (lf 7449731143) (lf 7449731143)) (node (lf 16712114361) (lf 882783599270068238) (lf 16712114361) (lf 16712114361))) (node (node (lf 12416458905) (lf 1026927928699289640) (lf 12416458905) (lf 12416458905)) (node (lf 2023591) (lf 7379472335485979164702) (lf 2023591) (lf 2023591)) (node (lf 16711753881) (lf 122055320911886) (lf 16711753881) (lf 16711753881)) (node (lf 3383707) (lf 6936696432321592819738) (lf 3383707) (lf 3383707))) (node (node (lf 8117414157133615890572) (lf 1026927929504596020) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399665325) (lf 8412670155297269645356) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101321437) (lf 12617318460) (lf 15101321437) (lf 15101321437)) (node (lf 3408193) (lf 882793495277371424) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3383707) (lf 990899677409542212) (lf 1204363)) (node (lf 125906229436549) (lf 1117010364661170262) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 9372081021903331885156) (lf 127008023060679) (lf 127008023060679)) (node (lf 811091) (lf 891789699013197836) (lf 811091) (lf 811091))) (node (node (lf 18253873166) (lf 1144000076588236828) (lf 18253873166) (lf 18253873166)) (node (lf 12953444521) (lf 9297915703657241051164) (lf 12953444521) (lf 12953444521)) (node (lf 5839167571) (lf 882803944261713956) (lf 5839167571) (lf 5839167571)) (node (lf 9372081034554964132026) (lf 6051252713483388846100) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1286173) (lf 900814492802809900) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 7379472340983537303592) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 9933013012) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 7231970438291049119770) (lf 3424537) (lf 3424537))) (node (node (lf 105014032031887) (lf 1008913531397734458) (lf 105014032031887) (lf 105014032031887)) (node (lf 7084401006900703232156) (lf 9150422825756193669166) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007331) (lf 13288603718) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 882795691481841700) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 810731505138958360) (lf 999920070803832924) (lf 11074183301)) (node (lf 15503515783) (lf 1144037463741677664) (lf 15503515783) (lf 15503515783)) (node (lf 876611) (lf 1466410) (lf 876611) (lf 876611)) (node (lf 8121131093) (lf 666610817155891214) (lf 8121131093) (lf 8121131093))) (node (node (lf 117108525703317) (lf 963857191004717086) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538930286613) (lf 7822257242551085383708) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330671253) (lf 135802974437446) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104999932092) (lf 846758097832984596) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 51131384602653) (lf 810743599766863918) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126004373065261234) (lf 9371846801737359360040) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218653) (lf 103364830920736) (lf 139103322218653) (lf 139103322218653)) (node (lf 3408169) (lf 999883786651680794) (lf 3408169) (lf 3408169))) (node (node (lf 2214846489) (lf 1008913531800387648) (lf 2214846489) (lf 2214846489)) (node (lf 12953575611) (lf 9150485882748046737466) (lf 12953575611) (lf 12953575611)) (node (lf 1099004218327990436) (lf 6936615359831718608908) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277149) (lf 999889284209819684) (lf 3277149) (lf 3277149)))) (node (node (node (lf 106507) (lf 1116999920173121560) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 1144040758518464614) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226382986) (lf 1466476) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16443547829) (lf 7231862345302922264590) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546515) (lf 878297596123529256) (lf 10671546515) (lf 10671546515)) (node (lf 9002839869819446395028) (lf 9298113862040845713436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150809) (lf 108861046964236) (lf 14430150809) (lf 14430150809)) (node (lf 70926889590881) (lf 882786898207604756) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 121508719730843) (lf 1135002772938129454) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977629) (lf 9371729710346070769708) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025162911) (lf 11006738468) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522869) (lf 990879885126090784) (lf 3522869) (lf 3522869))) (node (node (lf 88521357631641) (lf 1008916280780783688) (lf 88521357631641) (lf 88521357631641)) (node (lf 11806492703664705601568) (lf 9371954901322555981888) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500754985) (lf 8117261023746805940236) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244397) (lf 107760730013738) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 548883) (lf 3473785) (lf 882808888440160316) (lf 548883)) (node (lf 1351717) (lf 1035944475614822484) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 9298185951520720978006) (lf 125907840344261) (lf 125907840344261)) (node (lf 13429788191944845393964) (lf 846753699786473484) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 5301854223) (lf 954848892238331932) (lf 5301854223) (lf 5301854223)) (node (lf 103365704188044) (lf 8412426952121298173980) (lf 103365704188044) (lf 103365704188044)) (node (lf 7449731087) (lf 882803943187972116) (lf 7449731087) (lf 7449731087)) (node (lf 8389615723) (lf 999877189850349582) (lf 8389615723) (lf 8389615723))) (node (node (lf 50031738724379) (lf 1134999474403246120) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362543157) (lf 9150359766565317345310) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867118911640) (lf 9530507278) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3260685) (lf 8191075029336124031002) (lf 3260685) (lf 3260685))) (node (node (lf 18144022421519) (lf 1135006071473012788) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021037) (lf 9371909854331165917228) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321377) (lf 108864805060676) (lf 15101321377) (lf 15101321377)) (node (lf 3547567) (lf 8191345248612301635616) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 94567328669740) (lf 107759388131396) (lf 1597587)) (node (lf 8412526037914533249156) (lf 1144031962425442390) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 12013649934) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007267) (lf 999876090338721804) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 774706006654812190) (lf 10403094675) (lf 10403094675)) (node (lf 1417385) (lf 7379472334386467536924) (lf 1417385) (lf 1417385)) (node (lf 12544308438262509879364) (lf 12013338666) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 70926889492573) (lf 7305631310497920057364) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51129505521691) (lf 963864887586111532) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 9371720700947792756776) (lf 16711688377) (lf 16711688377)) (node (lf 53332555767837) (lf 10335109146) (lf 53332555767837) (lf 53332555767837)) (node (lf 3162395) (lf 846761400931418138) (lf 3162395) (lf 3162395))) (node (node (lf 122608365592719) (lf 1116999922454822970) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298010295745849426076) (lf 8412724199592309817390) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 59930162520133) (lf 14764851292) (lf 59930162520133) (lf 59930162520133)) (node (lf 3342667) (lf 7231970443788607258660) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1543626759) (lf 878307490654584856) (lf 122053173543006) (lf 1543626759)) (node (lf 57728185999397) (lf 1117018065000661092) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679555) (lf 12617441340) (lf 1679555) (lf 1679555)) (node (lf 8389566517) (lf 693632415188598798) (lf 8389566517) (lf 8389566517))) (node (node (lf 6641530511650192507012) (lf 1026907585788018718) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 9371783744745506291740) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 12013387880) (lf 1761367) (lf 1761367)) (node (lf 70927023726687) (lf 81371242774548) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 51131384569869) (lf 878307492130979886) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 9298167911833444024360) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344028) (lf 122056528871456) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3195179) (lf 84670986125338) (lf 3195179) (lf 3195179))) (node (node (lf 6509830175) (lf 1035935129564659776) (lf 6509830175) (lf 6509830175)) (node (lf 12819325103) (lf 8412724206189379584058) (lf 12819325103) (lf 12819325103)) (node (lf 57731273482279) (lf 5682263784414951669772) (lf 57731273482279) (lf 57731273482279)) (node (lf 3211615) (lf 90167336304676) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1155211) (lf 1144021517937393688) (lf 1155211) (lf 1155211)) (node (lf 90068884532266470469812234) (lf 1144050654123114616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5167947789) (lf 1466496) (lf 5167947789) (lf 5167947789)) (node (lf 1040503) (lf 738668411462385678) (lf 1040503) (lf 1040503))) (node (node (lf 1253401) (lf 878304193193394216) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 8412724189696705167388) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868617) (lf 9396125708) (lf 16711868617) (lf 16711868617)) (node (lf 14167680482238421467232) (lf 8191345242015231868948) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 103914654638221) (lf 837768496066019380) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311901) (lf 7822257251347178405932) (lf 68723839311901) (lf 68723839311901)) (node (lf 8265145767599913156766) (lf 13153894442) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3506487) (lf 87968312541216) (lf 3506487) (lf 3506487))) (node (node (lf 123705863954585) (lf 1035937878545055816) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953559201) (lf 9371900862525073948744) (lf 12953559201) (lf 12953559201)) (node (lf 57731139051561) (lf 693631317019148300) (lf 57731139051561) (lf 57731139051561)) (node (lf 3162479) (lf 108860241657898) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 990895279497248828) (lf 1138821)) (node (lf 55528894308389) (lf 1135023667417153620) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 9298194964217533874272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13503584176538450182222) (lf 7231970430594467725324) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 783713206178758790) (lf 1008913529384468508) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11142328850567594852390) (lf 6346436651858344083484) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14966972615) (lf 1112496870435356698) (lf 14966972615) (lf 14966972615)) (node (lf 16980599019) (lf 78073916391438) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590831888008332066826) (lf 783720902490964012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543145) (lf 8412580075608140677150) (lf 4362543145) (lf 4362543145)) (node (lf 6376087579) (lf 9932455956) (lf 6376087579) (lf 6376087579)) (node (lf 3211535) (lf 7231862351899992031258) (lf 3211535) (lf 3211535))) (node (node (lf 88521357615247) (lf 864793392365174842) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472885) (lf 9371954890327439704108) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101304993) (lf 13154222148) (lf 15101304993) (lf 15101304993)) (node (lf 3260741) (lf 990879887542419488) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 878287699444989976) (lf 107760730357828) (lf 2483134469)) (node (lf 3154452519) (lf 1035951072684589152) (lf 3154452519) (lf 3154452519)) (node (lf 13490512069) (lf 12013748250) (lf 13490512069) (lf 13490512069)) (node (lf 2056419) (lf 5682263785514463297550) (lf 2056419) (lf 2056419))) (node (node (lf 46731190542357) (lf 810734803673841694) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 8486276978811053899804) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 882808885621522483) (lf 14295916741) (lf 14295916741)) (node (lf 114852675792889672658419772) (lf 720657311487754260) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537051025421) (lf 1026927928967725100) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064422427) (lf 9150422822457658785832) (lf 33539064422427) (lf 33539064422427)) (node (lf 105181121531399715726983244) (lf 120956614574106) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3293467) (lf 882790197950447642) (lf 3293467) (lf 3293467))) (node (node (lf 8191210140627843104910) (lf 1144021520219095098) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592303) (lf 7084387492795500675124) (lf 4362592303) (lf 4362592303)) (node (lf 57731139018789) (lf 14899069022) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539285) (lf 8191237164420267802660) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4765048839) (lf 954870333587488792) (lf 8590835820) (lf 4765048839)) (node (lf 10920940896786378440740) (lf 1144039659006836836) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1794255) (lf 14764703795) (lf 1794255) (lf 1794255)) (node (lf 16980582645) (lf 6936696425724523053070) (lf 16980582645) (lf 16980582645))) (node (node (lf 7822230220957683957892) (lf 1116999920575774750) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 8412616103305648078876) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248573974) (lf 78074720927756) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1148555360443547838) (lf 846758100785922068) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88521223397517) (lf 954870335063883822) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311931) (lf 9371972902526925963304) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 10738466848) (lf 1826911) (lf 1826911)) (node (lf 3359023) (lf 6936714450018637217824) (lf 3359023) (lf 3359023))) (node (node (lf 53328528777241) (lf 1135014321366990912) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325167) (lf 9150611983537613340730) (lf 17114325167) (lf 17114325167)) (node (lf 135255434215590) (lf 7231790286609372577804) (lf 135255434215590) (lf 135255434215590)) (node (lf 3490145) (lf 882808885621522474) (lf 3490145) (lf 3490145)))) (node (node (node (lf 3020005381) (lf 878294296783290396) (lf 3020005381) (lf 3020005381)) (node (lf 59926403964965) (lf 1144052856904466556) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679557) (lf 1112492471449255948) (lf 1679557) (lf 1679557)) (node (lf 2089207) (lf 990869989521440782) (lf 2089207) (lf 2089207))) (node (node (lf 1261038684137005078) (lf 900827139132686376) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1515671) (lf 8486529180390187106332) (lf 1515671) (lf 1515671)) (node (lf 16711950549) (lf 84671925010446) (lf 16711950549) (lf 16711950549)) (node (lf 3293443) (lf 999880488385232916) (lf 3293443) (lf 3293443))) (node (node (lf 121506572181645) (lf 900818890849321012) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570745373) (lf 7822320301741961707564) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371950412022486253726) (lf 852010) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3440955) (lf 8191201133424225517600) (lf 3440955) (lf 3440955))) (node (node (lf 123708011454621) (lf 1135017070347386952) (lf 123708011454621) (lf 123708011454621)) (node (lf 565315) (lf 9371954905720602493000) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 7305631306099873546252) (lf 7449976939) (lf 7449976939)) (node (lf 3285391) (lf 120953661784106) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 103362683846716) (lf 1138823)) (node (lf 125906229436579) (lf 1008923977362178134) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 9298194966416557129828) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007733) (lf 8117450174931155845132) (lf 1007733) (lf 1007733))) (node (node (lf 7600842271574514024582) (lf 1116978478823964700) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 104465350049934) (lf 8264898035527627112476) (lf 104465350049934) (lf 104465350049934)) (node (lf 1843407) (lf 1112479278651703328) (lf 1843407) (lf 1843407)) (node (lf 17114816731) (lf 7231817312605183361044) (lf 17114816731) (lf 17114816731))) (node (node (lf 6862900449933387776138) (lf 837764098019508268) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 9150593953745941037086) (lf 8120639529) (lf 8120639529)) (node (lf 14832853147) (lf 120956211920916) (lf 14832853147) (lf 14832853147)) (node (lf 3490065) (lf 891797393312661530) (lf 3490065) (lf 3490065))) (node (node (lf 105014166282383) (lf 954865384912748602) (lf 105014166282383) (lf 105014166282383)) (node (lf 103915996946589) (lf 9371972904725949218860) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 122059079008326) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 87968178831392) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 774702708119928856) (lf 999907977518104646) (lf 4630814725)) (node (lf 15503532199) (lf 1135030264486920288) (lf 15503532199) (lf 15503532199)) (node (lf 876621) (lf 10738393120) (lf 876621) (lf 876621)) (node (lf 9224480056518695862450) (lf 6936642382528994508814) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980840616371454885892) (lf 900806796221415454) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1532083) (lf 8412499009715336232988) (lf 1532083) (lf 1532083)) (node (lf 14832803989) (lf 103366106349628) (lf 14832803989) (lf 14832803989)) (node (lf 139104664395965) (lf 8117306064141126238228) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537319477269) (lf 1135001673426501676) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 8412616109902717845544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105181121517887267174711324) (lf 10335666202) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3227941) (lf 891797397205205018) (lf 3227941) (lf 3227941))) (node (node (lf 18144022470681) (lf 954870336271843392) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341791) (lf 9150611980239078457396) (lf 4228341791) (lf 4228341791)) (node (lf 134705543946405) (lf 1048680) (lf 134705543946405) (lf 134705543946405)) (node (lf 3490135) (lf 891802893421166628) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355901063) (lf 1026904287253135384) (lf 13355901063) (lf 13355901063)) (node (lf 12416524453) (lf 1117019164512288870) (lf 12416524453) (lf 12416524453)) (node (lf 1925315) (lf 14898937907) (lf 1925315) (lf 1925315)) (node (lf 16980549861) (lf 720654012952870926) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838675991) (lf 1144021518340046878) (lf 5838675991) (lf 5838675991)) (node (lf 134702322458773) (lf 9371846795140289593372) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 90169349013516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70927023841345) (lf 8117450179329202356244) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 103914386186389) (lf 1026916381881040942) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064438813) (lf 9298275998224501112872) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364418591) (lf 108862657576996) (lf 69825364418591) (lf 69825364418591)) (node (lf 3391797) (lf 738678306798600224) (lf 3391797) (lf 3391797))) (node (node (lf 4362346521) (lf 954873085252239432) (lf 4362346521) (lf 4362346521)) (node (lf 70922862534689) (lf 9298194943326812946490) (lf 70922862534689) (lf 70922862534689)) (node (lf 66527500755045) (lf 5903651734897633214476) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359079) (lf 103361475477546) (lf 3359079) (lf 3359079)))) (node (node (node (lf 918820095354028164) (lf 878297595318222876) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33538124849165) (lf 9371810764144247308312) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758931085) (lf 98415686778892) (lf 13758931085) (lf 13758931085)) (node (lf 70926621024313) (lf 8117414147233648443406) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10805780631) (lf 963877533915988008) (lf 10805780631) (lf 10805780631)) (node (lf 1564839) (lf 9150620974244193681436) (lf 1564839) (lf 1564839)) (node (lf 16711852185) (lf 103363622961166) (lf 16711852185) (lf 16711852185)) (node (lf 3449251) (lf 81372451242004) (lf 3449251) (lf 3449251))) (node (node (lf 8117288054694580748428) (lf 963869285632622644) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557187765) (lf 9150485875051465343020) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329633) (lf 107764756545596) (lf 70925010329633) (lf 70925010329633)) (node (lf 3277117) (lf 8117450185926272122912) (lf 3277117) (lf 3277117))) (node (node (lf 8265006124671624773784) (lf 1144024269602144328) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1728707) (lf 9371972920119112007752) (lf 1728707) (lf 1728707)) (node (lf 68726792478821) (lf 720652913441243148) (lf 68726792478821) (lf 68726792478821)) (node (lf 3359091) (lf 122054381387818) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155655) (lf 3408249) (lf 8117450201319434911804) (lf 155655)) (node (lf 2885984291) (lf 1026937272601968724) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 9372081006510169096264) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13429788191944845590604) (lf 738667311682322444) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 2080497671) (lf 864776899690758172) (lf 2080497671) (lf 2080497671)) (node (lf 11611185293) (lf 6862900449926877265948) (lf 11611185293) (lf 11611185293)) (node (lf 5302181903) (lf 806234503185203220) (lf 5302181903) (lf 5302181903)) (node (lf 136905708437688) (lf 882783599538503694) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 828750302635278484) (lf 1035920282600914984) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2023575) (lf 7895981169550786134046) (lf 2023575) (lf 2023575)) (node (lf 1008923978503880856) (lf 9530310670) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3178765) (lf 7231844337501482516506) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 1035926879670681652) (lf 1302559) (lf 1302559)) (node (lf 103916399665309) (lf 9150539918246993887276) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101321437) (lf 12617351228) (lf 15101321437) (lf 15101321437)) (node (lf 3440961) (lf 882793496485330976) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3539327) (lf 999906876395864132) (lf 1335435)) (node (lf 6641602578041397330052) (lf 1117010368419266646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489772093634) (lf 9372081023002843512934) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 111830139851395718072385586) (lf 8191345237617185357836) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 1144021518205829148) (lf 1204243) (lf 1204243)) (node (lf 1433769) (lf 9371702679952213475356) (lf 1433769) (lf 1433769)) (node (lf 14430150867) (lf 1112496871106445348) (lf 14430150867) (lf 14430150867)) (node (lf 2072701) (lf 720657307058569236) (lf 2072701) (lf 2072701))) (node (node (lf 18143888236565) (lf 900827139401121836) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622837) (lf 8412490009113151242280) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605909) (lf 9933160468) (lf 68725718605909) (lf 68725718605909)) (node (lf 3473689) (lf 8117414153830718210074) (lf 3473689) (lf 3473689))) (node (node (lf 122606218076303) (lf 1026922978950807610) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697964) (lf 9297996778346138517550) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1876069) (lf 122060555403356) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 90166933143588) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 878300893584719896) (lf 999920072146010204) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 1035953267949748324) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 2023466) (lf 876635) (lf 876635)) (node (lf 8121131061) (lf 5903651735997144842254) (lf 8121131061) (lf 8121131061))) (node (node (lf 99516071190661) (lf 963877533244899358) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538661720085) (lf 8264979100320919928860) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206549) (lf 135804450832476) (lf 134705007206549) (lf 134705007206549)) (node (lf 1139548161054572732) (lf 882786895388819476) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 33537050976269) (lf 878300895061114926) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 8265096200508301541416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 107762877497376) (lf 139103053717661) (lf 139103053717661)) (node (lf 3424553) (lf 999883786920116250) (lf 3424553) (lf 3424553))) (node (node (lf 35736342749209) (lf 1026926277485690944) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 9298059835337991585850) (lf 12953575599) (lf 12953575599)) (node (lf 1099004218327990436) (lf 7231763265011608305676) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293533) (lf 999889284478255140) (lf 3293533) (lf 3293533)))) (node (node (node (lf 122891) (lf 1134990678310223896) (lf 122891) (lf 122891)) (node (lf 90067113590792198824411146) (lf 1144040762276560998) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 2023532) (lf 1679437) (lf 1679437)) (node (lf 16443416757) (lf 8117306060842591354894) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671546503) (lf 810740301231980584) (lf 10671546503) (lf 10671546503)) (node (lf 9002857884217955877012) (lf 8265105201110486532124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101255881) (lf 120955675049996) (lf 15101255881) (lf 15101255881)) (node (lf 70926889590849) (lf 8117459186528457113620) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88521223348365) (lf 1135014320159031342) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311925) (lf 9150395803058917769260) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862815) (lf 11006754852) (lf 140202833862815) (lf 140202833862815)) (node (lf 3359031) (lf 999887084515049504) (lf 3359031) (lf 3359031))) (node (node (lf 106113677910173) (lf 1026930675532202056) (lf 106113677910173) (lf 106113677910173)) (node (lf 11806492703664705568800) (lf 8486529200181396406336) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 57731273269289) (lf 8191048000041778364428) (lf 57731273269289) (lf 57731273269289)) (node (lf 3260781) (lf 990900775847247914) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 882808889648119868) (lf 548899)) (node (lf 29140078370853) (lf 1117009265149542484) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 9150612004428334268512) (lf 125908377215173) (lf 125908377215173)) (node (lf 110016824868412175078228012) (lf 882782497342308364) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5301985295) (lf 954870333855924252) (lf 5301985295) (lf 5301985295)) (node (lf 1433647) (lf 8486213928416270598172) (lf 1433647) (lf 1433647)) (node (lf 1695943) (lf 1112496870032703508) (lf 1695943) (lf 1695943)) (node (lf 8389615675) (lf 78072574181390) (lf 8389615675) (lf 8389615675))) (node (node (lf 32437673615379) (lf 1135014319756378152) (lf 32437673615379) (lf 32437673615379)) (node (lf 3825639465) (lf 9371720695450234617886) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 84672327663636) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 720660609754202138) (lf 3293453) (lf 3293453))) (node (node (lf 52229017165839) (lf 1135014320561684532) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021021) (lf 8412724198492798189612) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101321377) (lf 120959433146436) (lf 15101321377) (lf 15101321377)) (node (lf 3178821) (lf 990879885931806752) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 125353654517827) (lf 107759522349124) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1026943869671735392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 9933086740) (lf 1646665) (lf 1646665)) (node (lf 2007219) (lf 999876091680899084) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 878296495940796446) (lf 1220629) (lf 1220629)) (node (lf 1581229) (lf 7822194192156302082076) (lf 1581229) (lf 1581229)) (node (lf 12544308438262509879316) (lf 16576741418) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926889492541) (lf 8117288049742616723476) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15944730714125) (lf 1008900883859898412) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622825) (lf 8412499016312405999656) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057693) (lf 103364428267546) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195163) (lf 8117450182627737239578) (lf 3195163) (lf 3195163))) (node (node (lf 7010483411371519295630) (lf 1135009370007896122) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808193998979228) (lf 9150611976940543574062) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162520101) (lf 14764998748) (lf 59930162520101) (lf 59930162520101)) (node (lf 3375445) (lf 846766896878944292) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2617368583) (lf 900803497686532120) (lf 122054381502558) (lf 2617368583)) (node (lf 1333096278779019300) (lf 1135032459752079460) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1794253) (lf 13154803780) (lf 1794253) (lf 1794253)) (node (lf 7852564565) (lf 693632416530776078) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822122132367603810436) (lf 1026927928028200990) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593337364) (lf 8412580074508629049372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672326) (lf 16576790632) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 115457138711704186634747966) (lf 81372450734100) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 85837127663781805736280084) (lf 900815592314437678) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026805) (lf 8486529186987256873000) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811278492) (lf 10738270240) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3244331) (lf 84669778198554) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293663) (lf 1116998270033264704) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325087) (lf 9150593969139103825978) (lf 12819325087) (lf 12819325087)) (node (lf 61029942616135) (lf 5903624713299868942348) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277151) (lf 90168544264228) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1171595) (lf 711654512359882780) (lf 1171595) (lf 1171595)) (node (lf 1417261) (lf 1144050657881211000) (lf 1417261) (lf 1417261)) (node (lf 7315628109) (lf 1112477078286237708) (lf 7315628109) (lf 7315628109)) (node (lf 974951) (lf 846754799298101262) (lf 974951) (lf 974951))) (node (node (lf 10330428900450345598996) (lf 864783496760524840) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515699) (lf 8486511165991677591580) (lf 1515699) (lf 1515699)) (node (lf 14430052505) (lf 9396142092) (lf 14430052505) (lf 14430052505)) (node (lf 3162371) (lf 990873288862040084) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682637) (lf 878304193998700596) (lf 121506840682637) (lf 121506840682637)) (node (lf 33538661785629) (lf 8412553061706957799468) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161194654) (lf 13288128554) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3522871) (lf 7231970441589584003104) (lf 3522871) (lf 3522871))) (node (node (lf 123708011454623) (lf 1117002668079775816) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953526433) (lf 9371909869724328706120) (lf 12953526433) (lf 12953526433)) (node (lf 66527500509225) (lf 720652909012058124) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211631) (lf 999920069864292394) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 990895280705208380) (lf 1204357)) (node (lf 55528894341157) (lf 1144030862913814612) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 9371981940512506298464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13503516619794991923246) (lf 8117414146134136815628) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 927828394254614662) (lf 1026906486276390940) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11142328850567594819598) (lf 6862945485923151052828) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893165199) (lf 1112511164086730778) (lf 13893165199) (lf 13893165199)) (node (lf 16980599003) (lf 5903651739295679725588) (lf 16980599003) (lf 16980599003))) (node (node (lf 85232590957989897477251082) (lf 878297596391964716) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543129) (lf 9298023791147809767454) (lf 4362543129) (lf 4362543129)) (node (lf 14967087323) (lf 103364025614356) (lf 14967087323) (lf 14967087323)) (node (lf 3326223) (lf 738675008532152346) (lf 3326223) (lf 3326223))) (node (node (lf 105014166282395) (lf 878307492936286266) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557073053) (lf 8486529189186280128556) (lf 106115557073053) (lf 106115557073053)) (node (lf 1843361) (lf 13154238532) (lf 1843361) (lf 1843361)) (node (lf 3293509) (lf 999887085186564128) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 711652313336627224) (lf 990900776652734534) (lf 4630618117)) (node (lf 6912548903) (lf 1117015862219309152) (lf 6912548903) (lf 6912548903)) (node (lf 1646791) (lf 10335739930) (lf 1646791) (lf 1646791)) (node (lf 2056403) (lf 5903624714399380570126) (lf 2056403) (lf 2056403))) (node (node (lf 46732801155093) (lf 878300893987373086) (lf 46732801155093) (lf 46732801155093)) (node (lf 434227) (lf 9150359765465805717532) (lf 434227) (lf 434227)) (node (lf 117112149942421) (lf 990895284127760444) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672658288700) (lf 720657312829931540) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069837) (lf 1035935128222482476) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638576050203) (lf 9297996775047603634216) (lf 34638576050203) (lf 34638576050203)) (node (lf 105180088500219139439820828) (lf 122056126218266) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3326235) (lf 8117459189826991996954) (lf 3326235) (lf 3326235))) (node (node (lf 8191210140627843072142) (lf 900825487919087680) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592287) (lf 9297996781644673400884) (lf 4362592287) (lf 4362592287)) (node (lf 59930162274341) (lf 14899216478) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359063) (lf 882795693897973796) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10134610055) (lf 963853892469833752) (lf 10134610055) (lf 10134610055)) (node (lf 1333122668064743462) (lf 1144039658134208579) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1925327) (lf 14765416540) (lf 1925327) (lf 1925327)) (node (lf 16712114405) (lf 7231844330904412749838) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822230220957885309060) (lf 1134993976845107230) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 8486403079600620503068) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038151) (lf 81373255860236) (lf 14967038151) (lf 14967038151)) (node (lf 140204243140798) (lf 846758101188575252) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 103914654638235) (lf 963865987097739310) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504365) (lf 9150620980841263448104) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 11006197796) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408175) (lf 7231862355198526914592) (lf 3408175) (lf 3408175))) (node (node (lf 4362346525) (lf 1144019867797536832) (lf 4362346525) (lf 4362346525)) (node (lf 17114325151) (lf 9298185936127558189114) (lf 17114325151) (lf 17114325151)) (node (lf 1108012517094375590) (lf 8117234002149041668108) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3514795) (lf 891816085010481194) (lf 3514795) (lf 3514795)))) (node (node (node (lf 3020136461) (lf 774704907143184412) (lf 3020136461) (lf 3020136461)) (node (lf 33538124898317) (lf 8412426949922274918424) (lf 33538124898317) (lf 33538124898317)) (node (lf 1810637) (lf 882803942651101196) (lf 1810637) (lf 1810637)) (node (lf 2023655) (lf 78072305238030) (lf 2023655) (lf 2023655))) (node (node (lf 1261038684137005076) (lf 954855489308098600) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1564851) (lf 9150611967044938924060) (lf 1564851) (lf 1564851)) (node (lf 15101239449) (lf 87970459942926) (lf 15101239449) (lf 15101239449)) (node (lf 3318163) (lf 999880489727410196) (lf 3318163) (lf 3318163))) (node (node (lf 121508719730837) (lf 900827139937992756) (lf 121508719730837) (lf 121508719730837)) (node (lf 95507501207548606221221916) (lf 8265042159511796252716) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1843297) (lf 884778) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 846764697855688736) (lf 3506491) (lf 3506491))) (node (node (lf 123708011454617) (lf 1144024264971190283) (lf 123708011454617) (lf 123708011454617)) (node (lf 581699) (lf 8486529204579442917448) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 8117288045344570212364) (lf 7315742763) (lf 7315742763)) (node (lf 3309935) (lf 122052770775082) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 891820485338775620) (lf 1204359)) (node (lf 99517413531813) (lf 1026938372113596502) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768226848834) (lf 9371981942711529554020) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 958563) (lf 882782499758440460) (lf 958563) (lf 958563))) (node (node (lf 2214715405) (lf 1116999920441557020) (lf 2214715405) (lf 2214715405)) (node (lf 11745468585) (lf 8412471988117571960860) (lf 11745468585) (lf 11745468585)) (node (lf 1843405) (lf 1112492472791433248) (lf 1843405) (lf 1843405)) (node (lf 17114816699) (lf 8117261028144852451348) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043492070650799079562) (lf 878304193461829676) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639513) (lf 9298167906335885885470) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 122055723565076) (lf 16846151899) (lf 16846151899)) (node (lf 3277077) (lf 84669375004698) (lf 3277077) (lf 3277077))) (node (node (lf 122606352326799) (lf 954870335869190202) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905971885) (lf 9150620983040286703660) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772459235) (lf 13288407110) (lf 15772459235) (lf 15772459235)) (node (lf 3227975) (lf 87969521008672) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 878296495538143256) (lf 108859033976902) (lf 10000375941)) (node (lf 11745419427) (lf 1144037459110920203) (lf 11745419427) (lf 11745419427)) (node (lf 745551) (lf 16577200160) (lf 745551) (lf 745551)) (node (lf 2007157) (lf 7231790287708884205582) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371656237060) (lf 900827138461597726) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466531) (lf 9150368772665060474908) (lf 1466531) (lf 1466531)) (node (lf 14295802005) (lf 135802303348796) (lf 14295802005) (lf 14295802005)) (node (lf 139105000128732) (lf 8191093040436098662420) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 51129505521685) (lf 1135014320024813612) (lf 51129505521685) (lf 51129505521685)) (node (lf 105016045559963) (lf 8486403086197690269736) (lf 105016045559963) (lf 105016045559963)) (node (lf 105181121531399715324264476) (lf 10335813658) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 3309861) (lf 8191345245313766752282) (lf 3309861) (lf 3309861))) (node (node (lf 2214846493) (lf 963875882702389312) (lf 2214846493) (lf 2214846493)) (node (lf 8523341883) (lf 9371972909123995729972) (lf 8523341883) (lf 8523341883)) (node (lf 134155788370116) (lf 901228) (lf 134155788370116) (lf 134155788370116)) (node (lf 3539287) (lf 891802894763343908) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13356032135) (lf 1026927927625547800) (lf 13356032135) (lf 13356032135)) (node (lf 101166412513444) (lf 1135033559263707238) (lf 101166412513444) (lf 101166412513444)) (node (lf 1925339) (lf 14899142750) (lf 1925339) (lf 1925339)) (node (lf 16980549845) (lf 720654014295048206) (lf 16980549845) (lf 16980549845))) (node (node (lf 5838725143) (lf 774711504212951080) (lf 5838725143) (lf 5838725143)) (node (lf 6936804533563976614036) (lf 8265096193911231774748) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101255893) (lf 9395585036) (lf 15101255893) (lf 15101255893)) (node (lf 70927023808609) (lf 8191237155624174780436) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 121506572230805) (lf 1026927929101942830) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860077) (lf 7084333445201925619756) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424664186958) (lf 120957285662756) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3424565) (lf 738678307067035680) (lf 3424565) (lf 3424565))) (node (node (lf 6509830169) (lf 963880280748900424) (lf 6509830169) (lf 6509830169)) (node (lf 11806208975238779568160) (lf 9371846814931498893376) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 57731273498697) (lf 693631311247785996) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309929) (lf 990899676335603754) (lf 3309929) (lf 3309929)))) (node (node (node (lf 918828891447050372) (lf 810733704162213916) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59927477723173) (lf 9371846792941266337816) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832738445) (lf 135799082123276) (lf 14832738445) (lf 14832738445)) (node (lf 13872528070710259515496) (lf 846754802251038734) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 101715631349909) (lf 1008898684836642856) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564823) (lf 9298275991627431346204) (lf 1564823) (lf 1564823)) (node (lf 16711950537) (lf 107761669537806) (lf 16711950537) (lf 16711950537)) (node (lf 3482023) (lf 81372451274772) (lf 3482023) (lf 3482023))) (node (node (lf 8117414157133615939732) (lf 1008905281906409524) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557187757) (lf 9298059827641410191404) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010313249) (lf 108864268189756) (lf 70925010313249) (lf 70925010313249)) (node (lf 3309885) (lf 8191237162221244547104) (lf 3309885) (lf 3309885))) (node (node (lf 1008911880453079196) (lf 963886877818667092) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1859779) (lf 9150620998433449492552) (lf 1859779) (lf 1859779)) (node (lf 59930565189677) (lf 720652914783420428) (lf 59930565189677) (lf 59930565189677)) (node (lf 3391859) (lf 7382827050) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p32561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dc89489d311ae1b8c0dc856914e143e650986e913753f064c686e912e1286e484846108a2195c32a86590cb6286c4bc897d1306263427684e912ea25fc2a485ed0a5636a250dc0270cb6005432b822d0cb21954484846108a2009450d84ed09d213c42a480d321f23f04896ca0713b644ae10a85ed1ac53f067e0821510ba293c05b91298a5634727e0c9a110ba219c427852b0bda3f02617c86b0db6219a50dc6550c5619cc4848a29185e286c37486db137e447c5164c2f8cae287c10a865913fe009c32d8015045a009428180d310ae268605b8d12861719cc178832d0616138c27a8957937e286c37486e31452431c516430b92ae0cb41788673061627fc4dd84e914061ba43718a13218e285a4abc327065a0bc4339897112fa13a44bf86e90dc62634430d0c71321172633782ec8617009400a83270662034c185911d016e30ba185c32d05e60bc4484806f061626fc4d085c9046a0a744ab430b9212218488e80b7004a0054193833101a61a141968451005213b4209830b136e34842f689c713d716742df430b9212218417986730616266631a85d490c326640128015064e0cc406982f505e201c403789eb03722182185c2f105de01c41a584e91212447405b865306160bcc03791292256268c2e48235053a2562895c2b70dc607844d980f1069e1ca416787010ec544a617886730da54476198832d05e219cc425885709d2435642c90d30dc6431c4354999804a0054193833101a60cb417882ef00e208dc88e85c91332268617882ef00e226841a5869f0d3228b436e8a2890c321844688a23816e43ea4f5c025002a0c9c19880d308a200a486a8861144602dc27684d7082627ac893cd211a3244862188d1aa1ab009400a83270662034c19682f105de01c411b911d0b9243544ccc4e91332212486986990695266605b8998a1ab0bd417882ef08c21164038806f13420d2c34f856b0aea16340d7499985e20bbc03884ed09d243544f189990dc60d2c34f89f8a23b0cc419689bf109613b405b89b721ab179c69045c98ca60adc198868506161144014801507660d3c17687670e0a1d6c16782cd016e083410a885710ba13b420985c892132424339911d11fe448447790d50dc6195448886870d26449617886d2a2470bb483c8720a243447447f8673065a1a1c3158655121a1b6c488911f87961b4a88ec67308a200a401280150a0613d427f883b11ee104c479911d11de0cb434386570cb6240c47380d3080602dc68c511d8a0620ec27f88f3002a13d447b84e911f6037433884a508a200a4209831703ba03d439087050f6e134c2cb8d4f0862351a88dc2430bb14466392880b0f0d445e32a8686a22b0f2c349911381c21b52888c1431d2d443e1cd8180a21b4364861510b8c720c22884c31b04ae03d43a487fb0e4d441e50d8a33083a278a070c46108b201c40378029004e007400a856d01c207ac0d751058cca0b92881c07100da009400a839301a605f2880c07100de218c46981c51a9a43fe67b90fd832234a287dc07100de33cc68f81911a1d43e62288015005210545018a2f12fe278c87bc40321eb08546ad50f381663ae2878ce9702863732877d0ed1b9e04b46eb50ed826e04a475750e780e201b468790e71a2143ae093813b19b143a620e8eeaa1cf04a466b50e58e021ca2871ca69216e26aa870c5690371437e277850121bb28dc2308459139e4274374867514d21a4c36886d307ae15b286dc2bd0cea1a7c31e50d9a1b208441078982a1b324cc10a8918a1af271c108892085c30aec17042e585760b927c9c06f1cb23d941488f92a1ab243447786e911fd434e42c88670dd2212a868c3bb219f0984347833b85720cea866c473219709ec2fb860ca19320943db50c78d261b4a862c2731aed430e0368cdd1aae09ec6b250c18b2604040b58202a17f42ec05d50bd8412091a85dc7950e3f1fd438f50b98a3a047a16fc2bb05bd1b26364862b0d8942de15e869906911b1e32e86c7216b18d42e050b3857a0d0a858c65f0d8d169633b82410b4a17522e1c5c30c5a1722857c16b098a152a856c16f008601f2855c6630b7d42a61e586d482cf059c3efc06d007e01f237bc4d7085117c63cb85f10dee1f7a853c7e5214b200c3c944d58ce21352851c47f007e05d403e506180864182850c29705da1d64405876a88570fec215509f80da010c23e807ea13b29b451b86e3139d426e143807ea13308f42ec40e181c603842b68461006102660378098920f178c2f78906a12f090c84ac59d0ba9424e47985e513d541be036906e84d301ac134509190261d2a847c46b0b62182a846c32107e1422e29d90898e1a421e3fa87c4a10b0fd42db8408a1070fd423585b7007a10223a8c6f70ea1420601e83f50812086c83fc7970e7f1f4439f474d902a1d3238ac7150e9941f640d87fe8f37204c3cd507b85da1d6c83cc8250ecd41de3a588130e0d419e1eb869320cd1c4e4098712a0eb204c39650738e5e1c5640a8714a0e31fa43e8870ea0df11e403f473d90061cf2836c49301311f563eb87d4a0d70ecc15c826106a20cea834c4a509a1419e33a85670da9419633b823d0611418e1e8869f068d418623e8414a0bf19d482ec2430bb5416e11e85d4a0b30c3415b821706c60b325d2c3b3076a2e9282bc30d069e0f8233fc66b0cfd) (ReplayFast.packedGroup 6 0x1b4a2e4c90906161aac51284e510c60c6c33c8a3705760c844ce8a690db629b41e586d3185e234c06d81c901ea1c8438287670dae136634f89ab185e234c1de82b90c6a19e426b84d90ba60c2452d82330b9130be038806f01d243824cec3210cce0aec61746ab861628dc15d846108b201c426686ab060218c433a834b0ad629b484e89ab0db6155c5348cab192e0e5419a8cba8d570c2c51b8667057624243558321133a29b436d8a69185f0e5417184bd0d91267633886670796267443180dd0da61a7c4d58a0b05522582505c2b906360c8415d823507760bb43b387690e0a1bec390877314160fc417181bb015e03c2505c3bb069a0e541c88a69219e24e24cec3cb099a218607086d68d57133486e430b92121164014801d0ce60c2c26686ab10ae218427c8659085225d434382f3227217644c348618d560c2c484899d10ae25fc3398a0b0d0e0bc419689711f821b8c4304a0b8ce618ac32a8fc1131a1b6c88f8990933b215c4bc84cd08b21144014801d002a13fc214841312ea44e44c3899d12ae260a4cec6730cae4504179868692af17b42018d9290af19cc32d83270d0d1aae18584cd0ce6242422c84510052009c012801d002a0b0c42b86870cae196420c822d0d56140c27f80d3085244b44ce885d12ae279a4cec2151f6e268442746ab804e0b0c00a867310ae1a1c32b822d0cb2195431f862b12120c2c50586ab133a284c36d911f142d2676484830b0ce6215c343863f0cae195432c80270586005411686ab1416114401484190c56267452786db223e29524cec45108c215242668673042a3edc4ce850513e61b6c4fc83cb2225267610a830f0586009400a80d3133a447c617499d856e19c406e80b705a23af43ad85790e0a2672355c45108c21524014801508320c3c16182b70ce200945018a2f1476129410a8fb713c614140698859016e0b4475e8ec11d761d6c35585a90ff9282e0148451002a106418782b7141643e45018a2f147608541b382cd0eba1bec3918fb713c6141486980dd016e03ca87cca0b0052114400a8419061e1ba487c8a4f042a44fc869850513e63ede2f684031f6d44fe15b80dd016e078416890d5a27a03c2511c81b0e45282e22884610a9200a400a8419058600944dd89c3138e274c10a852b1f66100c4db850501a6434c05b8ebc8ffb1c143fe8626933b1edc834495388c211444ce485786161334014846110ae13e427f83310d0a0cb417a82f112120c3c339845908a201c4037801d144610b486a895321a62164371886b0d261b542b681af0d7e1b044cec1710a95254e17882ef061e0adc338807101ba44fc5018953141643e437180f5142e1c84349870506961d9c4ce83b305d944fe06e82b70ce201c42528653016e03cc39087230e0a1bec3db875d0f6241a416784af069a0d3c2bc90b31345435633889bb1386212c2528653016e037407987210e461c1437d87b70f6241a42bc84ae9447215c27c84ff06621a1419682f312120c2c33990d5144544f689a8722a1ab45042ce84350b7d288e2668025002a0b0c06982f505e2009c116913d21aa288c4ccc2f305e226643694a2388c21164038806f0ad606e489f86e31406288c464513f942e288c46d513d804a005416180d31376212c4e3913b816e08546894857865a0bcc17882c306161334339890908b200a4013801d002a10a442b84f5227644e489e89cb228208b489589c6a27b116400e802908520bd417982f108c201c4037913d0ad606e489f914114661b8c53251418b3a175a89fc2c3004e0054116913f0bda29543718a2ea27f01c40378d071a7236c46b18191042a233289ec2f305e2176451986e9218e297a89dc9b713c61ba437189f3218e27e289cc5e7226310746cf48578616133400a8331065a24241618673004a034c283885710a644bc8988836a26f1e1489ac81b0eb944c689890fb017220cc2cb807100da44ce2c8817ca26301c403685850b1a05f441980b921cd44be17a82f100e201bc0d7858d0371215e00a84510052104c2668459003a10a4178830f056e19c406e88571376254c50580f50e421c143b382ed07720ecc1db8a17133a23042b3911d8d3e1b52505c2f505e201c403781bb038e06bc4604953846e08d4505911b12a5215e2668459003a00a4214830f016e449c42b4a1b8e0a1d9c176485781ba0bd4178867100e201bc0798cf31a1e1c8438287b720d215540c881b911790c2e339845908a200a4012801d002a286c3438331064e0c2c27a84e909fe034c20989ff12fa215c21489df12af02dc893430b8ce6286c343832d05e20c2c2768956861719cc50d868706160cb4178911d09c6255a894c80b0e8d44763398687064e0cc417a82f108a201c40378029004a00540698507082644744bf8a0310b2278c05b80db1a42346489788c8a23b19cc34383310a0e0c9c19682f505e201c40379129223a25c442286e301b6264487088b4a23b00542288029082600943398687064e0cc4069832d05ea0bc4038806f223a26ec42589b7016e036c89888b8a25f44bc0dc511d802a11440148413004a19cc34383270662034c17a82f100e201bc371911d01b644cc46090e1142d44ce038806f01b602dc86389f911b644c60dc8d211a3244be26b9120a253009400a80d308c21144038806f21a6152406d8fc121f2)) (q (ReplayFast.packedGroup 6 0x3a8411350cf941e26240128015113a035405c853322593a86038806d050a0602286c90906160e1c50789ef002a1144014841321ee129c4c4807100da009c012865d1f82143406a8181074624e4113820f1ac51436038806d02fa227405c90ef1d41129e1c3830b121211440148015094e28dc2868101228e13942778a0f13de104c87b914b14d21ba44e781f1219d452e32e85bf0c6a1afa87bc989004e0054525822d21ed451e286830b12120e1c25390dd020228dc22c845103e207ac44e91470a5a283c760c4fb094514361858909070e129c23084590a1a227476090dd03ce15b48a591518cea453e1e586d69d830c2c4848387094e143444e8863146e06ec4c4807100da009400a90e311a6036c8a5914f139e1ba41db8a690d263b040c186c30982034a760c30f069a3b028a7c3ed08b21144038806d004a00540c180d309c2128a8a5ca3714da427436d8a69227f0e6c36450e383ce438a286c863037626241878125016614347dbcfb70eba43e637d872301ed438e84e8c2f87ae30ba7dbc34d061e0adc16582cf041e193449c8a690732080a253c1bb13120c3c15b84a7113a3edc43180b30a1a0d3407b87230df61d7416582cf041a085431f864d149629a485a86be8a1b22744c480710a1a0dcc1ac90e29f6f163427b81ed0202283c46980b921f5143644e898900e201b4012801510c603340598dd309b33a6c09b8ed2894f06ec187807103e607a40fa886311a6273c06d83b701ea1c9437e878707be0d341a7836721c50e1e185890900e201b487c889d09b20e1c0be818307420e4c53489cf0dd228dc0f98fb710c50e1e26c830b21f2227428689ef094e0aec484846108a20e1c2c981710a921984171832122950e1e038806d02f617241a683a1070e0e4c28084e70b0a29a44d589cf10c6289418a83b30dba0374536913f11a6071c760513f80e201bc1eb81b489b30c2c87c889d0a1a27bc2538a0f121202bc061886306361364292817702d644fc2738545144a29a425280dd0c9612bc3d8914d8df61c8c079513f88c2114403885490cc242dc4d5913f229742748a2c6930d8144fe51b846108b201c419083f107960f24536857111a6156c0e48f751e1b3c3419a8f6689b3242418590f9113a030c431831b015e14344f784a7141e0aec230845900e201bc89f81bb02d2165c51b8509228a0c840f388d301b603dc39087050ece452c67e8d2f1b02022c0c8852b12c2360c53483c70ae2136433086c2a29728dc15d8071229629a436d86b114da34d46b89063066a26aa8a5c8d3146e118422c80710cc242dc36189ab0d2629b42b8855b1a6e0cd46b95145946e273c84e86e914d2198434986c2a27f01c4036818107420e4c53489cf0dd2128451b478b8e061e2a87cc30b0a1a27bc2538a0f08c21144038806d004a005409290f9019e04042808a370a9614b469a8ce70252352a87cc125094e118422890f9061614344f784a7141e01c40369145227d452609d81271bc944b6038806d2259450e038806d2285451618584a7141e45142968597146d4516185850d13de129c507914510c61404277914703d6437a8a3ca25146e118422c807100da234c2b685591dda3cfc0978e26a28b02d468e513fa27e450e2968a370a02218c05a90f1a1de43c289fc07100da444c0ec8a370a02218c05a912da1de3a7a889c07100da37dc757812f1e151726230845100e201b40be817b07421522286c30b1212129c28685c910c54406230845121f316442a550e180e201b47778f41025e38a2869c5910a911726192801508a200a42178413141e0aec22c801d12ae292c33285c905c6434c1c983a1139e29a437486dd146e29b427581f30cea2894214810722720c0c2ec8a5aa1a700542288029085e104c5078957149601c4036889d1f8234e4675812f1a41433e44e8a0f08c21144038806d14d215442998d3519ce04bc68e45c9802a1144014842f0826283c4ab8a4b0cca0404061889d1f8201c40368d3919d604a46a7450d802a1144014842f0826283c03880ed0a1614342e490cf1a7235d46c98da9195612ac44e8d2121a63614358833521c5434e0368ceb1aea0e7416c893904e6358a867c42f002a11440148413141e255c52586651f83179c4f58a5a9f6f0c6c038806d02fa060c0dd81e903ea0d3446989cf076e036c760c3df192f446407a4a0b90161c922e4c07100de164c2c2910101d206c2253c2bb0616242422c80710052007433384a709ee13cc26f886313de10a451280dd0ce244e452d85c90642325c17184bd019622746558a0b135632ee1e28342995701c40368d3919d604dc6d44c978cce01c4036839306fa22744d58a0b1a7233ac09781371a4212f46d44a0b8cee17b4525911b2282258417e8a0a8b930c2c48484a709be289427989ef08b20074014842909ee218c89c8a5b0cee19c406e8667139e172453686dd077229a488d854112c208d435f8677063618d434c85d713560bcc15c82ed0ece1c14390874301e6093c057820d05c91726185890909be289427989ef08b2007401484292272296c33b85c90d571b4c31a85d28b9319dc17e85d8894f199c15d830b121228dc3558a250cf2138427284a713de218c2e489cf213a1ba40f08a690d2618f464b83d507ae2584469823501b644242f385ed14b616745254c978cf2) (ReplayFast.packedGroup 6 0x1834853840a9e130d34038806f12e224844eb884b110e0adc323838d016607544ca82cf1d2e1d7408486fb11721c8c1eb81af01b203c2750c395073e322e49086eb125d1d1e18e834d04de322c15d839507123a8442c89a31386224c37081d3076629041ef86750f0e18f437e87471e1244941724f09863a009c00a820d0456167451985e5046e0942750c2bb04de01c40368027002a1b7c37589d71096221c33a81d50c7a3a84172822b0b3a272c2f28eb31e1e04bc6fd4ea18cea44926fac10904c23c0a645c26f069a009c00a82271bea1bac5348c8b12e137d64bf86f30bd6170c5174c8b8dbe29a44c88675223d29a610786f30bd6170c44b885d03aa02cc7524a5b869a1184228854f06160e5c0ed8909072606d2484c8ff0dca24320dac7d9036a1bca3ecc97f0dca2632379c31d0cd60adc323820f094f1a0c1668387a26a201a185c2cb14761b9c4e142cb8dca1bac4e941db925e1b9449e41b58bca17ac0da86e5145e27ac51941b5949e27ac52f40e180e201b4013801512120c2c1c38989056e0c3c2538525036a076c07082cb146e1bcc25e8547097205ec534834d0c9a1ba44e78397070224e411389ab041e1a3c166875f0dfa207435c86030b86292a379ca3710c62624230845100e201b40138025002a283c0698549016e05ec1cd83a3139e24e411381e1041e3a92165c86313120adc038806f00da009400a85850a8a150c0d88a69141e034c469864d016e05ec06d834d059e1d7437d8723038a03c2070c90906160e1c4c484a7036a076c230845100e201b416580e102f612f486940e1894e0b2c3ec830b070e26245348909036a076c2308451004e00543798939044e083c2c88a370a921b6c37484bb09ca13ec53689cf13de0f2c52d80e11eba15f47e246f3836a0e5c37947d988c2114401480150972152428084128de70c2c1658a69094e273c3748591146d0b2e484830b070e262425381b503b60c3c15b807100de15142a38a37141e194c165834d07360e3c1d189cf213a26ac49c83b3041e0b343ae86fb0f0a0f7c0e788d301c60f5c0d742cb86160e1c4c48071216e26ac165834f06ae273c157893885970c2c03881b512120e1c4c484a703b601b40bd80af0a8e283c32985450a4a0c3c15b82cf0ec61c043d984af094a2894125c4ef0de5076e18782b700e201b40dd859302e228dc12581e503e2234c4e786e9076e29a42a390b7141e26ac329834f07be1e1437d875d059a083410781da8497164c51b817103761494187807100de218c12580b7141e151c53486db0dd229b44e783cb03ce42cc46989ab01b60d6c69780f519fa064439585810e061f62125c593146e05ac0b88071049629a436d86e914da273c1e590b313560d6c68b424b90c605c42c981bb061e0adc038806d0a8e42dc50785091356194c87188d301b603c439186fb0eba0b3c1688357041a076e1468938836b129c484830b070e2624187846108a222740ed81b50376164c2a5854f097212ec6fa886301663edc4c480b3061e0adc03890b713560d6476a8c8b1d8a3a6c52d833713de138451280dd01e21c8439187050df61d9c3ae82ed04960b2a6fac4a708a211841c381db036a164c3c9c54b09f61bce22c84510945076e0128015097a03520dac30b113a129c1c3898900e201bc37981b509721e4c51b81d50386076c43188d3139e038c418c3c9035d1e4e22c8029003a13dc27984df10c627bc21480b3224d06d644e846108a201c4037854b0b0a06c40df88d2836306c417f81b48de70c2c2538387121244044c4889d1bea01b46e78ea71d6620c42308451095212e425d8eab08da00dc52d89ef080e13cc3c9854f0de61a9c3f290cb1d69296e2f385ed14b627ac5254df588b201c40368029003a02e40598a0f10c612e427284fb085227bc286812f1bea37ec2188df28a1b3c3c78384311e11129e1858387131201c403684a70a1a3a840be889d1eea02cc43184f7146e3f04877d1130292437e0998ddc9f8301c4036857f22913dd6038806d21e244b2750c50d094e0c2c1c38989121201c40368027002a12fc2608ea113de43bc7ba818121be0e8c3288939044e292c1078fc11ac53dd6484830b070e129c28690ef1312118422c807100de009400a889d019a13dc27280fb146e28948a190f7222a15ac53690b70362155c4d588d306b2070c7ba514389ca13dc86e5115944a28dc4c4846108b201c40378027002a0e6449c8227041e43dc2b58a6d0362155c46981c31eb543de33a9114a1df2624012801514d2193486f80cd09ee13940818a370db61ba453689cf0cea0f2c1f880e10daa0abc34f83aca1bf02bc18782b700e201bc0368181018a0d3443182cf0eba1bec39180f301b2037406d8a2511a6137c0d78c2f07924272750c0af0a1a129c484830b070e262418782b700e201b4012801509f6138443180cd144a060406e834d1d420e6c534864d059e433e8a6875c9d4313cc27090dc8a1b129c484830b070e14344c4830f141e433c0368071004a005406a81811d4229a41cd90df01a5433e038806d02fa227405c914322593a864c48a0f0ca60adc038806d004a0054867817d030202bc069834d0a0213bc1678a37144a1d8c29584a50e021ecc257450d86160e1c50784a712121144014801513de104c87b850d14d2433c2e18027002a))) (q (q (ReplayFast.packedGroup 6 0x30bc46b49e39d7a07f2284c675218d103e05c852d02123a7a0fec0e10dd61b7c1d682130cf6009400a830b124223bc4eb831d0d261b1435f83a31d42197c06685091e1230bc0fe43ad81c20eb475a840f084b275c3758a40881f03841d6830b042619ec3498a6911fe270c87c85ef0bd610944f18a2f0a12103c8a550f99f8a17244bf50f38f0e43c640588089f8b0d8c3794a6981c20c2c34980710dd623bc53489711eca1bcc1a68357216e26527b2c6750bca17ac4e589c7197716742ea82fd0da529a634985c98cc21afa1d6c21301c229a465d8f650dca0eb41c9837d0b9222821d6ca3b055225941e5867512120c74534834d0fb20eb415b8647041e228416683810eb626bc382826107761dc4369868906753d960708cbb147624241098a69069a19ec7b287d90de617bc2f5842513c628bc2848663081e06d27b2c39306fa172444944258cea17bc2f285eb13c628cc517859d084a174a51dcf6514821b6451d4f658dca1b7c53845c980e201b42e486e510ce26bc0ea82a912ca09841f68f651e0604dc6f745c993460fb42e443ad824a2424534826f004e005411383ad1f8a0f1433a869f0da532ee070821314d209bc013801507360e541138cbb1d7a3f1600a8025019a3edc87886df10b23f144bf50f190d626447e2c0b3041e37427dbc8930dbe229275ec6751f893746038806d1d7a3a6409b8dd09977038447f86df12220f2c3498cba94d329a43728fb70d9224327dbca690dca0dbc7db86c9135d3ede53486e50dbe3edc36488a106ba0aa475489649f6f0c743358fb721871b245384fb780da01c40c081bb03ce060c15c806f07963edc43388d701b60ef407a87210e0a1d9c1768233046a0a744b24fb7804a005434986c30cbe19840694a6986de19ac47f885913460c7415c8a6903763edc0f388c901b60ef407a87210e0a1d9c1768235055225627dbc36f1346224c1ae836f13460aa44ac8ea984c235aa534c36f134601c403681811126172642c82a912b207447db421381c21184228807100de009400a82130a9615242e4817702d6034c85b866114d23aa419083f107960f241e390c310b223244ac90e3838a432e0458cf6a1871b7c43589b311b625a40e48fb784c2350a534c45108c215243308fb71d6a322c5344fb786420fc41e58fb71d731b7c15789408b93038433d82130a1219e422884610a92152c038806d0b92254c0bd8eb91f6e1b7c15789411f8b1a4c88f4fb7855e24ba75cceb5191629046178200991701b401380150dd60b2c49086610cba08b4146495387360e8c64545c981c219ec109850908a211842a4854b00e201b4013801504de254c0bd85c90736089c75a8eb90dd625c44dd88ef1096275c10780b7185e3a940e488b89d7309bc0138015044e23fc4bf820f2185254e22884610a92152c22c89531d721b2c36f8eb5140621640f388c90ae243ec05b897f0cc21d1a75cc45108c215244a98fb708a211842a48a410d26254c75c4fc1a1ca203a7dbc071216e09bc01380150dd63ae431586931222275c4d98747044e432c7e0899085cf0aec1734eb980e242dc36086610cba3ae441d884510923edc42e4eb984de009c00a82271f8a23ac47388f712060d5c05b82171d713f16137910c9f6f17ac1b4c3570de5084e07084b3097a12e425d821306d23c4e0b88ec587da080a75ac6df0dc2270a65dc91112db19d4369436f80e20af465d436986d23ad43a3807107d642cc7db86e50dbe0dbc484898d036a0d5c4d7436f84de009c00a8747044e01b42a3836f107621cc47588e706ba02cc7898ec504e6374a1b7c26f004e00543a382271f8a432c789836f06ba25b2865c20f228a2642789c07100da3ae4789812f1c053f161378027002a089c441887f041e3f061ab8d589f6f09bc0138015044e23fc42c89a312fe083c1ab8eb9036a02cc2a388929d6b0c2c754ceb513861b84534d14514810da61b4892f055e0c2c2a38202923b095c34189198e921fec406436988c2114403886e505961d1c1b481250a9e42dc48c82af105b29a4059891d06b2345a3a3c2bb06420b8a165ceb505950da674d8547055e24f2109c46108a201c4036821302f6153c85b83690e8e20b475a891914d23aa474dc2af10ed29a6157883c92330abc48c482d80e201b40bd897f10b2224c4d180b306b220b46e981291d351d1e03890b700da05ec03782bb05c60bc417a8321035e3ad442c88931346270c46481d306a629a21b4c07108a21184036817b0a9e42dc037874705760b8c17882f5064206bc1b48eb58dbe1bac8a289d686d301c442c88931346270c464836903a629a60848f048e8f09bc038845108c201b40bd854f216e009c00a82270e8e23fc4bf88591126083c75390f28e8f09bc0138015044e01c485b806d02f61b7c3a38a690d813aa60ea80b3105929a6349899114d23a9e1b78357110520b6038806d1b9e3a5c09a8ea88e8f01c4036817b107621cc47381d506de02cc7544213895201b4013801514b6151c35d8213107623fc43986eb03aa23bc1ca839911ce237c11380b31d4a373c1398ea684270d3418e87471d42084c4bf8859125e224c15b864701660e6416789c30eba074c87c4213863a1a9c0368027002a1b7c3758f09073221dc41e882d1232089c0ea80b31d4a373c7538eab1d6a084c10a846d0bee) (ReplayFast.packedGroup 6 0x154445285331eea3a7c720858d03de3bb40c888da906f01c403681f5072605ea418c0e1056a03dc10981d5004a00540578831122229c4373864113ae20dc190883b019e07d41c9836f07e226cc15782a9079225044b488db06be09840e28f6090770c7c33584f309be27e451685ef01ba1a0c7e080f2906f01c40368025002a033406989910a8607d4279818113f20d341cb85ef10671bcc4a0483181c203dc0ea807100da009400a86e10db2274c4868831131a0334069854303ea13cc0c089f3069a0e5c2f786f3127920c60378025002a0c8441880cf03ea0e4c1b783f1135e0abc15483c9127a259446b808b04c233ea418c90d09e612f406589f3114220b62f78caa8427219c36c886a81ef07540708025002a220c0fe80f7042603344ce80ce842707f4419807100de3c244228597042616142a081b110a620dc05c83ad837e22b2109cf090b2e21140fe883310763dd405c885309e6213c2f786c9069a0e64379883c83fb15140fa910c81ef038418f888303aa009400a821301ee443c1d680af019a033c07983950642137c1f883c903f90eb60ea888301c20c7c10980f7221e01c40378f09075a03cc06c80db21ce20c443743ad83aa220c070831f042603dc887807100de01b4416912f03620f242c281af07e203641a68399212a03d41d688778276049c09f8de4875b21fc43b80b7075a1bca416c31f105a21bc06d81c501e920b605988b501b606f407a40f7837607d40f780f701ea02bc06d8f0910de02cc45a421381c2220c0ea87230df61d7474b85970c8a12a418f8025002a443c0678f090952009400a80cf00e201bc1098585036220b443f90c7116920b62548025002a033c15b80b7059e0d341b782af1d4e20b474d42138952237c15b8213016e21cc168820f1d353a5e44181d522063a5c871910f8a8a4432871c025002a033c4468f0912f202cc8734f0985760e54190866105c53a5e8818f0901c2220c15a81d50a82443418f90e3114a3a5c4ce82131321438e2a090e3221b01c4036910ea1c7267427987290e02203c18f866b21c621fc44586470bde1a0a871c4df09e615043948701101e1c8438287b7063e19ac038806f004a00544ce80cd042625f44ba80dd0bde1a0c31090e309a215540d84f0991060754038806d004a005447b8541212a26740c08f08a207165c0ea50e389be26740fe88b512fa1574268488383aa165c4414e97815e19ac27984df097e440a441c2b503aa038433588831d2e02bc87c84f309be12fc87186e106322444435910393f228b42f780dd01e61ca4380880f0d06190c880d14b14a9438e4eb884b21c623ba87cc07100da009400a80cf01a60e840c050e3863e19ac038806f09e6137c4db89bf0bde037407987210e521c1438087b7101e1a0c31084d10aaa15740d888b89d2f220c038806f14be212c74b88b921af162c0d84a5f80da01c40be86e110d622940e98a5e910701c40378025002a16142a285410362033c44186e110d6229450b90d711b5220e0128015019e01c403781b1110e26ec42590c711710ad60ea88830569431e0de90c6a1af071c863c0b51159425641d8025002a0e6c1ca8f0990e6239c06682129d2f01c4036817d110e06f452fd0ef1ee9237e4bc88df10fd22b6038806f1c6e3ac40c88e9691071a4c33a858b0da11d164128804856b19d40ea82b507961d142c286d6856b07540708883115a243443389d3212a0ad2392d11901e10ad66ef831d1e1219d433580f522121c8439285e50bd61c1437e8a5f149e1d9c3c382b5212e259284ac1bb038e290446b4ddf80de08cc11a896513c70f5414e48ad83aa0384373864111de22b418e866b0d06203437f87490cea247412c8233046e435c84a89ca915b22b4477491d863a19ac48e488383aa038433582a311061b9c32088ef12960c7411a88ad123924563fd8748915b17bc25089b6910719ac48688671e12274c4b2831d03ba03d439087250e0a1bf43b38787056b01c41da823507be0bb41a682b50572418c4d7474583aa0abc3a288830552245403785971482438c456488383aa220c3a282a912ca165c52088b1038a352c3568d50910703843a2888303a9237e05a8f749107165c1e5884900e201b44f18a4111060604036807113c6220c0be80af0726440c27984df03fa377c47588df1151377e18f823501e61c9c37f874904ae093c2f7820f12e92906038806f0ace06c24f1c06d03a201dc66d4883910621bc46fc261038a350a424c07110830af434f834a8e8b0abc1e581d501c2219c15488410b2e20f441d823500e201b43a2884506420fc41be8393109220cc13080770fb337bc708812d1bbd1d16320883b063a20f415b820f06e20b34362c75d0df61d1412743ad8bde2234279888a842702cc7ba41fd81ba036c46241d581c2084c1d681d5125e07f4157830a83fb24bc0fe885911fe009c01280150d261b1435f8ea112a619744bf8893019a08b451780b3042a37420feca3b14821f6475a41d5875a084c07086e503fa237c0ea8eb891bf243446f87d987321b220eac1fd0796038437283ad042619ac038831d13c624f443382a912ca08d478487d903aa1c84382876705da0eec4d782bd06fe0d0a0eac07100da03d407981bb03aa02bc0be88a08fb301c415a82b705721f644d7839106853c2606e80db1452)) (q (ReplayFast.packedGroup 6 0x40c070846108b2114401380151e1207c40f5840f07060e641138767049643dc25184fb0872152c1d6914b21b237443c986df12fe02e45014793932202e450b4767836a040c07b80e108b211447db883721ed103e07b81f1036a040c23084510f261b221d6c07111fe23dc47388a9081e23aa185c54b0d91084e0a58de4836b040c0708a3b01ee0c2c1e581b503d619d4230845908a220ea0dac0f7075a038408181b504261d9c1858a3b079619d4230845908a201c403781af10771b5c2b6883789de128a3b3c0fd01f6076a109c8930dca22820edc2131ee906d61d680e102060c2c51d83cb0cea03dc484845100e201b4014801503e206040be834d07260e5c06281db0da606d420984ef10c11b4e33a862b0da50eb60708103061628ec1e580f706561184228854f0a9212e425d81f114b60fc2081c0f701c201c4036810303e60eb4899472987a221221d6c07103e601bc2c581b109d6140427b80af01860eb4322864712f10eb61d6801508a200a4209866b00e21ca447b88f311f6239c45484a501be1d9437d87b9100e41a42698683086234c40c58d468ecb0adc038806d0eba1ec416784af069a14940c04729875a116400e8029085219ac39488b512f225d44be80df0bde12943418805100e1c1437d87b70f6241a426984b10aba10742018991130e260c2ce905f056a2512394c459003a00a4214866b056e1ca43b2834d059e1d6c3ae87050df61d9c40386830bde17ac84989df117a279c33b914101be446c11982ed0782253a3b2c2b70cd601c403681810a4a1d94168875d0ec61bec38088070f661a0c25785ef094a277a3b2c66b00da08341078765094a12bc3d886fb100e1a0c2f7828d12491d96036828d12591ca615b866b00da276c2f78683100e1bec3ae82cf05a20d34106820f051a24a2381c7030ec90eb618e831311cd075615b82ce820703dc275850109ee0384335810310e622344458891063a19142f78683100a1c143db81d50aaa1634834884501be21ba0eac83d03aa03dc27b8103111a13ac44884a501c21914439831d0cd6140444585ef0d06201438287b7075a0404429883b11421ca420e86d91136229433b914e875b13ac44884f7111a20dc1d6483d81c2040c439831d01ee13dc44686450cd6140444585ef0d06201438287b709d62244082832b10a61ca241bc0d901fa038c834886f106e22b21d6c10721f607b4437410383aa03dc08181011079040e07b84eb0a0213dc0708103075a213c2c5859110f600542288029082606fc4168867229621fc370855d11de26dc2f78f9690ff24444fc895714a921ee4df86e1105a28b2427c0e10b16213a433ca170dc226ea427c07100de06c445c86e111b620b633a884e8d57206c40343ad83aa03dc275850109ee0384335807100de1aac7ba85250b0a06c4416831d075a230445e86450bde1a0c403881b118a12943d884ae906f01c4037818f031638d2416c07100de3dd42c281b1075a22a2355c103004a005407b84f701aa0e542c886c88207075407b84eb08b200740148501085213dc070846108a2009400a85511eea03ec08180d5057620b450986e70db226ec3558a16905b038407b84f7106e0c7427585010cd6191441688670dce14cc4db887b137d219e322831d0cd627cc51489d30bde1b84341887f100a29046ef870511ae1d9c06f81c1076e30ec176482d81c203dc27b8f75106e13ac280886710fe1b6441689f290ff191418e866b14e227e4516853310f717bc2528683095e201c43bc81b0f61219e07b80fb02060aec014850109d6116400e84290d5719d41e5830907960aa433a8027003a1aac123483791ee243437386d90a6623bc48882a91482238c45481bf1f2507560ea883710e5075607b84eb0a0213dc070866b063a075441b888d1116224432285ef0d06201438287b70b2e214e252866b1076107444d8677108a21bc06f90690aaa1574452884f8d261b42422c07100de06c40718567035e22941e486e1110d20ee038806f09a6133c06f8555036221ba41bc8370b22084a41bc59300e201b44188ce702663362418c149025e34d20eac0f70a0213dc070846108a215440ea81f70e5220c450989f313a619142f786e114e2377c48e483180e201b437389bb0a6634d40978ce68e532284373888683ab11442308551002a00a420981d50dce1904109888711160aa42f7887b056b08d448e4213815e01c403690ef00e201b443b41d588a211842a8807100da284c4508877015e01c488984ab02663c1a07bc0e103aa0ad407b8213063e20c439486e10db2274c4868837114220ec27984df13e628a42f780dd107a02cc422898d01ea0c84333872705ca1bfc106874904b120f6038806d21ce343c66b8593026e347241dc837114211842288a130aa202d47ba858d03de43ec46b4837921a01c4037806d004e00540fa817d02f620dc2c28543072e26340d88a13127a089c05b88d7041e22b474c81891c711ca6109831f0cd601c4036891114e21b9c32089d7107a13cc26f883b13f228b42f780dd0d06203c380872901ea06ec42288a50a8605f2422c07100da43aa41eca17107a02dc05a8991106e229241ec91100e201bc0368027002a20f40fa817d02f620dc2c28397132206c4113894111b6083c4568e39031e3afa41eca1714e21184228807100de) (ReplayFast.packedGroup 6 0x1b8440488050e0a1f743b385d111b607b486b4833826e34a22e8c42f08b2007401484290cd60054228841300de1a4c11d90670e9222c4462874511a21afc20e82390cba17442cc88cc8ecf1edc2178459003a00a4214866b0ece223444888a506161d2420e889a901319ac00a8451005210bc20988090d261d243a286830c7e1afa3a2d14b0e892026335801508a200a42178413142e191434185e922011d9e00a8451005210bc209807100da1d9c50b914b14aa1e4e2f4840320463ccc09b8e1e8ecf009400a86930d7e198406a859703b51d2633a90988dff03dc2cb86fe8e8b178c2f48a468dff03dc26f8459003a00a427984290a8213dc32f80e1065e1bfc41682b1054e0ab435f86310d324264038806f03621d1443d874913ae236c43589f9128226cc4b48a65038e09842f18f688e9301bc37088b9129615740458d048e8b01c403781b114da234c4318a250aba07146a646ff8b1603da379c9210dc224e22ebc23d0bad1a1e3c283de89cb009400a8101019d129e1f882ff020d0da67558dd502523a72185c0df094a134a167c30d141e01c40368a250a161294167875d0ec61bec38087850f660f7c25684b1037604fc057817d11390b3e186807100da41641678939017222740f983a30301070e86a81d4838319cc88b40f781c20ac40708369094e01bc197830b04761ca4272874905fa0f5c0e081c30d0e0ae4349834d08c21164228882d0ada0ab41d2895301ee197435f854702ee20dc3a2884b1386252c45c81c90dfd070e33a846108b2176441684d70ad907061d08ea10de607fc03881c11386252c45c82610386042478141c180e21bac4648959038237d23a4c0e1065e14241854687865e0c2c39484e505721a4c343834d02e2254c20780f68e8b01bc375897f140621644648959016e071c0458e3681ef1d1437589c712e203dc4e5474592fe28bc51980f78c8e085c2ee80f68de7224c3758886894f038419781b506161ca427284a70de6234a253c0e1065e28dc0da89cf039e129c037830b047625843a282ad127112ce259863c8e8b01bc37fc2610116394a253c0e1065e06d41b484a7074207fc379c30b185e4372253c0e1065e06d4037830b047625841b48989094e07fc1eb88490d0f0ab41d244a7939e0c340dd83b506161a4c1a6817107460e3c49c84e507be1e0c3c287050df61dc43ae906b0c3a4164525840f8cba1afa07bc0f7053b19ac18984a684770f5411d829c86d3103c42b840f0cc245141b444e59356265437589a2881f0384207832f8ce60cbc88b440f80e242dc0708027002a0da434982b1054e0ab41d6822f09ca1a1c37589a312fe28bc497840f12b11a1e00a8027045e26544b8894b138e2484130821706ae3e8a272c015004e08bc4d5898912c2273c5258939081f09841a782171f450eb632e86c086d30384158830b875a4272165c5470d91092e339832f0d0d06d615880e0820719cc34340f792fe1bac4b840e180e2038433580f7020606d4125830b0dd6103c1b483ad11de1a4c18e84e5216e265437989710c8e1a0c40386fb0eba1d1437f865f05951d1632386eb00e242dc4ca82b911de0c74036817b015e322c10782d08dff26ec4b8846108a2009400a88870a9603541ac852d01723b4a379c46108a20aec330832505c61b0c06180c90a9513960da80e102060da41d686930cea0c2c37588ef081e092c07b846108b211440368029004e007400a86f312e20aec330832507423a841cf888714d2152c25984bd09ca13ec31e82e5137e10a44db822b0b3a272c20e8ee91f1604ec71246f3869a191c379892105460ad44a54369881e038418586df049606d4353810301ee11842288ebd06d23c244ce83950186152c86143698dbe24441b48991069a0e64419461f8cd619148348683086b1d143db440f81c20c2c37586df049606d408180f708c21164038806f081e3af448885ef0bca17ac4fc8a6514aa13bc33b859d0cba15ac51685bf036210d446d911b0ab225a40e6808b1cb50da603890b706d1103e1d688ef0d263d921b4c6df004e005419583f107960f1c488899113663ae44b482af06ae083c13082271f450c2e0da810301c2009c00a88ff081e0c2c1b485e50bd628cc517859d0cba170415782268617040c07b81b5081e11842288f09133a0e54061830a86d323fc4bf861f06de0abc4d18369125d187e1a683990de624ba207c0e1020623fc18e81b501ee19ac1d689c30cea1a4c3b38845081e1a0c404880d0dfa1bfc3c3874904a2187c4bf8fc5042a24bc51782a30cba2564360834d0746224c0eb83b507bd187e106846108a21984192883b018603242a586be881f0c74335861f0c7e190c3228647145e280c4bf84e509f60aec19280c910761afc10684b304a218f43a1859d0e0a28cc88387dd0ba1092e0da810301c2092c1d6840f11fe1e4c41e484f85da41e43a1483d8d2620f4422c6750bca17ac5198cbb145d20f63b3891c907719841724793881e040c07080f708b211443228ec114051d9e0378233046a278c4ac440f836a0384081824b075a03dc22c84510dd620dc4df869311de3d9418e840e884b3184184440f820219ac22c8451094613ec4dd86450d06201438287b7081e221c0f288b90ab2037c834440f88c21144092852d0a9643821d6ceb50849092e07b8101036a)))) (q (q (q (ReplayFast.packedGroup 6 0x55403e844f023d1d9603687648baf19dc2eb457387f215ca4b4c6772235259633b914092c319d4854495980e242e24abc677212d0476038811c824301c4090412380e2048a216c3fb0859109e1fd8426812b01bc04a409d80de0272368c6750da10d2e15e834a86930af41a4411f80e2047a040c06d0101020e036808280f701b403d441387f2104a36bc6750dad0b8e15d82e292a719dc82e45db8cee176a2e9c6770ba5253e3289058929719dc82d45d58cee17522ecc6770bb110a61fd842888230fe4208441987f2106220bc3f9082d10561fc8414812f01bc04b480980de41b203fc06d00fd01f6036807c89bb19e426e44c387f2130a319c633101125161fc9060928312a42a547f58c3215843f987cf8fea1f3a1c3c065025e02ac1c38078927b0c2407f82d70199130e024847b098616f420c492f8b26212247bc51b11ed212623d8848925b112c22a854a92530a6418447f78fa21fda492c0650bee09ec3b849218d9a1862488c045045520de036847f106d24362048909a14e182a47fc47b00da42b23b4c3f908f612e4024841284631acc29d422985da189c83e8768803308c400c822891f7068c18448f78a3218f2479c7b70c1d23be3a887348edf0bb43c6876e8e5f205439748eb8056034a473c3f908ea104a446c06f0a42069c44648e391c637c46f0812d1c2d238e471812902863c9a471cf73026e3c12384c8150e11237e65b8cb90611236e1fc80490829235e80386ad201d20ee038883a91a70af483148d1938a276436f89d08f8b1f143fa8794918b145c2a5488d911a047a460c8c11c4e04e46f348c1826a053479f48bd8d66183243dcef9095640b23a5c87b0e9522e6431854e868f0af41e78346916b22d40a0812b028a379245ac8b5029a04e46ee48b59bee04d478548b183be29f436f8a7a915b15fc29d48a9857a0d1a452c3351ed5228635786b31d150d1615e834491371abc3598f949127161442247ff8ffe189a448c0210455223600f80968e771f5c39d488b80da428a443c02308c9220e21784a290ff13842b5472d8e5a21ee409878e8f77202c3dd487389c215b237fc5170dfd026e037809a8f63288c3d8486f88ee1654251486b805a1192433c47b215d218e34c834490c30ffc31e4379866a0de242cc5790a75214e2448d9c909742443f0477d8fea1df2388c7810e21212625c854a908b12f42a547c3902a1f0a41ec071015a42e241dc0ad0a42047a41bc16f00f9208e33c86750ad5202617c863b0ba91fa633a89988be317c420447338fea1cca3f1c28505651f7630687b78ece1f1a160c2c1057e00c23d6d0710c191e4e3e887e90c191e460cd819d06111dc6239803300f241c430547678fa21fa23b2c47d010515ce02484168adf15cc22a856e8ebf115c22f856c8ebb19d41e8911c8dab19d436a4749871a1a6436047458576030c19282e28e0b01c41a1c2bd06851c0608082028dff16242a746fd8f5a11221a1c3cf06851bee25485488de720543f1433d8572042419e46ab85720cf233ec07100de174617a82f1035d172641288228aeb14540c88114899f20543c84387822a41d438342cf8e221e043cc423d90161d7a0edc0b703a905f6412877081ef05f407b80e10b1612840ed82b1136d076e19789ef0dc220b44fc417d81ee164437f801508a200a4217841301c20cbc07b807100da452c0ed8a0f1496100c15889cf0b2e05f444e81d71efa37cc09b8f0682fb283c327807100da06040be834d07420e3c87c8989135613ac15b83b3059d07f609b8e9c83b7038437f801508a200a42178413229603dc0ed867d0632165c158801508a200a421784131376271c201806f00da3e0470f809f1d09076e07082b101ee07f427586ff00e201b41c390f903b605f4443823d14bd0e1e2cb80f6847b158c41641fd885e1bfc070832f01ee142c11e81bb03fa0e1c2ba82b1099d15d62178459003a00a42148025002a1b2c3498809100a172438280d50f6e076c44688531121133e26788870dc22292267c1bf03ae22e21c3c0f703761aaa0fec0e101ee1bfc197842f0a1608f40dd8459003a00a4214807100de01b40fe818102fa0d341d083a3071e02bc07d83870ba2419c0d7886707620f4c3228575145a129426745758dc21bcc4b889951296075434882610ebe0cec37e8774899f1914036807102fa02bc0c083a1101215d44c84387837610bc22c801d005210a41c381cb01be01b4038817d015e06041d0866b137625c432284a50eca1bec3dc880720d215744044387839626fa11ec42f08b2007401484290dfe0384197850b01ee01c4036823d03fa07cc0c0817d069a0e8405786ab0ba2133c4df89ff12fa1b8432281d5070e20222e8c42f08b2007401484290ba22312355c07100de435a2e8c06d00e205f40578181074222e446088b50dc2191425288090aeb1aac3b244cf885e116400e802908520054228841308c2061c06f84cf1a9a15d4365874910121d14403861f0df625e43ae864703a9133e038806f21fd08f607082b1085e116400e802908521bfc070832f0a1619ac00a8451082603dc2e889bf110e26ec322823d0e8a272c341841d101e1c043de84a500e201bc18584cf117215540f681b0847b01c40368677047a45043c989c68ba310bc22c801d005210a437f80e1065e142c07b807100de) (ReplayFast.packedGroup 6 0x11406650d98b6216cc65250d780b61bda86ac1370a260452867c4cf13bd154e289853a8a9b153422785529f6f11e403e41638a3a058c03e854f002e04847db811ea18f124c25150c38d9a158285cc17905120202857c01700f91eb623987ad00f1218e43180bd06b614f2856c6b30a79039e28980e6a1531f1429e47c98e6e1f22851c70700f142762498195012d0b5616a80cca13717dc13646018c02102a84cd0cf05a1425e42b8226a12b190c33f424384861752849c5ef12391a5e06e831101e21c8439190c9226a134431081d4847f00c4160823f06111a5634a869708c9103620685bea10b004c010822ea0ff11fc0b7854aa0fb1a4c35f50798c8e1a0a836c6910d5541ae32585330d6d41a60fa839307e127be02d89eea0c71a2c36750618c960c5c1b381da97ff0f542844bf9876e0f8a5fbc3a10e892d0606d8b3f816e03c21a3c11b068d2cf65fb8b41167e177459e4bf797f217ac2f28bf697f32ffc2f08bf8a0bb1b9c18c868121e60f8a82dc6930da9216628888589ecb0fdc7b25059850e020a82bc54b0aa6143c353876b0ff71f84306475f80821fea22bc4570ebe403e2b583d712d93f0648a87609f6f0f3c3c64f97833e0802264c1590a3a152a25bc4c9096d3e5628e812081fb041407e83088a6b112484385349033054c0cc8818944714845114f9385023f6a7c5c499033e025a7bac28f01351d063a087ea9ecb20942fa8e9a8433081c10c49cb8156272a79fc27b1ad53be670c827b1fb11d2e01e874b1df124361fa890c9e0714840db4ef988d6421241dc1a7107522c6458876c91531a644544e9780d217dc37e87370ea63a5a760d07f0431283e2428a0e835706ac04b4e979d2e045275cc7670ed93ad624c80969d4f00f42db840a9d4317dc3b54e9b8f3e1e9274cc03f02b601f2449c51702ea224a37dc6a70df53a5e00582689d1711fc0b1807c9c6b1ab42bf853e921b16c44864e2789ae17542164e2588d6101a6fac7a70f8129a60558a689bcf1a7c1e8896c93bf00ec4ef4ddf80be17542134dd1a10e1122398c79f0e6132ee021847d0ff532de2c2854899571c4403c4c8b8bea182a617c4890ed524a604b8929013129f619282e294f706ac0d6830892530f4c49449c38af6270a538c15f015a0482536c21d006129a60c58515022923ee2fc8268904b121441241a5834a23ea532c0ad1032154409081a50f19297e25284d1095e21dc3dc4a5b87a21a7c1a24a4194361d0c12b481582be205251dc05f061128de05580ba946715e429a438783220e1a516c4bd01a1107e24285cf083d28a606680cf0cce0b82512c66505cd288e0cc811e942f02ac0978574942709cc4bcc5f9040e25e2507c5f90f45280e2f48aa293ff1e8c3e64421890a1082488c02b0455035e48882e281a3035c00b80d093f3016c24b881301320a643c883ef020a080a4bec19512f927ce1e6878c936f04bc4db49df88d2277a4f7c4970131278e21885b50811277e255840693b716742ea49d78f22025c04d805705360c224e9c09700ae0c224e7c7330891272e28a86fd0e6e04524e1c5110a6d10862da84310812173c3c7879b084126be4d780e6937f0104143807a937716dc103860f109609a24c8c03b13211bd63b386f481cf02ac099811481cb03940738030936f02ac08a471581221c5413449b382de11fc04046018bfa14f22ffc4ab007611bc30085ff0a7a1f1448349af8e5a241a4d1c20704d126763c785130ed5266633185c0932b135c213401180221bf24c3c98704d1264630590a7120d263614882070b6e09a44c4c84b0c15261e3a986fc92ff11f4021807c92fb054c40c4979852209a24bac4550d46026c14d8344904f144c08b44b7896e18f23bcc779104d24f60a4803300f116f62dd85bd0c79241e255840a9173011449e48b18fee185a439d0750a2621cc08a488da0ea144c08c8873801a1daa431c51301560462412c5cf0841206e3fb87a0903302b408f44c588f6011c262841881ff14541c340f981f203fc1844815815a033a28cc5190a3616ec31e4813892e016c04b480b857a22e2401c49910e517c61fa85f09003078c458477180ca1dc21c3c033070d0a76323829c861719c4185457580d215d23ffc12f21d91bde24a86f68ff701b484d47ed920e424a133c06b04cd09b6035826c880f0fd4203426b80d609aa205c3f5081510161fa840488130fd420444d18ce213423edc67120d11a0633586808d0719ac34144d38ce2134a367c66d0d9d108e1fb8422822701a4089411980d2046208bc069022d107e1fb841e88430fdc210411580d20452166c2b705990b4615b82d08123019c04847d78766415a03cc06500f11e3615e88628f03126444647798f1a1de2395c78d0e551be640586f880231e0400847538f021d4a3a0c7810e811cde3c087368e2f1e0438b47a3902a1e8a3dec7d70f791ece3eb87b28e731f5c39c471d8fae1c723e8c7fb0fb51c6e3fd871a8f97206c3ff47ab903620623b9c81b0ee51d5641287548eff1f443bf46f190061bc23cfc8030f3d1dae409876a8ddf204c37747a990261fb23d3c8130f95189e400862688931ea422447a58f4e11223d1c7a508911db63d584488ed71e8c22442ed8eda0bb237cc76b05d9004637c80108deb1bd400846f18de20042377c6ef00212436235890c92e3)) (q (ReplayFast.packedGroup 6 0x199c0648a7c81ef0dc410b82cc81c3180c347835f0d6902c625e82e2809b432440b4025802a007422c8025009a038407b8a4f0162295436e86d90db6271c5258a2f054a0ca442b850309fe13d4274895d1306040c42e89e7140e034c50f84290c5a02dc2eb8a470c2643a2058c04d01c20ac439480b1009a03dc52780e1138e1b9c5258857055a0e9a058c04d01ee293c070806f0162269c1278a55036a271c3738a4b0476215c4ae82ad1f2506d60da804c849f013407b8a4f01c21b7415889c6816303dc527872906de295436e89c680c7036c18b8c9717f101368c68933052e4634499804d050a018c6bd806f1d020a4480e4063a31a24cc026828500e2463c10f890300c6269c85b826521660d243828a4f138e0bc41d8862b119a0db418a82e3112e02bc061885d01b6071c39240639af60cd40388d3e809b35ec8c6893300e201341a68063138e460c4c180b1134e0cd469f40b180e245c2031d18d055e24ca026d18d1266013415789c6809b01341d983b9231101368c6893300da01344c18063112e0e74146406380c601344c18d7b231a24cc230845100da049405887870f0a282c3d5824f1c3604a409b812f1ef2405c76c85931089093e1cf8385149e269c19c8109119a41ac5038667049e1884525832709fa138c172885d143e02bc18b85c8849f06ec0e9867d0c2102c60eb83e480c701344c1918d126601c4036806f1e5a37b4727839f070a293c4d3868f0d561dcc04f878507c901361ec8d7b231a24cc417807100da018c03782b7061a0f843c38783047a05f41278c9b1e5a3c6c6f68e4f006a081c0268f510bee11cc16488970de2293c30790b70fc2269c37786ab016218740ea46f185861a9c32683a903aa0ccc05886f085930e2c1d189a722f6293a127c30d07c21e143d5878721e208f415b8d7b231a24cc417806d00c601bc1278e1b1b963204705804d1c660b2444b838b0746269c52783390c9a1adc0ea846f015600e437a42c9824a0b240ea8a3b017202cc5258a0709fa2172164c2c300da005401286470ca60b245258a071bb6418e27e80cc849f0c341f08787141608f41278129025e075432386531496281c27e84e310ba287c2e4c0dd01e1093e8c68933055a0c341f087850f561e0c3aa85c90f0e44a411e918d1266093c14bc2a312b9093e48188971af64634499806d046a093c14b82912322418c52783a30519418e32690630d6a29543478729134d46462fb892523161eb214bc8971af64634499806f1d020a5c1d185f91d2a293c3b8918a849f00d4127518f804e00544c1822d23060aac4e3518da31a35ea879c64721e546366e0806d04f633c28c1c34f23051846308885ca31719340ea5189934e1ca452a51878c8e0b328c2c3210cc20b828c1c367134e42dc5274f93930601b40138015126608bc13083571f463e4c706518182fa1aaa8bfcd29066a350a8bece531caa0cd472346f58bee081c37a860aa2f71a3c355517987aa1b5a89bc3df226e0b32879d0f3147542de038838d216d41763d588068c43190482e44d18c421342027c3230cca088c172404d809a013c37c517787920fc2392c72507cd45d619382e2a2e70c9c32d82e0a2e342cc1a482f10c560b828b7c66701961d1a839c6350b7d09961be836e84c709d42fc8291137500461318265002125c613d847300f1112e0ca815512e201f400f844b012d15d60c8857520e6121a35ec6bd0c7945b628b84910b0e15c28b5c04122d5059e23c816685170104145807ea2af144c19a91570016099a8b5c28b0105202e4058120a1af0fec86b51698b2e128a8b3c58f0945459619282de932b12544ca516380a22092446c069066a17e4446500b88ba00c2378c6f10e9e09b2710cfe31c4209dc805516186620702448c0131121457e30b915d8ea61fe28adc59d0ba5447e247911e929703b42bb8200888b133430a85cb084d110e24790f709ae162c22784270ada15ac4a583d70c6a25b2006c443001a11148ab83350e6a45663a8826ca2af0cd409c8118a2ab0b6411351538bf2445a3fac0970132061c14787f4a29f1acc2fa87aca29b0c6c127476f85720ef43b7486b80e2148c1a0886a91b711d446d473380d217dc13c833508921db439987510232002c84d514988f21d7a87bc58b21ed08c60a2857b0a2211bc1184267a0ea424408b8267030e3dd28a3c48f0b22447a4a0c1251281450e2c384a2a28329343728a30a2671e5c3b38606a25f41ec830512d832a204a209c4750866104a892c44f0945447e21b84a2a23b067c4094b3f86222cfa88dc0df0fb528ee189868080bb017451d511988fa104a88bc6cd0c29445640886828833010c20c48eb808a23ac117511384a2443e48c8682a21b17a43415107894a12ba881cfc105a144062f5891c8453166411450fb80b6125c214432b86560fc2435c86b024143e63f4856aa1ef124425144a78656129a23dc47b082103460bb80d0a1df191434050ed8a82197c35f4e8f8ace3a1e1eb86d69cd73a1c7328e6b0b6239b2743ce870b6a16dc7474e879d0e16cc74250eb8cd60c7c06d86f8a1cf012420c4e31850638c27d4c28104f63e8a718c27704fa3ea252fc55914bd18460648e308c13061c0ff443d8c1210f430850e380a23392718c66705c9381e70385b71c6143863818626890f01442438090a1bb) (ReplayFast.packedGroup 6 0x36a27d1c03708da3e8c8fd91f90812480c3cb876723f9480e01b846d08121e5c3b39183087a1abc6c45201811615828ffc5f7121147ee01b846d1f4647e420487970ece47ec8fecdbd239a370a8fdc03708da10243cb876702d20fb48c1860b087a17dc3568101040616547fa51f98b6e47de2d88d629f470a0413d82831f4610042e183ed02d247d403b870102d2128456a51f58b620a046b145ff8bfe181a8d4c5f50c0d415e01b846d00ca0fd42fa860d0f5a1f9409290a52352415a8f9c5f523dd47b68f68908a3e316dc8ca9082a3df1abc0a387aca3db17dc67d4e33850a38ca8f5c6af026a1eb28f4c6a70f5947968f28202a3cf017437b51e581c607fa8f1d0991a71478614091df84f6355a8eecd790bea4742243c187090d182609286089c4f053471351db89ae12542b651d98b6e183a4c8c12503fd180601b814909562644300893c896712ec25951d7828622b2300c4470e1a421c38590a508d61802456c6ad11590b3e01b85490a9e12a409282ce90a710dc6d485f508ee16442a489030a1e468c429876aa0a714740b2854ea087410c2189052a3a7474c6d151d59a4a12ac6d650dd85b243728e9c4311b7529960af851d14c940e681c91bd1e7147466b991bd1a59240e23b8902a39f04bc8de90a2a39b17d484748618b622182753c46d006e16c4753486188da00dc2188860a15b12ac28890aca397164c25e854c8f1b0f141c1878ca39305ac2a651b3820212f48d951c78292471635687aca3870ffc1058030a38319742e351bf86420c224d7c513135d20be0348515105d112e8de878e802f005c22551bd8912426245cc16b117122c62fa88b08f9346ec3e480e690bb1edc21e40178026005c0ca815510b946ee28984ab026614da8dcc6790cea15ba8dbc6a7095215328dac5150f461fba750c06b1d4146ce0b580cea36306d417191af8cc215328d6c5151ec946ae2358409214e183a8d4c4a91c49469e2fa8450a34b429471251a38bea12143b551a18bea12143d140d1897a03428cfc6a10691202e0958335101530be0358c2ea33b17d4306519b81aa00ac11751998a2a1cca3a5c74b2309465e1ce822ca32b1e5c3b3843c939701a44e5467d8b6e19f27aec5b70b623d728c9c5b72305464615d82bf04590c8e2cf846485bf087c191839d05bd463e0b9807aa31b0aec15f862f0c7616fc116518982ba04828c3c79b104946162fb8275134520f60d2883ca30717d448451718a2604e439940d185b20342216c497085941ae24c81a720d6048a8b7c7410c1d1df63be87e70879459e52d8570a2ab1c143e08230a2231d9c30747dd84621acc3ee49c3827e270a86ec0ad02ba43724e1c4ab1385426603490989e170a3c4f74a718a3a29c23ffc7ff222204ec0a48f0aa2231ffc8888e9e94db08945364911802e24428a9c2bb057e08ba16bc25d05ae0062796cd730e5234b20c2c1851e5a0602844c46d006e04dc8a9908900f106ae02b81aaa2a7144c09b853aa2330fb41d749d7808a275c00c9085045e096c12e9119057e274a4ebc2bb05ae275c181914f80b224a28a3c29b0135446e02d8813033624a2216c6770cf2016c21642cf80f20b3c20351198536067404a510d8a26144469b472d93be1cb407350e993be0b3c49e4f8f9f1e052475948fb840e23ea85ccda721ae366a85bc1431385426628a876aa0f3006484282a7013130be28885f9185d3de612e8f78901714540c581168347025c0d18928832f14740568197101541b624c81a7012d25660ac819512b241ae00f8096a0d3059428e85910a9d405e056815d202d40760569017808a0b6406a4fa98932067c04d4f93803600bc1134f7985a60062796c0ad02453b6633282e093a71e444e94ec1864245da490c48912413a9e21884089d03038c4944e3385b2006233ec03d0cf9223609c888c9c4f0a0c8a74e1b862242624d7c03b135d26ee13a89ba932311bc4c8487380d221ca11dc6530475018e0e3806284c711ac1314e0b8912454a1c3c515070d2d061888b40941f01ac5074421807a10826e5c4951c4d17fe22385fe81ef192407b400d801e003265bc6432219326e1418fa8992f0c8483449e3807a278a483c03b120d0a7615b829c87630f241d84c818626461a5fcc47f21712fde23c808094d311ac7534a55862641e2527c3bf20d9224e23f8892927b11c449e490988d624242044a4b872645ba523c395230928ee0219118883311f420c4a378cc22fda517c6570495287e2fc826c81af035c00c4a07886220924f9c51d0a9d279e3f0860e938f15e486149a78cca16fa37bc3fb0ded065e0cb83eb03fd0b5607c82d4930716242a5495d808a45523b2c0430ec920f60af883c926711dc2c890c69207145c65b48e38a3a05942a848cd833214840ab811e916b11dc8a348978b9e185a430c5cf0be1217608f8455012d211639e874e905f12244584819818200c23d5c7fd102e1ada3c1c3fd10c11de623c807f054627ba394c12714d11c960938a368e0b0fdc28884830ed51bc621c89448d9f169c20846b58a42206233ecec10811188602184b92231184626b850688a3144461743e58922459a1d8c1eb06550e161c689f286df0efc348833b0ef21b3a19cc0ad02390b2634786b6852f19440ea40e18c920382132c8b511c5093e2ac911a847702e42969106836b))) (q (q (ReplayFast.packedGroup 6 0x1e435781251d22202404d801f0026016402b819d196632c47ee830905aa3c82748c6af1fba0fb41518f009c8b00dc8fc91829c4b1454399c1350e65303e357919c8e033ea414d858d033e46e47c5805909321c024a0c31d22251f8e7c5819f0b1a12647d48013004201648dc829b044e0aec380c0fd13a60fbc7cb45298d5a00dc236806507ea17d48ce87ad0fc21f943b590a50a52389237dc03708da102485391a88c0316dc8d5444389263e2c0cf858f1f5206ac009802100b2224414d9191045a0c241508325040108161f687e2820b0414221803708da01941fa82050df61c042d886011b86343469385f51c4e473424681011b161f843b590dd20291c060828dbc8df704146e18597040a110c0828acf0c0200dc23683f50bea389c3058d8b0fd639141f6871100f2049409b853303fe1c0475181990df508160828443040a36bc4a085b11b792506217859708ee22d4437904308aa17d423689410c152b3e2db85b11f9d1bee2fa80650f5a18340a487e108a23bda082c443040a00dc23681050df6303c3568e910b6210c421e87e50fd61d9c8528711081601e42548529024a053409b8acf1a7a475480e8d88959f165c217846d00ca0fd42fa876d090212342518acf19ea3404227819923b53a4660786ad040a110c01b8dbb0bea0e1c8e387ad1b6204dc7e64c5787da1c02607c6fb040a10bc221803708da0fd46d485b10862340c6d68d9b0bea47343f087e50fd61ea48528711081601e4254812518ae369c49082911ae11bee102842f0b2e110c23b88b510de115437d85b1128247348e946fb840a10bc437845508ee0f9422186fb0d4e1abc76b81711b091bee2368dbb1a0e36c42fa919d0fc21ea449082911ae904161028597088600dc23684010b861bec3568e910c0210f43f58e450e2201e4092852d171e304415682af1696080c38081051a4217bc0e08c0e9d2311b42018e7f1c8a46724c6c5b70c151bee102842f0886165c37d846d1a0636b42fa898d1ae1315e2cb848f0946113c62b8dad132a1bdc26b91db048a141c2b581eb033206843f490048df700dc236847710de1154748812502e201e4749870f0e1617d43b390a51cfe102c37d843c8d0f44d43434fcd9a421ad469c4941806e11b43f287eb214a1c44205894100f13a4e01b846d00f21c3c3b387ad211e182c35785b71f5d3a4622a859508da3b5c49686a70952391421e919d1cff16dc2d88fcc9c8b00dc23687e5214a29a48fb840a931b36b44c68d5e959f342c68283871a05285e245876a870f12241c349f38d5a46724e7c8570459110e1028fa3086209ec13791e1085e35e467d8d7b1ade123445a8d71070e35cc37b89950886017c4ed8890889311244ced0870a791d3e0328515139e285a1c3c6ad0bea11b403283f50af2144422885350fc2100c8d44205806e11b410291950e9e0e1c2d884090f2e1e643b38711239a27cc03c43878e9e46541028037133a36f47228037070e406c5678ffe870f43a401b846d0bea12348f790130b2a11dc82b86a7059e145c28e9019070e3ca2722c0371df63b5424686af1c4e39e47774acf8bee47ba4cece931c8a3a448f98e7e8e9f46543a7803708da16c420487990e2201e409287970ece47345678285040a34948748dad133a10f23a7d195040a1d3c0b891a48e9f465456782851a0e081469090e91b52165423b874f1b761a9c2469056a34b34848748da8a32b09ec1418d6b040a00dc2368fa30b6210243cb8767232a05c42ff5195840a3e8c01b846d0b6210243cb876704f609bc8ca85ff8b6209ec6bd8d150bfe35c28cac74f0d4e46a46bc50158a2634fa802cc5b1a6a0c248de91e50b1e369a4cec6a70e9d1e964ce89de884b318c21245ff88da1ab40a485fe8e9f0fb42ca81ff08ee0eac82983cf0b2a11dc8f281ff0dfe06e22fec0ed017d0816567803708da40143a782050b6210243cb8767239a370c01b846d040a16c420487990e2201e409287970ece4734305843d0bee1a9c3578fdd050a0b6488c4205840a17f49018dbc8bfb08146de803708da01941fa90150d4e17f435786ad2036404c246816b0b2a3b5c8e4850f095246943d250159b7600dc2fa848d0f5a47ec73cc59508ee415a102c037050a05a416c91190d4e0fb41d28333040a35d23a7d005006e11b43a78d070b6210243cb8767202a39e42fb890ca02b182c21e85f70d5e39ba380c5970e011d3e8028acf006e11b41f6828502d20b6488c83a50d4e0ccc1028e770b6246542044205808a17dc8d585a7045e00ac10280d504da12a48d2874ea00b09ec1418d6b159e3e8c23685b104de0b640b491190d4e00dc20487970ece46a413d8d789f4709ec6ba4ed78b2a11dc2a74acf9f462b3c8fc8ed723e93c063538b7322321b9c42b8b989daf00dc23684090f2e1d9c8e687990e2201e480289f393e6362c0a38f0093e7049421e86a70d5e1ab476b9015025e165423b89f31e55401601b846d08121e5c3b391cd0f321c4403c91ff200a3c8621e86a70d5a3b340978ff50b2a11dc8298f20a3eb2b3c8fc803723fe00dc8c18ffe959f2b3c1f68c9a959f326c1408acf1f5709ec7d54acf88da10042e1828123ea00dc20487970ece01dc56781711ace357c8fec5f522c31ab43034acf95aa2b3c250820315da1ba43758af922c22bda8fdcd85029a) (ReplayFast.packedGroup 6 0x354a044c089010a015c6a080a50e3244a484187970e7e0a042db803708da350c103874b0432420411a830f04ad022601b80a70b620224216809f23d9029e01b846d085a022404785f7014e16dc84182070e9646ac3cb87990cfa42043a88711046a0c3c84d807904ae0eec1b0868f025246043a140a786f60222047c09f19f502262168057006e11b403283f519ee350484187970f1e1e643a8871100f204946a185f7040e461484d8089011e0ccc377876b014e042c28781211a51112e01b9182885b015c1408d4106f7027c67c42d3857646fa105c04505b238cc4ae802b041642ac06a419b840e426a082c27b00ae350a049c6af07b60dea02bc105033627bc04980570535066e0828093085e015c03982d3092621bc2cb82a303360a6e6de84311b49066e14d8299085a204c02d842b032a066c3198957061227e416b8f7903050b4e147805705a636f46b48dc31af6461442591cc88871f8430542d385023eaa049c03701260b4c6bc85f7121a36ea169c09300ae041401b83ef0886124c404809b00b20b4c294825d089514a608280570926026c0ca8fa913de11b41fa8205200241048258f4d1b16121471242d380ae00dc04985f505a5112e6688cd30f21110e04981050896124c01b83ef0bea015c23683f505460a9c4848cd30b4e110c4eb889120963bf404b91cf032a3d32225c0370bea015c16943ef8bea243216ad1f912110b4e5678908833f30bc0a690a2812709ec6bc828304f60a0402b8105006e11b403283f50bea024c4f78fa90926202404d804b032a067c6c58205049240042d8886108123cf4225903c833f3f3c7e58fbf1e3612248d640938bea09ec02b803708da0a3c04990010b6210243cb87f71fda121444b4093820a015c2fa827b006e11b41fa8813032a40042d884090f1e024c24490991e45024e88e8ffc80af04142498057085e21bc0cf809313de3ea404d82d3032a17dc8e9846d0df614a43f0919d0d5a36a2049c19f020a124c02b842f10de00dc0498d7923a631ac6348dad0bee165c35689f9024a1eb2049c28f033e04142498057085e21bc01b846d080217d404985b1086247343f087e50fd61ea485287111242102c03c90b90d5a14b42cb82a3171e452c5c940938bea041416a819f00ae10bc249803708da0fd41f7859705460a9c15487e30126169c30587e10fd614a43888195132201e21f7c28f0926016c21589571d250b560cf8057020a11b439982d513de474a16ac42f05aa0fbc2fb829e8e67067c082849300ae10bc437846d0bea0fbc4f78fa9013606548fc860b0fc214a437dc4311b3a0e1c6cd452987ea40e424291e31b610fbe20085c3085e0a3c14c82d50bb2165c15182a7055247e45cb8b2716e62e3c374829f0bce26ec6b142d585360a6420085c309264474216805b08561b5c31989d307de165c8fc82a316e62e3c3718b9c833f09ec0cf8d7885a727bc14fcd75086235ba0cfc1050926015c217886f188a35c4380819d870e35ca02bc105092600dc23682d50df6015c0ce85b1081224243cb85f70ece10f43578e450d5e0a6414d8cb319623f744e983ed050a0b4c657419d820a124c23683f5199a333c0ce9049033e20244f7809b00b240fc0ca879109063d2c12e8515040a406c3998ffe833f0a8c0828ccf199a0a64249829b13a63ffc2fb80371212169c4eb8f791df647bc80d419d999a1c0202bc6fb05aa041424980370bea460c2d8819f101227bc7d4809b003e016402b8195033a0a7c14285290d5e389c8f58f391e82121473c4529806e460c2d885f508da0fd465f8e91197a22e4751429f820a0b5437d819f1f52124c04d819d032a202402c801313de00dc8c185b10b4e17d423683f51122454c12e89d3198a332c64c8485239e14a46488cc7056243020cfc037230616c42d38105092611b41fa8ef9033e0a8c049c28f00ca0a7c04b819501263c0435789d71cfd0a7e153889081270a3c2fa8065032a066c0498f0113ae0a7c7484f018bea33146658c99124214548d087ee853f3de41f689d7125239fc15d82bd0d4e0e9a0cfc29b0532124c7c5819f0b1e004c8dc844304ba0a7c8a989d29df30a3c01b91830b62169c082849308da0fd4749c2a31d253a8e01b91830b62406480984890a513a4e4098195085a44742fa89d71cfe1a9c74986af1d213a4e21683ed1ef2446c15d82bd074d3a4680c8f29239e3b5273fc5f5233a1eb43f087a912423bcc0978f448df709ec37d8d789c8b202404d8059196632c47ee8e910f2132be35386ad075e05c47fa46fb9c8a0a0c13d82d5020a124c01b846d07ea17d465785b108121bec3cb878f0d4e1ab43fb879b1cfe20247d4809b009606544128f1d237a3fa273fc28f124235cc7c5804b104a3f5c7f3851702e23b5a657c28304f6041424980731cfe202404d8059033a32b46578ef913a63a4612e82049cff0a0c13d826f020a124c0398299053632b46578ef913a60fb47bc82d30b4e1bec35386ad075e05c47f84e45850609ec13782d5020a124c21689ef00b60a647228cb11fba446c7bc89db086e10aa722c10513de0a3c4098195223a09ec01b846d00ca0fd42fa8e450b62102437d87970d5a1fdc49088b51fdd39167fb8f1f091246d449042d5a3c210042e18105092600dc2368e451cfe102448487970f3217dc3b38711087a)) (q (ReplayFast.packedGroup 6 0x1d4c08c4909895215ca215c05b092e10aa475c16b020228b2462c0510e290afe31d862f057e0aec1438041197616fc11742c180da0fe402182c08437081c01c821a91730a240bf48978a4241aa0cfc277033d22360948f368f231e447024861800a01e221fd07508de09e421f888c868302b41a091888eff05143bf485388e60a0c60745a38b461752425c13f1c3920f67e082cc80030fbc8e68001230e1f82361c6990d85110622087a08ddf00fc37747f184ea18c2394c325236118460c587290a2a1842049c13d058e09fc35780928fa709c43e947e3815a46220cec19d1af51f4e19a870a8f3f32ac3f5479988de27ca3bec28902c22fda049c77d01251e4613f8e1484a30c74128477f8d6614fa3b8cbe103ba2a02398c731136d1d0e2ab86148e7f167c2fd862b0b811cce39b87d28e5f17e48af88fa8e231c44702827b1f491c4614087108e5716cc2fe47139236085449a442d8b6610b2388c2751c1d1c2e1038a1e8df70a0c1408fac84370b1c10d46ef8512463a10cc2750431149e29384048d7b30bc3c746bb8fde1fc4267879f08120004412467d87b62f920d5c499035518c601e91928c231cbc3e685608bff38640958dfa8bfb2e5c59385e5173116860978f268b1f0cd45b7427d84fa3e9c13b8fae89b3136409a814d1d3d11063fb8614853b08542f5829c885b0a042fa877086f71aec35e425d8c62442a0cbc6c10c5a17ea082c28d056503b664d80ec81f7048c0c140bf820a050c0948d34812303ec220809106f602242368037017e361c0cb8d2321d2051c6d580790e0e22d46df879b04b9065e0448d8708da00dc0cb8dab029a01e4383870b0e1a1e6c8529087080e12a4080842d1b42458c6df442d886e10b46d9844b1b81065e0448d8708da00dc23b859502d6163c25484070f321c4403c8135032e34ea2c7cdc11b7e05ac6c385a12392152c6d9882d0a3a146c3668d3b075a1b0409a865515762bec58082ad0bd62a9a0d4c4370a420de437b81a900b9110604480bf01220224220858f21d236aa2c7c1a30112348a220c37b01f6068c044846d006e0fd40b884770b2a36fc69186fb0a9612a4203878f0f36458c45a8da0840b3c0c0904199873a034a076ce311fb609cc7d840918122022430840918112024405fc4411a1102ee028842081230fb403b867d04de022423680371a4602446d589df095617fc3ca8d3b0e3e421c0ab80bb1b66144429b853d0aee1a9c10185fd223102ee0cc858f03fd0246377808901f63194633867d1a460fb403b826f08da00dc1fa817108ee165478981ff23ca36fc0768187091a1bec2a584a9080e1e3c3ca87130e3e02fc05d82c3000e0e9404883cf051e096c10246fb891a147428b8d3b1b661d3c2fc8d768ddf02248628d648bfb0b0c2fe425da2c6368212dc25d04b60c2233ec08901f6110404481a30c23361c13b8d7684fb09cc13e8fd88bff277c3ca90870e3e12ac39680ab2376061c4a580ba8883027c6a8443f866a10fc22081198232002c13645a18a2e05ac4c1416982d23b12294c72b01e1112e3588858885b1634308437b811236e21bcc58b23b50c8e13b8e768417161c46241a382d2315a0cdcff304e63f0a082c8331a9503ee0448d0881a3123428a81912185029e2fb85f51ed9029615d82bf044d023e04f8e60811311b401b8105014a16c420487990e22022404783ef00f205046c4408f81120a0c79f4089806e11b405285b108121e5c3b380a7006e11b405285b108121e5c3b380d10bfe0344047827b011200dc23680a50b6210243c790750f2e1d9c082840107ea345407d8d7908ee17d48d486a7033641a48e8419b88ee124c0378517120642ac1ff832281f7124c1428f7901f6016c4488d6f049221846bc40fb988a311c0d1892903563cb2068c08f092609ec044803708da02942d884090f1e10041fa806501a235c407d819b0492097412d8d79188a311c23683f500ca17d443084511ade35cc53d881283370a1420083f5041625740ae80210412168469685131af2468c2fa8d6f1b96474207dcc45188e0b641428e331ef2421412d8097034629ec8ee40d185b20114249828502ee082c12e8c47188a12f406880d501f6007c49440a5820a11b401b80a51f46066c6c28d75028217dc03c870f0e0e1c2c386877f214a421c20384a906f636a41bc8dbd23de34821bdd0751aea3614249823122ae36c469c858b0a42069c8b3906a86f335d46c2847714ca36f469c86af07b60de20cdcfa3014a124c082808908da00dc142819b18c631846d491a502860b6403c870b214a102420385a709523de484288eb1d02025a0cdc089014a3e8c082846d006e0fd403285251aea066c690813b00f21c3c383870b0ece429420384a9126643346dd86a710a5066e6308c63050a11b401b840102ee082c12e825b107a34e409480790e16429420484070b4e12a40cd410586f616c402b81050896354a1bdc0571a9d095e2548902814b015c052419b808a0a1416c81772335042e0a1813b1a3902960528d4e811f09ec0478104814b027c6834089806e11b404485b108121e5c3b380a50502029e1f7908f0bee35e2052c0370112477c1f78d668113022401b846d23c2358c84187970f321d4438880790252050c09d8d391b5234845388333033635d2044c057006e3504140808907de) (q (ReplayFast.packedGroup 6 0x11bc3108d808143124c84f826f197611f41fc8d6b0bee028403780a9128a28ec6c485a70cc61704305859f0fc211942878c9081530fdc65d8d590686345c01c8d6b040e427c13785f7010a3124626842f1b0a16cc30587e10fca42443cd873d022e09b410c828f077608d412688090096209437a80a92141126e6b585f708d6126c3cb87672292356413a898c893711ac8a48d5913c6361208bd09f197609bc4d18d58814301ac6b5403f8a8a44fa005c3430142002c35986af111636ba005c88b08f23a64050834300163d0c3588f50801700fc44584791d3201f409280a10686059c837849b2292002c377880b1b560cd413786b10a26209c08b87350ea21c2c82a4827830e062474a881b8546026a405d1491f861ac47e946ef9fe61ac4801400b84de35dc247849309221bbc00582071e2e3f447368fbd19363f1a377c4930922202c40d86ef03123a3240dcf47031e3932405c48f092612044058f3b1e9e39342fc88c49017124c24883350dde41147e3904d1d1a209c47789788ddf0cd440587350ea2287c6df449b91363e443588fa086871bbc6c380a1111636043568d8a81470a4440d40a189360d0c05180a108f23a643779149008e1e22452c5b31ab11e266ca87270b6640243bccfe1066a3cca393cfad1e2a0cd47d2471d8e3a2f8c0e58b1e8e3b078c0e68b168937028c2d380a108f23a64377914909361c6e6ca8d930b66356a24dc3490d46467c23c806d07f2251424d84648687028c050914902ce0d0c023850d8e4e3e021a1c0a319a600fc23c807d20de452415782ad17862cdc0ee81e314f22f4406184a1176e44ac5e340a399a611e474c86ef2292028c28684e706851c6631590b486872f5c8598343078a372a286c0a30142334c01f847900fa0494837826f1d32222c37780470a1a1c6479783351fbd1c668a485c304de1c641578f3507b62fa238cc513066a3f8c237843d0fce421c4568fe48a1b361c7ea8f25200e17dc289846f11e611bc4568d8a8147452405184e7808e170a051ccd3007e11e403e81251d32222c377816700da29440518bd7233e42cc1a48343079a1a8c5918bb1110e139c0458e5908de1432051c0a1007e11e403e812520de09bc74c888b0dde059c05187191ec23dcc7828f6f0bee11bc28984190c1e12a44ce87e68e3311e474c816722fd028e6c388a51e2102860b39149007e028419b84010b860fd4669847900fa049474c906f0dde01b40518b2309ce11ac2868bd705462ec4045917d0b93124c04d450d94a6467c8598349079a1a8c5d88465110e022c24084911cb6395472391991ca5139e6c38f111ed60cd45eb919f21660d241e686a31762221c0458e5c866f10047ae87271f39028e01f84791d3202848a4906f04de059c0518337085e35448f88d40866f43dc86381b0814700fc8a484010b86334c37784791d320d0c5eb80a120de059c05780730b1606c40428bb501461c6438e8a0b0f12139c5fd850d053e0abc1568337066a2fa45a9831507bd139e27f84e70a0230846068a85063e1722050c03f229210042e18cd308f23a648378167015e1de47038bfb0e360284591471b839a071460885011509028603980a11822078c6e940a18b1613fc2738501036230846068a85010a0c7c06e80f30e360282703d1491bb11de601f91490802170c66984791d32059c3bc8dd9a3f235942da8db88ef311e4217906f1bb21de486382a3055e0ab44048be916a601640ee85d9150a307427591391819376687b81b11646072c6e9c2af17d1372e5f481cb1645180601e860099a7222c37786c8910f124c4438808918b0a44462472799a63d7c2da8f828e371c6c3934cd38b6216cc7ab47eb842a358a08cc1190fd52ed601f8778972b10e487b4b8d84ea25e25c5c597223d2c3e23c83e4959f4144567903081630c9c0584b0986e20d7c5da4b07960e2e2c584855d17292c1e5c68b070aae2c3a5c6c5590ab62e32076cd8701da380c13a8e0c8f9311a43e44ccf88de47f2000c4310001333623491ba999711c485b4a0f87ee283a4d7c469135d32662c48c98998f0cb408149838ca6260a348c3bf0d2127ce23b89f2920f11a448346f580d61bd23fac4890fe900460358010930f01ac4c34cc5890a3d9265fc69b08c932f67479179013532ce21c8768996310c40484caf82aa3eda655c9ef12ae10aa64dc2910ae9326628b907e99230fdc8d14c63886e435a630c15512fd168e24985a2981f124c23c85a2897f1e3c3cd8a06808f011c25f4be188ea168a310c4390c412e5e26f842692b3124c4ac45278b6217d423583f50de6133c3d1852723512de635686b31b152dce3569088964f0524845893c9037458c40d8b018b9e17d424286169577465c1154aa787aa25b253dca7b1c0d2a066ca85b31c0929ee2d885b51c1129965cb8b790bc62e6225fc439097e239a4e1c4691385168e21c916880bf017c2d14523897a164428e815f0a950d06291834091d743040b588eb148e472a516c01300be276c20a478182c21e024fcc1730fbd27ce248914293af069c2b849d39026431c2b290fa93771dec1bb49b781b61dbc88a4991859a3f0412a4983862202dc168495d9c2e374c0998de087a702641e980969297252c7c78dfa9297252c714813b1ddd252e09f81431bb11a46348833a9253010482c41198e6e) (ReplayFast.packedGroup 6 0x1d1404a8209081a090419583b1052a26fc19282e3104e0abc1588a5111be0d72206c54d075a18d428d840d0a950d7619c86c906ba362c08084ef04ca15bc42c90471c5e226c827435d86720d7419c810109de09942b788591182282c2f28f0d15de0734547435d820213bc132856f10b2360a195c665064a0b8c080859d08b20caa104c095052a00543328745064a0b8c112882704820ac40da835d131a08244df83c907d60ce447382650a9a41cc1d642098412178c2f78aa086bb00542ce835d08b30bf42ea435d802a0c94332898d05c5082654c85e515ad025614a80150cca08941548241056206d40fb832b07620bf404a850109d6239c2df859d093a026c2138060812b07dc19582fd064a199417180c1052a089428084eb012a470c536814787f216fa04ac4590fda10a44b24015904e0a5415482af04820ac400a8891028e031c061822b137e082446f88ef012a140455a4095855e24e436f809515922dbc03b81d9020237fa04ac6df012a2a7c2f285a515e9025615783b11b16025419c835d16c22c2c084808b1c9d24e65c78bcd15da084c5d648ef97662f645ce821315f5237e33a83cb05a5084e13088ee828f0abc14a82b11222209c1548241002a0c941718f090c5623dc46f810703ee0fac0f889bf023a1ca444e8939028e25b44d141479b16051c1098dda93471b7c3728c2492732d2c2f78bf091ef07ac3ab48df864a0b8c3168629055e0a54158889105520aec08383eb01fa2a4c85e489d95922acc55e870b1d5109760f8810684830aa41588015052a209c0da8325134626fc15788f70cca0b8c12e89ab135a2dc45658b3500ee22745e285e704822f6a44ecacb135a26ac5e58501158e2f3c2968e111c2e09e4715425d864a209c14a801513460abc47b866505c603044df81b5113a24e455b8b8716c624ec53689db0a022b1c5c8852d1516097402c88df03d606be10281ae91bf2adc19c8b0d0212022c725425d8cca0b8c55b8a8b04ba237c1d68a1e95170f241f5833904c9276e49d82b1165624e4192866505c62df42f38b9f048309044ed489d852a268c4df889d04c22afc1ae89eb80ee338244ec827052a00544d182af11ee199411282b1137e06d444e88e711de2b6455185e713d62bf244ec325104e0a5400a89a3055e23dc33282e3036a2ac444f889d0a022b1c08084ef06561b241d883cb15162bfa563c54d125a0eb434a863508192ac614a89a3137e23ba47bcbd5175e2e6413088f693470c940f880c3020d23de4df8af711df0d7403b8e0c878f04041714015856206d42d38295002a11d48734015855e23bc14a8015008a1d5a00acac70a020a5456388ef002a209c1d8832b06020f2c1e388f70186129a47bc5a71122025448891c3045610bc0da82bb137e04742d289a3235e23da542ce1504f2383a47bc9a311ee2ac24d1c265150a2b344d18d8b1c2e37847068dc51be2282c2bf818904c22c42566cacd13471b244d14acd8122361c13d8fd4958f23bc2d38295064a0abc08380c704562ad62d28026956311dc2a54a79828e084c6e681391bad084e0988212828f051c26c48ef83e20a544df81eb07d607dc2d38827036a0c9415782a91122244408e810105c63c2439486290c5618b416990bd14f223bc549c4370ba523064608a97154a0d7c54a48c18ade2304583837506ba2cda545c56f10b22adc565835f1b0529e62f685e916562d7459a8b03154601dc1af8a9291df22944b688ef0bd62cec5a186e50a5e36ba477cbeb17e6300c602852d0db636ba452ca990bd62b62013ca89167900562d38295002a009c157822a852b0c94170862d0c52459406180c1018e291c8b98ed9104e29e416983c907960f1c08e88a511de1754137807b15160a545e98af51836307460f835d0db2362a14acab10bca2ccc54f8b2f16a62d54347835d0472184c14a4ab197aa308c5a88af7175e3084347835d0c2608dc14a4a8b9346362c54585e10bba2a8c59a8b0300ee2a4e0848de095172a2c2f58b590db22d6a545cafd16ae01dc1088e0295132a242ef85ed0bd22d5a544ca890bc6179c5a84a89969e17bc60d48ef864a097a452c32504be4594061832505c218b452391731db2175415785fd11de22946c34a85956e177455a4a79a2ca294617e898c91df287c2ee85eb11dd287e5d08ab706c22dc2505cac715961b7c56649a393460d7c1ba8a970bd62b2a4d1c9a306ba2a942f58afe93472f742f08b36840b081408e470b95f22b241af8ab284830904385499d87f6174a4c6c101065526261af80ec923314cc2978a048e1709143854827878a209c19548c584a2190446248ef95422ca41ba8b58918b246433f489b85061acc55c4145913631bc63d814518e9226e44d8cb90282328244dc143029a327a413c101104d216642c889b15ce1574579489b8ab61564575485995162a242ab8a928533016414c8094904f0c941e282e30c560d1240cc46f08e63872405ccc51b191e7e5588ab90a562aba3abc325020d1c2e0638818852b0eec130829506761dcc3ab46f5891e2f82377c46f1c69198e35688588b3f11b4204449b8d361b421a1c5f722b108661fa8469185d045e01b84730f3e4732050cd871ad617dc8a480a11ab235f413a85b708d6126c6bf89ef051e36244c488fa814302846bf80a9886632ac4a240a18142)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x162120c24121be373a120c13f025a3732102c3ed0029066e00a80e109f60e441c9852e81fb03f476e813b1ef903f60a181491d55038607081f7064a041c07e80e1036a031c20b81f70aee005416c80c107260df41f4819b040a096c04f8cf919fe3424686824119e9096e6a08d471aa23554694824185022dca0cdc01507d20b64060839107260df419282bb04820b4c61f81431886314463382810b6e2aca07ec0e103ee13ec00a839306fa0c9415d80fd0182172462d83e904820b4a07ec0e103ee1d5a070c01507260e441ca80e108c6215c1be80fd17362e145b78b99171e2acc372864b03b20b242c187d5103d03f600a839307220e54070846310ae06d41be834d064a0aec07e8b77155a2dac5ba8b7f16fa1a3c32786e50d6e207440b90f102fa19fc15a833d0bba2c945828b7b0792419207ec01507260e441ca80e108c6215c1be80fd04b6100c27d819b1b1d096e2318b8317122db45c386e50c9242548788aaf103a0b220cdc1b5028b11d420840fd8bd217b41588b2a81c3215c0da801507220e4c1be83950336062403b835d0b42105c070840301fa0ac412d40fd80ee06246ca860306560ac415480fd028903865728ac515c60f1c2f480e120ba42522d0c0c70ae7005419283ed020d066e27d8573041a0a040cd447b901a201c3e888770b72189425641b58a0a00541c88393072a0c9428083ed08f601ec2ea8189020e0b640da8439060b29ec54085a4836b00541f68325020e0b640608395072614042ea81890722118c1f4837d057601dc2ff824104be06d2120c3050482168414c41b5831205141088d630bd606d4571852b15fd17fe217809108721c6a2eac01507da11ec00a8391072601ec1f483ed09f60df419282bb020e030462d82d30482168414c8ce70b93352c04f8d028b4302540d98499047d15ce00a83ed064a041c16c84fb1abd14be5fb8ce688f70c9423d4459993a31c404f8c828313062422c44638f3e14bc2318b928a5f14cc2978b82828b15cc0a2852f0a562a6a2b9cb49169a14b45524145828a2a72231c52d17111186231900a8063118422d80308a9b19cc33b82b1004d146e7c0813b1dc113ee2c8801507260e54192854d0192041c27d8393072a3b5c22a886e89b306443e4449d89161d3a23dc0c7020d08fe182914e80b3016417e830500de08fc04c445995f22b842958aec867b0ef419e42c986c20b22227c20d1281009644c802500610f1e56f86e515c50cae321864f15c50c8e11a825485c72cb42f58b9c856b0c74877425b84b60ad42f68a02856b2bdc2f78a9e84b7229456a41b595e22bb42f58a9c83130624296852f181506266048533182105165a38533169904760f583c9036502560f5809481fb2bfc55c8ac104220972026c87d046a21d200ac18909de140408e8145002a01341e483cb10b215bc6d8404d931a04740a28189002a209c0da8325057645941718f09041a18a431f865b0cca140408383eb03d613bc07e825b04660abc15a832315fe2a445748ab715ee2bc456586030d1e093c1af852b009a1ae2191c941152e2a9454a8a9d06be1b946c542b595be2b8c54d8ae50dca231208ec11d03e2030c0bf817b22ca0a5623f875e823b209c08e80c307620ce208ec325020e0c9417186650c52459441382bb07d607ac0f8825b055e04720a2c189002a209c19282bb024a0abc1918295028a459417188f7056a252c314866507d6096c08e41458646049441380c1067229c409081eb089e051214ac2af024a0a52191c2af024a0a5400a845903ee0404092872904f90b760a081351e0d0ad62808728823b0ce408e891122c90a564df807b018e459213eca7904fa13640a485a084fb29e44ae4145864a041c0928827064a0aec06087df1516051412082d284bb08d44a04209846a094418e8645221d062612e832504120b8c41382af05520b843a289bf056200540da82b510ae0ec419c85c908b20a5413e8189013e0c8a0c4cdc91bd2062470942b5864a08241e3427d955e2adc32282b484bb00546c242098c5218fc330865b0cca11ec12e80c7055e030c03d82dd05620aa400a88270412386480983b106723ca409b827d05690826314863f0cc2196c332847b04ba031c15780c300f606d420b82dd01820ac41548015104e0c9415d820915160b4c1958241867204840f5824101290cae314863f0cc2196c332847b04ba0b7400a8827018606d40638417055e0aa4158807b041204041324209841217542ff82b484bb0ac415482af002a209c0da83250576459412e88f70ae626fc488811d020e0fac07e8233093a227428d82090baa0caa28dc2b51b0e180c57f891d1549127653c8ed51c320524809447b864a127433281b508f6196c330863f05620aa41578015104e030c16e8a71111615340fb84590a360ad42ff80ed0bab1c2c20185d48bff365437d8790856b2adc55482b5152917565578ac506be2b922d2ca7b1c3d146e10480ed1559127612e872903ee041a22cc4590bfe37a222cc4591e5205047874459826a04a47bb440d881a235c6c3440d8d621abc812427784ee0a0c7f1435d95a22b6c2958ad2852b3c3c7b48dfb1eee0cd414a4189866a0624543432ba0123f8470f8779052b09dc555401590ae0052120c455229d082656d8ac306be2ab204ac3c9035d00560da80150cca) (ReplayFast.packedGroup 6 0xedc0e382a117da196427a84e304962fd45f7856f168a15641528c0706ce1ba403142a586220a9434b8d8301662b741d18b81041e0f7c3c3823d0f76134416642a5869a0d941a78add1792151c36142a190ae2ee41888653167e1c8c89a81db20c20d8c1a78c0717022f2432a87488487036c06f8a7f09e22fba00cc857198e18b432b8019054a2d1200ccbfd1772092410a82431ac60a8400c42438bc2090c60046338662140c0e08bf50dd2301a1f3c78b07cd0f3e2a390b084bf0374177411b82360f3c12f462f8ca20b321f3c3b507cd18a68688bc88c4b0ac45a246238cae331a30ec5170a9d053e8bd814f0e721dda309c67105da1ef426a4601997e25b20a8c14f0baa05420c9c1090325090610a824086d302e405a8846824f0da42ea81271be517fe32882151321049e0938de28bfb19bc11c80588bf7036c3b745e9876a08d418a8a408a3310e423a90c6898b00f42fb82751219130e22a9124817f17540928d0f017e130c69a814d18ae34ba261c8eb186a30e42ca84c31a62015c69d44c3898a219c2618518817f175405f8d0f008e34c42f48d39086222d469945e9811234ea2eac12f029234d42f4813b025e34a409280570baa34c22f4c12f1a7509162ec8969048a20222eac92f08aa2f822d2c6790cee109a2d0c0571b0d0bd617a82f1036d166e05c81d483330664067432986420ca411645838bee09d43054573889a006c03f45698a221ab4519454d8156144c25589df0f1e1e5483a871f210e218a297c16105121d9227dc57d01a1139e3219100895f030c8b24193877a1aac0c9873b0eed118e1e481b688c31444244853488571924346859b0c4d0cae288832a884b124c20bc8371366104600983ef854602621f4c46f0d5a217433143e189521b3a1e3c68f06790efe1cb83f086df0f4c0d9435d8bee09e445e4343a13e22e44bf433b88620222195c067142d0c9e18c8645038e2d0489e81da860b191425287ca85f719341b382cc85ef0c9c32d80d722e50bbe4c1913d167d0b8e30e8623095d0b261c98ec08583196c8ba42bf8cb60c9c17242bd81b6072459f40f381ba03ca12ac651042a440c12a425f871e22a2102c64b03aa1d8c38187b3104212bc31186b6836b01ac2fc84850df9069613c819b840e16dc2fb846b21061804840879706b60d0a052c5cf0e5d01863668610804f3194622802700c209ec6144027a2923104632806104ea32b4030826f213e452463281a50c5e18ec2e082f905de097c08182f70c7225b431982bb004e1284052820f18da2efc5dd86df177902960308c6504fe09d4137909f22920694317863b0b820be4177825f02060bdc31c896d0c660af415d8b5116662cc45a78b5516960c4c0da8691077e184c36f8773165e1e1415483e11671018663282ef05f20bec17b80a500c21092052c63b0c5e452416485c10de1018603080a5054627bc62980a505460184404804b05de18bc08182ad0c6631a42fa863b040a17040138a89104a1e74379843921b2066c305420598d2029415180611012004c4f782ad00de18ec31c918d040a17ec23a85a7057e221a052c0a5213e0b22052c061092618cc634806f0c7618e431780a50b4e16fc1fc847504b617ec23282bf8a1e17d46148c5300ca11cc1fb91a308850296177862f02060184249863305f20aec83c825f057e0294668872b19510afe5cc8b2b16ce2e7c10ec5e10fd5029603082f905de124c15d907904be0bdc31c896d014a2e745b48b2d05c61faa052c06105f20bbc24982bb20f2097c3198c690d9a1b6436f821d05de18bc08186390bfa2e6c5c78cc90b0e1afa030cc690c7218bc17b82ef057a0aec4b68103057e01840248c65185a31b405282a3055e0a1462586c1188a1abc1488ba917460d3c5d340a598d2029415382b1188a0a445af8b650dc22d8a030cc6500c20b046608c8518fa015c04f8ca2858318bc31d85bf05de040c3198061189e30a42d88091085e2a241568a64857f0bbc31781030c66018431d82f90b82097c15f830515123194627808918510afe17c82ef04be18bc31d85c102060bdc31982fb0872009c21240618c7618bc17c82fb05920b0403082bf086617044a242c9989e18ec31782c9041a171c17c82ef0592083412f803d0c5e040c3198c69060a2a241f78c64860b0be417b82ef05f61092164d149188108160248205055a454a15ac6cd0afa2c82145c4370855096e219842a848308dc4c8422588f20a2a10ec5a705f20bdc17782fb084a16cc2d88c41189e08160249190836b2d445a58b550dbe0dba0d2d1f921b233020cdc47308d631da0c4c16d12fd04762b483d701d21b5431b84dc80b30f0406d8a1a802b005402c8325040a041c16c84e681fb0ff41fc844d0a9e132a018c225043a199415d8a6d08c200c4070c6a50f05032613083bb0675031e7c4888d1c45030607e8df31096375204ac7ff048237946eb81271bed01ee6f18e1d0266375202cc059019215ca02cc01507260e440da80e10ae60b64063841700f60c142b980c7002a0e441c9807b033606d406080e106fa0e5419282bb031207dc2c58095034a047402c854d18fd069619c81a51bd637b43568b23037e2be20d2c12d15f22a340c58e2d0d5a38ba04acdfd18de37fc02c86ad023a37745918af902122f5a02cc3390fc602540d2845508b6)) (q (ReplayFast.packedGroup 6 0x1e1c289823d129e2c9a1a3c1c11112066c22d83ff07f20ff40118453005a1adc367889f0dd61b8444a88a70cea2ffc8338693004e027443e811f10e20dec3c188d30cc22214440834f068d1b3e0e088890d6e066c1ff83fd0ce6164444a86e3114e1ae6013837b04851ade0cd845b089a153c45185510dce13d444f4397821202fc6f140fd88b6196407e4367991a0dea1a3c08b1cf50c6e017801b0cba0c6a0afc395211905761fc8d9482b7056c0ae815f07e245dc1e2818484ef113400d807c83fb113400d82af00fd070613b83ed038209dc1b3839707260fe46ca83470046114c15482b1013207f47c987111276245c47089350bd60fba1b3c3f91b2a070413b8347005e006c15782b103fa0d9c1158711127623842f5893486cf0fe48168e1f1fc20d9c13d88788d57159c3ae436787f20d9c70f43e387f20dfc093c07b0b26049a1bfc01b005a033427b80d483830cb40e0827707c60e5c1fc8cc70cb2113422d8551068e00b41bf81210036215c06a807b1146188e0cd8d950d5a363a1f1ccc70cae215c13b834707f200bc00d822f07c6146e3888d9487c7215c6638657005e006c117893507f21c6a13bc19b089a0fe4017801b1b2a0ac4157807f04ee23841f18857065a188c0e09097042224fc3578fac87c70fe4226801b055e01fc154802308a6026413b891707de0ac41f184c787fe267213bce21150a09ec13b8fd485b7243c4fa8a532256263a0fec3ff07f200bc00d85c30b7e0b6c113407b83fa01ea1b3c3f91f023304661851b0252050c799902306820d9c26387828d2f1a5c3558a450db228f2355c6df0dca29d234bca6b14de1b6c51c468d8cbe132a342c8bb023a2702174c3ff07f6254a12cc1091e49094e12c82e904a50846389820f0422261233fc67f14ea1b8c51e467f8dd21b74522467987a2210233bc6e90dd629aa2fec5fd14d61bac51e463b816e3b4231bca6f0dba29aa319c3d70a1118b60cd85fd0dce1b747478a6e8c53066c4ea89d10db21b944ec8e8f1389189637289c48bfb1b9c3748a388ba32194373884c8b8b0fe46c945ab87fe0fec4e685d711e115be33a86930f0515664e885dd13910bee18682fa81e72614504885f14420c44079454d816e3aea079c0b701e514c62f285e713e1141e4f889f50db227f2269c205129913461e0890e8963195c2e2442b805e006c42b841b945e089a1f7d02f1fc20a4474243bf877e29821f1c93b126e179447043c191e21b9c48543bf94ba1b9c4e643b1883a407a1c5c9b913e21b9c4fa438187f235f207dc45b005a079407d42ef93021b8c4c9419b9b820fec0cd82ef05370a6c0444367889a0ffc1fe837b11c50d5e66687250392039a0cdc19b19e10c6e330822c85a3008c22983ee8337066c177844d0036452403f82af0635066e8a482ef089a006c005807f00fa09bc1448dbd1b160fe42e182d107f635a42da819b1f423bfc0ee8357095e217a0cdcda51af610c40cd431b87f2170c4e491f906350d5e16385b513090d461a8892306ae25ca1a8c351069e246a1a3c44d003601fc1cb807c86372b3c2da8fd285a30bbc1688cf1089a114c2cb84a3085e0bbc00d8167195e20dc18d8d8b1a4e34fc1758dae863705b47db42eb82620baa177c3f91b310bae234803b0a990b8e32e85be859f11b416742d180ae3702162c889132e0d844ea42bd813e3532155c051140d07f641881fd1db90a9623490a9120d0666069819922e50a862378a3b128a12a42d3885d0a79095666e80891ac9093e2e8917684871a4c32a86c084770c6c326820f107a4532102c9670dce258a0e7c5210932275a077c3110ca208542f682d104aa1d8c17590e501dd070e322868281e7129407987b10961041e18880b30c9a0dcc0e140198032331a031c0dd167d006632b8bfd0cb62ee432c8bed0caa301c3158685003229fc0318bdf05420d341b8835b06e62e045e48add078a0d1c1f882ab163206ec5a28243042a0bba031c65b1772006453f83110cb22fb405b82b70cae2ff432a8c0700c60d9c830875b0ec61c0c86487b3054a13a45fa852b0dd2081200cc65b177219645f68655180e140c2788bf517de041c58c824f0f7e1e2c00c8bdf061a0edc1b38633039e0f8a00cc65917da196c5dc810716321954603850317ea14ac2788bef0c7e090c52f80b915ba093c3dc8773226a1ef42ac856f0ce20adc32b8bfd00322eac1e0823b01ee0bb45c0823505562d1211dc30f058a2d146c182ab0579041e342865717fa196c5dc865917da1954603863f020e08ec5ef83c903d60ec41a682e3061e1892171c0f70b362e041df8adc847719645f6810709e22fbc25286710caa301c2818bf50a56196c5dc82b70cae2ff431f830d06ce18cc17d894f0b36362c5c08add071607945e4868f03c61eac2d58f9e820f038c2788bef0caa301c2818bf50a561a1432d8bb90c7e1d8c3d9823b220e2b7405781e5020d0af61c0862917010a8600c8bab0cb62ee415b865717fa301c3258a7f016e0c440ea875b0ec61c0c86490e50f66208415082a509d22fd429582e30d72180c1578b80854b29fc32584a913ee27ec5f785070ce2129406e87db09a6441c2bb842b090614442b0853113fd0a86864865b17720c4415b862d0bfa0af46008bf509d22fbc338830b00b2106c11985da80c7215c5dc8243030e) (ReplayFast.packedGroup 6 0x94e10a82fb0ec22454129432781e6192402c819b0dd20574292802507f2365435482d111d2240415b854309d223e447e8671094a12b43d787b50ffa1c0c2d782fa85a3116c22683ee81e701640ae8025033603cc146c3ff07f215140cc91c1050f28c43758a4c83330ffc1fe8673096228c437186b914b103ce02c815d004a066c0cc8a53130a1b9c374864d149a28c42a184e90a0603ca0ccc3f90b8501661fc81990b8606640ae8525004a07040cd83ff07fa0fec4e4802700b227542a28547138a26f4327828d11e2175c19789cd13a2156436f89d90cea0dec143897314aa11ec10b82ad12450a360e089c900b227541fc8d95004e06640ae802507fe0ff414683a3074a0dec1088ca6851b0704012815d00b227542a389bd0c9e15144e281990a4a0a1c4b98215051a27442f58326851b0fe40cc81c100b22754012815d0a8a27141438973042a3eb432a86c10d32265c1a883f900360a347458726850f07040cd866122e61b044e88693043f1b7c4ec405987f236540cc815d004a07040cd83fb0c921abc354860312460a1c4e8866b0db21b944ec89c50a8626f415688f1054617ac18e894d046a087c7d68cb50b5e08544b984af109a1a0c402880700b20c14342428783820fe46ca86031246066c357819902ba009414382ad11e10a1e10f83f91f5a45cc10a8972843f0fe46ca8603124605c40bc82871eae381404f82d11cc90666012802f0332006c10f8abb069a07044e4815d08b611341fc8d95074a25cc1178651074613c44e883ef8496196486943a587420e744ea86031245087e0e081991392066c1fc83a513aa19246ca86af0c06248c1f789d109e2087c47885eb201113c64e4820d07fe00bc00d83fb12e608b464085d70ec227343e885dd0b3216e21f7c3a50332057422d844d005e006c1f785490cb202c4125822c87df0fe40cd81c1074a27546ca86af02ba009400d802d0a8626f442b850312e62134069863a874b06640ae8525004a07042a28547138a26f40e089c9041a00bc00d83a513a20cbc4e743a58c9e07040cd86df13b21a4c26386c1139a19842ee8973064f11ec52a419982ba0ffc1fc82e307f2116c22683ff2156434a0aec02503820fe4017801b02ba06644ea86c907420e8c19381c10332275436483a30c0a248a143c603042a248c1ce897282bb05740ccc3f90c45057601283f9005e006c0ae81990d920e841d18287064f452c11742878d920e8c1d0834d03360fe40118453050e146c49d891b0dd61b84498894320ce41f45ff88af013a197c48b892b064e20fc0f986ce850f1b241d185728333057401281c10336116c016867714d628f43708a75074a0f5c0cc8285050e060452d8e8f02450f5e0cd8a6b0dc229d433b8a3d07ae0a9c102819b03820ffc1fd85d7077e0fe401184531d1e02741f784a10bc60e2a1ebc3ff07f200bc00d822b134e089a1d8ce8f11b10e961fc844d003606dc0f2c3a5127d06de0cd8a6b0dc229d433b8a3d03ca21a40f981e90546081436788d907ae038c2b381b683d3008c2298e8f012d07960cd81c103320fe40ee8d46833319dc51e83f90046114c0cc41618cee28f41fc802308a60e74257886903ba05840ccc1e911b2025c67f808b0546134a0b0c3f91a8d0576012815d02c20d1c0cc839d22e506661a3898f03ca092c2588a5307f2006c0168659142a0ec4434854d033202dc77185b31dc10ec61ff83f907f6141427885d713ea28ac53085df076107964c784b114a619441fc890f042a3ecc2a9819b08b60fe42298503147a13c42bc857f1f6a3d5c0f2856c8aa70fe41fe88690a9a138c32c84cb145602bc06e8e1a8a9b21a41fc801b005a28540cc854c89630ffc1fc84b0868f0ffc1fc83470857195c2df4347805e006c42b8173855a08b20b0c02f003605842158857045d05860ae8605127d057601283f9005e006c1fe86c90caa1afc34c83a107460d1c0a3822f02c205744c28a31126a0cbc281851b120a217c0b9820f09963aec05b8a0882bb0e841d1802f003619540a3822f089a0fe40ae83a5123505761d083a3005e006c32a8147045e0d341fc830d0ca20574302891f065e23841088fb31f4a0b3423785f70eb618340be87e7149e421c2a94605889a0fe400d83a580fe146a0a3c3ff028d058632a86bf0d26009436483a113260e8c4a1802f0cf6066c1ff83f900361bb44158d95065e1f0c84b89130e22171c107816114b23c547d986050aa50d1e32a86bf005e1b241d18693033611341fc801b0dc6250c6ca832f212e01fc38840258382066c4448347004a227c1d286e90dc6228c453865520f90e96012889f074a215c44043a5912a009444f83470382222422e844d07f2006c1fe8453005a0b0c18686b7106a033436a88a30d9219541a684cb0d7e41f4447886b0d32229c32980b703b60e944428ee31dba3a743ad826f08de144c0be853b0d221f1c2fb87928dab0b0c012889f068e0704444819b07fe0fe41fe86a70dba103445383a91b2a436c35686591dba02dc44746b7804a140c44f4025868e0704444819b08b60fe4017801b0046114c01683190dce1bac37088a3112a229c364907d17fe419c3498d95081e0d3432f8661013a21f408f8871004a035444086b70d9f072c86546b7876a11341fc801b037601f440c808b07be371c7248e831c7e))) (q (q (ReplayFast.packedGroup 6 0x2e47684173804a04940e0819b07f2006c01684af07de05cc12c869905f643b406a83671422262c05c836502ee094c76841738336070425783ef004a04941fc801b005a27444ec86d913aa1a6417d90ed12e603544de864706b202e4364840f069a0e3427889c902e6248a1f7c3ef11a112be0e0819b07fe0ff486d875d095e12cc2fe89d10c4a2752259c025024a116c22683f9003600b417d865f01aa152c364838d010601ec46680c08963020c03d44af804a049416e8678895b265c092845b089a0fe4084833d1e5e1ddc2a8873902a206f41cbc4f710990b7622d802d02421aac08f42598c6e1b9c3708a748443049413b412b8382066c15d86610ade276436f89c5005a0094092845b05f60484093c3f9024d04a617d8025024a07040cd844d07f2006c09486c9073e0b6425680830a361b844914129857619842b7802d024a116c090844d07f2006c11089d9132e1b7c4e28541019e04a41cf82d91246020c28d4129938a049422687df07f204a412c82dd1be604ac6f1425987f207b41cb88ba82530fe47928e15021204a445d81ed1edd088615d86610ade00b4092845b024211341fc801b0dc20fbc4da854106a6033c19284ad1e4a0964170822111b912b615d86610ade11341fc801b073e0b64041851b12850f060128125003600b41e0842b81aa12f410f441b8cea1a4c0138782843f0094092801b005a035432f81c103361afc1bf869307de087c4e243c1804a07041fc83fd06ce25cc189864706b21b241a68a55100e44d42cd868d13790d660cd81c1004a009c092844d07f2006c1ac89d90dbe27142a089bd0172094c76885931d56050403e8dd486b31a4c33a812508b611341ff83f907fa00b41bd87830cbe26f42a580b920ce3b4408f835911a6265a1b3c19b07fe0fe41fe86e106ce197c265854107de19d4349802709650d9e0128125089a0fe400d83670d920f0419183d700fa03021ebc025024a116c016839d024223343ae43c1804a049422683f9003603cc1fc8ee30d920094092845b089a006c0168121067e0e34763808301823754466827b20b6250a1cec3f9024a113400d80f286cf0094092819b08b611341fc854b06ce0e7476883db06ca0d4c755899312de16243ae439d824a116c1fc802d0646419c08f88d3073a09644b780b9133d09661a98258873b22dc05c88c286cf0ffc1fe8253064619d41d24323943202e44c9425387fe0fe41fe8c8f06cd04be0cd80250382274406485411422049422d83ff07f20ff401682bb05f604844d6835304a604bc43280b5191e0dec768412f8cc20aec092844d07fe0fe41fe832514fa0b941bd916b192a323c0978c7884a7049400d802d04a6033a17dc6610d320e243604253864a1984064812508b611341fc802d024226b41a9820505c23c9408488d5044307b47b7892902523852102c44d07f2006c1cf82d90106094a0aec125003600b406a815c82ef28443648025024a0fe4017801b005a1afc2078661149a262c06a80b902ba0e34117893b02e7085c75d415d87f2049422d844d003600b409080f380fa01ea064c12508b611341fc801b005a0fbc51c86750d26009c3c1865f0cc2152c06a8a11131614b402cc0b91db900961ce817701e6083402c815d004a07040cd83ff07f205cc2df862b0cba17f46ca83c1131629ac31b830d0d5e1aa417d84c7154e1d6c3b083bf040a05f448a832309a2088449d80c9135a296c1e8816506950c8e19184a10a610f061fc819b02ee07040b983ff0b7e197402c862b0c7e03cc10686e70dc20f5c53a8221098e2a9c26883bf040a179412e4173873a03cc017801b02e608ba1d3c3ff07f2269a1cec19b02ee00940ae805907020d1e2c885fc83cb0ffc1fc842a82ef00bc0798177003606de1a3909682ef03cc42b82ad02c300bc00d841b045d03ce0ae802501e605848b98177057d0586079805902ba00940e0819b089a0fe400d81b70dce0e040b081e48703066c2a283a1073906de079805902ba00940cd8381036e15141cec661228a0fba1c0c3f902f20e74129c51b127506de0cd83f91b2a29ac357838081e701640ae80250382066c1fc80f304a612b42fe8d95036e29ac4c586370c061abc49d81e9074e3eb410a82ad09a10e9e1fc817102f20ab41e082151eae381404f8e64836f094c07985a7095a00940ae819b00b217f42a1866903820ffc1fe86e70dc2263c53a90db13620d3c25781b7074d12be1fc8fad042a085c48782ad127d12b60cd805904a600940ae854507de19d42a380f307fe0ff4013837b095a1bac4c584af042a085c19382ad127512be1f7844d07f23eb41ed834f1eae26b426488d2895b066c1f7845b07f200b4284863307a2048c3c489a487df0fbc52286e114710fbe37586e314dd0c9e48086eb1215094e02c815d004a066c12985450caa0c9c1f78243049611ee48086e312250fbe339815d07fe0ff41d2c02706f50c9e1298655004a05742a280f30b4e01640cd83f9064e18e465286c107460842193c6550ce60ffc1fc83fd06f61e0c121869905de08547d6834f134a0b4637189b484a703cc2d38253064e0b6c168815c864f057422d844d09f213fc2a4425381e601640ae819b08b611343748327074a15244c082530bc217b426384f913d90e961fc80f309fe0e9487a8976874b0fe407985ed1b25) (ReplayFast.packedGroup 6 0x2ce02c804f03361ba4059895b119603c4083c10703ca28c2083c5a7120200bc00d8857098e08b44c0821d146903c61da819b0dd200941ff83fb145e215c12585d71462260432c8a35056e0c34502866f0472100c4f2850510b6418406d907a8167016402784ff0b2e009406380f10a0602ca078c02308a602740128a2f09ea0334367895f08062552066c8cf0806230a063c02308a602744a886cf117d02ce0118453013a0fec05988431166071c061cd490862353a059c3fb0d9e20e445584e903ba231c61e8c3b1a92037421885e8809f066c373802308a6227c12c862d11aa013c4d6869f154e02741ec84d304b20f4434f8a5b0696055c367404f8c5a066c2fe83d90dce0d5405985d103e6031c1ee8315061a13444c580c3009e0b7c526893b054e180c26982611ed5031e0cd82b911aa03340cd82590bfa45e42b18a2701be0f641fd83ff20be0efc06383b7054e134411b86f90f0e072c1ef40cd8bfa07cc46a83d90046114c269809d0d9d02ce15c83d903361b9c2fe8259018e18b446a83b7062e036c05986f9019308cc0cd83ff07f6176c1df8239046e134c15384d0818f066c1ff83fb0cde19c41df8a270bb6158c17e86d68167066c373862d11aa071c18b8355076e1e1c1ef406383d206c202cc059024a006c01680630166215c83140b380c602bc1b6819b0dce0ffc1fe85fd04b2130427b84df21b6219451389ad062e074c06e80f10e4205f41e3862d11a9018e092819b0dce0f6422d844d003600b42a880d5019e215c2fe825914220b742638533077e0494226801b07f6140427581010716289c20e807d018d0166092819b0dce0f64012845b089a0fec05980590bfa018c2a88a110a663b9c7778431017312841c54063833617f437380b9019a137c4c584f7144e21940e980dd020d01660598857024a016401283fb019213fc03180fda2423482064c857024a04ac02c836d03361ba41ec89191da63bbc1d4802503360ffc1fe867f21b6195c51885b11de1018e1b6819b0dd227944bb89dd0a060c348c584e910a21d8c4f081d321ca018a059c12508ba113422980b3057603f4339812b00b2196c16080c90f0621ac2ea81271232339a093c44d024a032422e8453058219cc15d865b0f0621ac2cb809481fb066c37383d9004a17f405c80cd142202d42e880fd0cca29342018501071503f61928259024a0f641ff83fd21b629f41728285075503361fc83fd0183199c26540b9868e066a059c12503361ba4059805900f6140c4c080b9140902ce37383d90bfa262c05980b90ba213dc508407b86d225ec059885480b313d407e402583360fe40e08025024a01ec02c81270182033409580f31b2a04a453a86ad1dba13d4191412980f6066c066812903ca009409386dd0772263c529830d06ca04bc43481d301661a1c14b412f80f6066c02c80cd0382140c0794129804a049403d80cd018204ac09381c103360fe44ea89731b2a1ab476e80b30172213427e89bc81e719fc4ec89d50db62712066c0cd00f619cc1ff83fd074a01ec32a80c1004a049422d844d07f2006c01686c10d32048403e80f30baa38540988de281e73b4474e81351ba9033603d865501820094092845d089a0fe400d84530d921afc43580f28183049c03d8025024a006c01680c080b301ec42b807b004a049400d802d00b2030683180d480b3070406680c112e6275403d8025024a066c1ff83f907fa04ac20683a921b619644de853300b1033603d86550835030603d8025024a116c22683f9003600b409380cd09fa154406a80c1004a049400d8127005a01ec06684fd01aa113422d855107f2263c50a80b91dba14b451e82dd073903360948025024a01ec093801b005a033409583f9018303046ca412b88b611342a784f50aa10306012836d024e04940e083f911ae0f5c1d78289018104a60128125024e006c01680cd038211341fc8869131e074c05983651da23aac1d4875d119a1bfc1ce412790ae01ea064c2bf22d60b0203dc025024a066c22d83f9005a05cc090807b025604a44d683b306a603242fe8a6b1b2a08843568127015e075c0a781091d1e2352064c12b004a05cc09489ad06a601ec016812508b604840cd83f9019205dc83388d50212324c2b7812f0cc20572094c12b00f608140948367057619842b742058256066c373802d004a049422d8173024207042fe84c704420efc2e285dd14a60e9c1f1412b805a0094092845b02e604840e0819b07f2274409589d5058a365435486ad0dca27142568629117504ae0e089d100f6009c2b7865d0cc227241e085eb0bba16aa094c025024a006c0168129085501ee0168025024a116c0b981210382066c1fc820513a2276436c89d5044204ac129821f00f5094e0e08205025625cc4e8819b13b21b644ea83ef004a049400d802d0a8203541ac412b83360704102822113a2276436c89d5025204aa110c221004908160cd81c107de0964102859104a6087c1b34253805a0094092845b02e604841fc8221025201ea102c19b04b207041f7802d004a049422d8173024211341fc801b135a0d4c0138177025e05741cf82050961057609283f907fa057432f837f099504be012812507fe0fe400d83fd005a04bc2a0837b1316035450880b9191d05de012812507f2006c01686c9025e15044c580d51422)) (q (ReplayFast.packedGroup 6 0x424c0488ce08193032443c8361123d03261ba835f1109022e0118453012e1a5c465893112b6296c04589a506be33f205ac3ed03de079c44a8277055e24c41ba89ea8167013c314804f0062066c37289c501ba213405a8997037622ec06483bd01b60ae418f866b05da439405940b58052013c05a89d881bb066c01886e5009e271401489d9037607b40f982dd0cf2016205ac58d0eb902ce18f80f480b300b422d8123009e22ec4cb868f03361b944e28889058a0cf408487750eee1ce40a88533137a0e5c1de82b9019243aa018c04f13a200c422d844d0046114c02c81f51496079c51c8a110a92235404b82a90a56258c0458d0280b3013c4e883ed005229bc13b889f055e0aa449d896314b6084c4d64031809e27444c583ed0062227c13b8373131600bc00d82af056224ec485822700ee083c701403183e2219415782a9056224ec4b1890b06e208d411d4029809e066c02c80290db22744018819b0db2262c32682af05520ac449d896312160dc411a830f041e1b14166408f8aca06ca041c98b005e006c0118453055e0aa4158893b044e02640fe89631216083c1308f53011e3802018c059009e066c01486d913a21b2c0138697005e006c01880b3135a020c1c98c9701ba0abc1588665127607f41158988810700c415480b303361b644d6896308b6113400d802d113e048405a83911276020c13080770b221f6205ac89f055e09dc109893a81670c841e2837d07e100c60cd86d908b600b40dd81ef03ee07d446a811f10ca227c06d8031135a0f141be90b280631a2c1b0833d0212064c3bb855d0e72289c0a8853309be2842014c19b00b21b2c34b84a101c2285402789d501660c840cd80590d96009c34b802507fe0fe40148023005a141c2018a530cca037464b80b503ee00541f883070b8e0df401840b59146199450a8321003600a4011802d10d2033c05a8747220a0df4618803081c302cc02c8a6b009e27540cd86cb0d2e292c45184f30a0e0abc1588277127e243c03b85ef19d5037622e845b06020f1407040b381e20374530805914d60fe448780b30bca08dc079820d0b8503ce4c786471282243a078c04f0562275206ec05914d6263c323819b0d961a5c1ff83fb0bae0ba44878967046a424c25089f480b31b2c0cd845b089a006c229802d01e2016428284ff09f221a42768a3d10ae28542a48a2b0ad6263c069855701ba02dc18887db1dda1efc2bf852880b30794078805913e903c60f2802701e21b2c0cd86db01e628c427a81290a0607944c284ff09ea006c01680d309ea282442f80b713d20fe41fd912681e71a2c0cd86db0cda009422d844d07f2006c016864901ee141427f84f910b613b442b8a050a9228744c080d3094a02dc0798eef0d5a21ea07bc19b0db603c407b812f029e281432c8cc6829f009c07886cb09ea04a427a81e5029e0ac447c414f92f600bc00d8249045a44aa097c9e509ea277207bc68b03361b6c078866d004a100c07b89e4825319cc22e845b003600b4281865b0f061a941e2837d192e033c16040f7804a100c254864907f2006c016850310ae13a4428897701a6278415b80b7094a03cc07b87b50c4e441c2d6887a81ef0c4401284030e0603dc157892681e70adc2da85a921c2260a078c6cb009e00940cd80f309ea26f404ec1e509fe272420189b8809f00940cd83d9009e1b2c36e80f304b213fc27a81e513ea28542018a52809f013c53a819b01e217f41ec8a6b0632027452980b914d600942018a15196e201440890c91d1e23646f389b10252137c51541298cd6037c3b7810783360ffc1fd82330bb60efc11c841d09a613542aa9178813b013c0788a6b0632066c2fe83d914ea041c1c5812909a217bc26383bf025e134c1fe802308a60fec74788d9013a053c20e8a2b0ac6057626e82ff0dad053e1fd808b1d1104be0cd83d901e2013c53a84c7077e17f45358319020e04a4268812b07160f5455386d71d1e1a7c2aa856311b226c451583b70572107406f8612825708dc11a83bf05d2134a094c19b07fe0fec2eb83bf025208e415384d2825329ac0cd838b07fe0fec2eb83bf025604bc0948a14825f178c3228683100a43242758a2b083a0c2c1d8412b94d6066c1c583ff07f6175c1df85e30cd621a40948a150386204428583fb0ac604743ae88d90bf626c2094c3ff07f242aa083c0f1033612842fe40f183ca013c529802501e228f427f89f5080613d450a40f1809e29d42638a610cde215c4c782b7061a01644fa84f9142a02cc12584ed0a0a18ac5158869154e03740f08967167e0ed411c91228167263c529802f0036243c116821c80b3215c5298025005e006c2178403142a1964125822d05b5013e0cd86e900b2013c05980f10cfe2a9c315824b020d03c60598059009e009427a81e509fe0ba409384e907aa2a9c74786d70c561a2434f85550a06092c07880cd076e04ac47c8a0d10aa2804094899e8257100c4828a4910be28844d48129862a08dc06e841d0572184a078c8f513ba27a442889e1133627b418a82370c96037433884a505720ecc11440b380b2013c01280b301e213d474784ff03ca049e4fe8a5908062862078c19b0dd200941ff83fb0cfe256c08e83b5143a19c40838a2f10ae092c2eb8a311302196451a82b7061a281411c840313ca141442d80dd225d) (q (ReplayFast.packedGroup 6 0x1ee124802f0036089c03d8d1282bf0924017801b044e0ffc1fc91c100c50576784801b005a325c0af81f7019d056610683ff07f2262c10a91c114990546158801902a23af448941518032066c0a88901004a00641fc84a111ea100c2c8914b1209038e1e480e3035d054636f80eb1215053e42a81dd137904ae51c825d12b5013e4e2895b0d9e232a014c02903ba077c4e24029909a078c42d401980520ac4027801913a9036e095891d01b62352095c91d1472219446a81cd221103660718462805300641ff83fb121e0364529812b0052358c2f085d314c100a606c8a53005229ac487821510ae263a095c02914d600bc06c801b139d036601481e514d500a602789d50552013c4ea802914ea0f2c33a812b121e0c7433583ff07f200bc0118967046a379c4b689b10c560ae41dd85c7055e131c1068f93048e298416985e501b2213c128412b921e294c0958967046a139a095c04f0552275206fc13901bd04a622f84568183052c060411f88de15a208ec46f06b904261fb81b4820f11bc33140b18cce02c207bc36b161102d601980b481eb00dc2cf40f383ce0b22078c477041503be23a8b9481d7195466340198d4e0062070c4690f49037e848843e81bb11c40cf40cb8066471a060c46f215902e623787dc816f11bc3bf40b5850647ca059c46f23ad016623788ac80630fdc8d04019816601640cd801900621a5c15883cb004a11341ff83f9005e006c0118453055207f404c84a3085e02444b6862b0b7e08ac53d914081670abc02c4031894201641588030813b08dc849403180320164014819b006229bc28389130c820aa44b58235212500c602c858b22a1006602c8029004a006427a81e509fe00c4093406384222414474821711c100c6663862b0b16258200cc059006200a40cd845b089a006c229802d00c6027416180b3148a006428284f910da13b42a48a1901a602dc2b5852b1d5e15f477640b387961b4c663409d80c6016415481e5004a1134017801b0046114c15882af045601fc04c8857012229ec4c24063889a114c44140598052013c01283ff07fa276402c897300c6079426380c9139227344268311013a100c2ef89bd0cb2436c125899711e20d6c11b85fe813b013c031809d138a0324426805908b611344dc84f90a92077c05a409d80c6013c045c4f5137a02740124063809e00a44ec83fd07f6018c045815d1381022e02786290116013c4e8819b00b225cc32683130dca2714250838b117613dc4de84c7077e10742f1830b086a1a0a045c19b009e00c401489d900b225cc32689d10dca2714031875d09420e2c22d802d109a07a404588bb024602cc0e290fe8117013c3144063809e066c4e886e5138a01644b9864d005227642aa85630ace270445d80df0116265c347835b00c62134059838b01821f6c05c40c1809e274418987b9226a076c05cc4f3137902ce02789d10626022c4cb80df0cd6066c05987bf0f7a1dbc407812b14aa178c2d540b3809e274406f866b0052276401284d50862041c4db408b809e00a46f389d880c7013c01489d90336274437289c50ac627042b388bb01be155402c8973062619ac15b84f7137a1f6c30f87b90f7e0c143b784c70b9a0efa02cc029009e276433a819b07fe0ff415d885713a2190437289c501162224059878321b61a244cb82c50172270403185550ace22ec02c833d01be06f43ba884d0f7613dc3ed89bc80c7013c01489d90062215c4e8864103361b944e2808b05ba030403188ba81830ff41ff8029009e276405990db10ae2744320819b0dca27140458889030e06fc02c40b987fa0ffc014804f13b202cc86d885713a219040cd86e5138a022c44483fb023a13ac45d8059037a2132059c04f10ae27440cd86e5138a00943338665137a272420180b88117066c05c804f011626f44e8819b0052276401283ff0806272426386650b820efc10682230bc6134412e894d07aa162c36b408b87f20ff40658543018100c6027845b089a06ec018808b0b2e271406480b30a9e215c05a40b38062215c02780310116165c4e280c9037625cc05980b4819307944e4802509fa26f42018505137102d64b981e51392009400d802d109a02d44de80d30a56100c05b89b909da3bbc4e085b504bd02d60f289c907f20ff432c84f90996092c4dc80af01de23c2059c04f011600c42cb81e51392192401489d9098e273422d844d0a9205c40ac84fd0cb213e4469884d049626e44cb831111e2179c1ad82408117165c01383ed07d600c419686730052116c226802f0036008c01681e5055e0aa4158822b0ae60bdc059808b03ce02d42638a5b048e048c18480eb09c6034c2a48182816b250c4c9837101d9022e22d844d003600b42a78a290116296c4a188a706ea03b2045c45b005a0484064808a816700c40f283ed005e0abc15882f70ae6006c11583eb03d607c4018845b089a006c016811f03f6153c85984fd01920354045c0ed04fa21e2018c19b01660fb401886e5016a022c06e81f507da0fac016845b023e09dc15782a9056242cc064804d01c2252411a88ec81c30384470821311c9038611a8d2f021222ca045c2af0552022a06ec02308a6066c01886e5016602d404b83ed07d61904012845b005a0abc15482b10ae6022c0fa811f2166032406e88ed11c22394109887481bb) (ReplayFast.packedGroup 6 0xfbc058804e80eb00440cd844d003201341ed8025003601d441b875f066e0a3203ac011002a066c00c804d069a01d4043804f07de0234156809506a2296c37589a4811b00645ff80150209013e1ff8015033600fc00c804d07b6009c1a683fd0caa090c31e82ef0d320d3c168804e810f45cc1c04075802a066c00c8027005e006c03a831b0ade06dc1f7407580220064017801b055a0cbc03a83810cba08ba026c19b002a00fc008801907fe00bc00d83fd009a151c046802903c6072c51b80271302232c1bd811b134a03140438901055a01d4498865d045e03b2062cd87004a0064226875f051a16dc6ac408d809a066c0128015007e004400c844d07fe0ff41fd802706f6361c0468f71018a37c43af8f550b6e0a32062c33b1eed02366c380110032151c012845b005e006c83f816b00ae0234160832f03ca090c23d822d05de066410a8e02811b361c01280570022116c00c854720fe00541f78693075a0a1c2d88e18809b009c00c801108b611342a5865f009a00540cd803f07fe0ff41bd856f07de13f41018d44809b075c0f188948023006400d844d002201fc041807c80230064008804d011a18fc32e86550cc2066c124801500320fbc5ff82b30d920d341c680c503c60c543758ba51316056489b40c593a2272414e8972811b01340088027002a00642b7819b07de079400a819b011a0fbc0128249005e006c42b822d1bb102364e486e314b101360138015003201342b7807511e211ec0cd4075804e00642b78015065e0fbc0cd404d802a00641ff802f00360fec32e86550cc201344e488f112e60ab42eb8923045e273410b85591ac5013600c86610caa18fc00881e3009a262c47486eb06321a04153881107ce251a026c0190caa0134193819a809b0c3400881e30032198432a865d055a0a9c0cd86eb050e24ec04a8963129e0ed43434011802a00641ff802f00360fec4e2801100ea00a40eb8895023628dc06289a51302021c48082ad065e175c4988a39009a28d432e8a31045e085c2ee8d62810f00544e28019010e01341988102809b00544e28a39009a43cc3eb4087940a194c32e8655011a28c203ac015138a00640438981009e18fc32e8655146201d4480808d842a023203ac2ad054e24c44ad83b500e9023651c85eb1f8a04ac1518930809f00544e2830d004e00641ff83fd0ade29141dc804f0c7a1a644d2834f07be1e1c11e819b07de0cbc0f28901146208543174087804e0064330856f002a066c42b83ee809f00fc0cd4011802a271400c802308a6025c46581cb076e004434c8087009e0e14153808d0cc20e24361408d920224c401383ff005e006c1fe8981044e057c03a84590c7e18f2043c019002a07fc1c786c880eb0c341ff83f906c601d2008c015138a232c1db81cb00320ffc1fc80d5069a00440ff820107460e84062893113022814186865300eb0f7c3c3823d129e0b34518820d23810046016845b0246269400a89c51196072c2298023012e00641fc83f319ee013c6948087011a2ffc151810f022206442b889311efe37e47c68f6708d201d400840d5805a116c09180d504ca061444a40d5934a00544e288cb076e00640ff820101f6031451b80af140a2604329830d069e1a1c0ea409593160d8c49d408387461b2203bc67b009b005400c841b07dd00fe339867507dd0056226801b007e01f400c8027002a197c2b782af05521e340268083114e250c4b580771369020e026801903361b7c075804d00320abc154878d089a006c01f807d113e26b449d896300ef0764109807704c20fb46f7404d807e00b422d8019055e0aa43c681210106009c226801b00fa0ffc1fe88951262256c02689a4802b009c00a4083804e00fc00c83f907fa00542a0865f09960dfc1ca86c8802b00fc016845b00320abc154878d0242113400d807d002a0ffc1fe888f133e24ac4aa804d842601dc13083ed18e60dec3ec403f803200fc0268019073600541658a04809b013400c839b002a3af43648547143101360fe804d00320e6c06a85470302197c04a8a4b0736116c0cd83cf02b61b7c34c832d010626b206ac019002a066c36f80eb14210316062865f012901ee2b78a1880c72844537865f0add013600c819b03ce07c40fa8015009a18fc32f865d0caa281442a8a0914221b7c50c8bff0562255447c82350bd6036a026c0190336009c0f381f5002a15bc0268f09012a281450c86df14220cbc0f282af140a066c50c86df1422018c0b0807a812b0fe41fe8547099501ee22d84530ae228144618a190ab63582026c019073605ac364401582a2092400a80190642291c1ca866107fe0fe401782af0b7e035a00ac025003200540a88249089a00bc00d845303fa0abc113815f094610bc12a4015803200fc2548019003600b40268f0902ba033c17f8014809b006c0a884a9003200b406a804d012a0abc0af807a812b07dc253404d803612a401680d5089a01f400c81510492116c1ff802f07fa0d341c183990242089c0af807b0a0607dc026809501c617540138c7106f5038e1ff83fd190e32241bd404d82a200640af807b005e092400d82270046114c0168881110a21e444f82a9056e0c3c3358c81013221f4026875b01c60eec1308a1b0eaa21c4149818d1ea501ee124802f0036089c254802d01aa01ec44089a11069))))) (q (q (q (ReplayFast.packedGroup 6 0x34aa0ecc051097d05b60b6828917ed03266cc8d7d01921edc42941d5a292344a0e9c51300a233120b0c06d02c10026246800882bf09fc0af41af886206ba08dc2f3023507362379154824712ac09141cb885e27ca0e4c0511a35001671381c7000a3ae20e3c4710bea0a0c45e41bd9b4236940de8d9c838b1edc667413588ea123c21984130946105409a8b96838711c46898d611aca35746b481490a22041c64887c0837b06f466741c180a206fe2348420837b1edc08f41518a7e10ec29c405584e6054450940538b6211ac37984cf235210143538256803316d401e85cf090a17d423581af00aa2c0421085f10c2a1d641e1823500a600620dcc5870c39018e246827500c506ce0d9856c836f125428b807a836b3aac72b8f571ede01147b141b38c6615aa02ac1af160212142e785f50c2a0f0c2d8846b210610843cb805100aa1d9c2c18292835f16c423586ba834f12146a08d4300c633da096c5b5008902f685d80bc81f309fc255814b02bd033e255812c811716dc0a740778c0e46dc205404580ee2114014400da06e003479c402b8b2605ac86084bd020223ac02284e5019e07ec40a802b0792022a012c0f90049067e2db80ec833733a402b8db283331e3c48341938bee3a844f340dd81ba35da0c8c5a119c1058e23f8162831b06cc07490fa830b09d413c8d58830724946a14115824a10b2068c0ab0322045439980d08303197438c86c0820b069c44b878101360f3408240e3832a25f44ba80e282fb09ec4398e970e0e21820bbc5250216052468841738b6600b20a3c0e5028d00262fa829104ea081c4c380090e2904161a286a1020900367f5800d2021058623e8087079e1b1c20c40fba1f6125c02d84db09ae03ea006c279001903e619f80f8819709ec065412d815600ec289812d01da241c4d781c9217d057e35984690b6e29a40ae8797088e44420aec469215229a20add09f04de0a820acc8a11cf9054683b893c829f11ac8998906828f33dc0c58cf481d7052c075413b8b4e242209bd0270b663ed209ac59d133104be09d8af28257126c368869d00f502962fc8291014a01da093c48d040e17e41488271130d041608290b300e201ea081c6d70da20bc43158102809f11a4027400d88de0032070c06901c1032623880c882370be408d40d983d60362091c03b06ad03861fa80e082370c0c11f4111866e1432045c08b0371043e2da80ec820b1a8c1a240fb86de025a076c469120e1f1402740eb89560a92072c18f21f9038e0ca802481b712ac21884692152277a06bc071015a009c024828505b2035c8e185bb210902fe09b80be81af0d0425b901681ab433c3ce40cd825a144c02c40bd815604c405e40c9829a112a063c2750b66086a062c0a119f9030e0aa8a22816f0cd413340b18a2e126403d40a5a2ba248204ec5f704f20256359804308fa28ec20a84a90b4e23cc05b402f805e1dea046c1311a510046008860081170044072408780221a5203dc01108c901de1388978805b17dc138802c80eb09fc8f8406385220292027c4ab0a6d013635982a0807f1a8c1a4400d801a45c2017d09104d900b68b7821a805309c410d402582a60ce2011c4030111006e2398c8a8033093437c4015891e11d42198429145a109a008c01b0336004400c8029002a13fc2798a110dc228648338bff03d2230c4aa86cf0b1a20b200ac029003600940cd801107f6165c01680230dc200544f88a1109ee21940ee80c2802b00442bb8015003213d4281832f025e23e4504814f0bda353a011c029004e004400c802309ea195403d40238052009c00c8063005a00442c885970b1600bc00d8025002200641fc83fd0046114c15380990d9220b4093896b0cbe132c87686cf068206c446e402f805a00a40138019098e00bc2b7865f0cc20c6c47c8a0912f644ac4ee402f94b227f44898a670c860272016c02d003100a600880190b16165c014802d8cba051a014c011094212a400d8025003200a4093906717fe07a40638403019a1b3c4af4029804a0044250801b03361b840168503005207746a686cd1aa500b64f88403149900a6428840310bd006e0128011002a006400d865f0cba26f44e48403094226e200dc0110052128400a81471392006c012801107f626e420189bd09be44c44e04029802a051c4e4801b00320ffc1fd89cd0b560ba42eb85db04660bcc0148d63042a0acc4b9839f05c100a600a8011011627444e48643089e006e00a8011011600641ff83f905c627442ac89c90bd616aa008c19b002a0134008801907fe0ff401f802706f6006c1f789d10d2615bc5ff83ad0cbe19844a689c9137a25cc01488f10bd608541044029809a005400c802700360fbc2b783ff002200fc1fe837b0d260eb4330897313a2271429283fb0bae27342ac8a55101e1f54319882d117615540e685808037006432a804f00520054026807713a200fc4e280110032116c22683ff005e006c1fe854b111213f40ec8203004e0dec058832f03ca25cc11688f1139208547aa4029802a013403b89d100220064226801b005a0d343608699019200a4027807d11123e541018cdb026a34a2027c015009a006419788f10192213400d81e513920044017802d0a8e215c4de8973045a034c89d404d8022005400c845b089a066c026834d004e01d42a5865f0ade) (ReplayFast.packedGroup 6 0x68600281830bea11bc21c847500ce33943828cf1023f1f043f08ccf07c2047a0b4c00519d2063c288848d008e001466b8cf1027e05a402c419b88de144c6e880cc830700146744181800a33ba0b8c3f7091a019c2348e9b055505ae0028cf082bf17d449041578c2a177437640c18a2211a41fa85f5018105560d78b0082a716c48d440c19ba20302061c5b7120d027e13f91d880ab027c02a81fb02ce11a406181c91a4a348468d842103a9030e587842f13be1e5c3c787670f36030c8a481530556358c6dc81dd1b79054e6ae8da103ba3692061c479009e2c3c21784ab02da45240618d871e5635645bc851302660572061c4ab05d6052c7a7815f1e31015604f800500ce33bc2468ced19d6015467284310556149c3ce40558922163421b84d70986476c2b581a100a9027e077809f08f2028e0028ce2813f00146718b0f03f610bc0278d9500e711bc0338d971a6236340e98d92809f055485780c2800b055c0028073010a013c057816b014607ca027c073000a02bc23b8171009e021468c8091085e348400e81531a3500160028dab013e01cc0778005030200146c7418180ae352a002c09f02ae06040b885f50306066c238848d00ce06a402b81a31a6235f42898004835305c40ab85f50302060c238848d00ce34a46a3851307ea1dac3f08d4f1aaa16c4667419b809e066c68c418381de01ca0c0c07302ae013c0c081a9013e013c6888d4f008e060c6a341a980ae1ad40778d188303055c039858b0922148441180ef004e06040c8c43709ae265487c81a8830307dc6c64157810a013c69180471b2a024421780730b1612441058da109ae055c31a84c30922135c2c5900f06f105a66fa80dc82030e1c04440dd8a22271a039c1811b66027c03981811aa101ce0de81010b2e06040db803707ea05c40398085005605a46d580dd032106f60c0804f1a4506060db804f0302066e02b81f0830306dc039818103360af20c0c171036e0604042809f037a00ac45a8d48837b027c04280570122352c1c38d54836f027c0de8047036e05c40428d470202165c0238d91005605a40648d8e837b060402781bc836f060402781b7037b346468d86f503e106de0238d948303013c0c081b71b2a011c69141b7830206dc02381f3030206dc0238d9102e202140de802b1b1d06f60808597008e17d423980670e0a1f840b481c71af906de0b885f508e606041fb848d009e019c68f8d19013e34440ca8d1d0a221e8c3f78d211a4e173c88b4195887203420c0c1830302027c6a741818302060e0428cb08303015c6dc41719b7e013c69280471b2e027c02b8d5280bf11dc291401d8dee007402f4055886e265424785a5004e01520abcddf085101862be8060809f027c0ab804f010a22d46aa85c91aa2032c6a1405d887201720abc09f009e02146a981571aa2350414081a682af027c0278d5102ae351c21c8cb311b6352c2d381490305055e027809f1a9202146588d4e827717d40fe40ed8b222122057c43913e5028e0e5809080bf265437b805f036d017602481e1096a239a02ac7e923cd013e027805d1b2e10e4068805480bb01740278d95087202ba02ec05d009e02bc21b84391b1a364c0518d6c815f02bc02a40b588e609ec107405d885e013c02e80af01a2365a057c4770b2a128c24784c307ca02bc2fa848d009e03446c88d931b32363436680b50b9e35f430a81710fde3b5c37986a7219a35b2068c595098611dc3b484b9109205142a48171030102be2ca8477009e36543b484b9028a2f842618719125a15240b883ac80bb10bc02ac04f00aa36ac6c78daf08e6165c23a8be101de36b46d4911f0902369c2fa86cd016a366c6c083f70b9e0fb424e86151a6a1fe40ab87171ae207fc148848680ab065402a8dbb1b720524238804f00ce17d42cb8dbd1b26041c23a87c1223e1c146cf405580aa36fc6e180cb1af101560ca851101da0524027805d1b2a37042cb84750d9a15e488f80d11b4234ec2e780af1aca01546bb40af91b6456c5778c1702ae20b46c386b1182901760ca80ed009e165c02e85f508e200cc0a4801b015e019c23a911f0386236c02485a711ce249425481bd07ee04ec6bd419581da36cc6db80cb1ae503b602783e508ea365402ecd99019635b2027c08501c6015c013809118ce10bc2cb8db90416130c6d0848f116a36ac0278db306f2135c37b8995034215ac3f4805c809f05246e0848d0d9a14442bc804f01da1f1c3e085df0fee1e9c900861a81ab281c21880d482a7076475340e380ae36fa00dc2810b66006c03c4025832a0a64071815307da00940fc419384ea064a09dc5790d5a1444245806703fa04ec29a420f8bee3a84221420b886236e2104c143106505ae0b584bd01e10816218807483fb0cac0fe42039a6610c469c41f588d607d4203420182de26fa0fec7e122c107de02b809f1a91032e2fb80ca827b35046af8d69027e12ac0fb408d827a02320fdc479171507de48381f58f8a1bba0f9c09f1a8d07c604f8d1083df36b46928d6701f2362201fd19f007e01ea0f6c7b7219904de8fc813683d71df46c041e98f6e1bba0e0cead1d663aac0e08ea483cf3dec7ac8ead01f23dc200dd071003505060a082830d5e1eb20f2ca2505ce199c20c41e18b7a236a0eec5b7199d069e6a481a71a9d076e6ad8d1309b2)) (q (ReplayFast.packedGroup 6 0x1ce2fa807280b30014677805902d61b3402285f5091600146758cdb116a33942e78615035e06546714059800a33c4028848b00c2164423b857d0d9a063c0dd8555000a02140318cd905ea3a1c02c91770cfa3382039c5cf035e1852031c57d0aaa0ad48a8882d02062c4c38e86e7163901662be86cd031e1554042816520a620b415a8af303a2075c54180d917c901460028cd72292344c03980510c420164031407380123472028c051116a011423581c91a3610846904051808a22d40288eea80b3011402c8ee480c7188475d4059916a3b8476d80631d8d014677d843100a101160048dab0306002c022862117f2361c6df8d231b2a36e40968d76808b35948a48182803b10dc00e400d8a2e162c23c849107ca05bc64c81b909c206ca004c00d001204ec8a48d64801b002409d9149001600340dd8525008a03bc6898d5b23f204f2022c08b0bea11bc004813b2292002c246800d08f2019c0228ebf031e01cc75d83f508a201643e082311ab101ce21c81691d85011604585f508de002409d9149001600340dd8525008a15ec03984390686427c3be826f012a3562039c00902764524045848d00ce01646ac80c11ab50166006857b001204ec8a4800b0efa076a022c009027645246b040098276002c045800d037611e4292800900b2010c21c834301de28ec20a897f0efa12a42d381251b060114237809d0d663bdc0168ffc808b04ec02c80ef0012149400681bb00160d0c3be8d83008611e421c84150b4e022c7fc80451de9016609d808b08f20164039858b223e36542348da1017636e2039c059001236ca02cc0090276002c045800d00b216cc03980db01c23bdc35682631d91038609f80cf095603e404e8d830efa3d2206dc00b20563b7c66780930fce360c843877d019a3cc2039c0590276002c23c858b223e01cc68c813b0016072404581bf1a3501ce09d847921ee10bc2c5911f00b2022c246800d00ce04fc01c80730a4e12ac3ce81f505563692039c13b08f243dc217858b223e01642d9800d1b3201cc049877d1af90166004813b2292002c045847900b243dc2178d930276002c045803d2106036c3cb8efd0ece077206dc00d027e12ac0fa8dbc80b317d409b8ef32096409c356814e801300340c7857b0276002c045848d037611e4292805908720d0c84f877d04de002423785f502d202546c540098012149409d8059087200340dd800b06861df40218479082a169c0458d87008a35da004c13b00160164691813b087200340c785110016022c246847908de05a40048ece80b300340c7813b0016022c246806700b214446918d1908de17d41fa87a30f9a0374693405980b2003409f857b0a2237040cf8d9881ab40c47f2903300c6408202cc00d027e063c288808b091a03743e687c3138601646ca409d838a1bba045c13b001a02740dd85250016022c09d800b1a4a003409f813b229202746da8d670a2215ec0878dba813b11e4292809d001643dc69291d51b7e370c217813f007607d204ec0ef1b2d022e6da8d970af610e41a18dbf0efa35e4237809d1b1101562d98092809b04a42b5851f0d3601ea006c08b009a0032028c4c51d9901360268511027607ec0b380511a4a368c6df816d1b12052c35980db01c2365a028c04d027607ec0b38055024e014409a8d231b0e03540c48d94826b173c288848b0276019c23785f500621fbc30a86cd02da362a093c13b02da35fa02ac04d0a22122c09d81fb02ce019c02a8da11a361acc0a580c11b1a038621c815a80ab1444245813b02ce019c02880e11a4617d402a8171024a25fc68c40e180a2122c09d806701aa052c02a8d95008632bc69d80ab0aea0a446bb40558b9e144423785f50d66324401887c10f3a1fbc29d87430845013609d81fb02ce01546ce8d1f1b6a014406a8d910086062421c909f12fe32bc6c1826f024a44340268db2801b022c02a8db11b7204ec8a48d6308de07ec0b3851101c2003477d8ee907ee049c765400d827645246b181fb01c209fc3598511091605b429280f90296003409a902f08720a82006d01f18c2003209ac5f5027607ec07091491ac609fc359851108de019c64887fa81c31444245813b2292358c0b6846f00ce406c80885f507ee1bf43a98b8d1fb1022e6a98d510bea123409d800b2292022c2178439086e07046a380e11a521df40f3805101aa358c07c8f76811704ec8a4800b1aa2354c23c806d21ee022c0cc848f025606440d08043026906862fa846f1f0e04442e186cd14ae07f20c8c13b2292002c2fa846f07ea100419b8190833304ec23c91490016022c2fa846f03420fd42008f5d065606640e041a19a8e04ec8a48085213e09bc0d3419186561f843c78ccf0321022e2928f5b1f323e6c758846f0bea1ab40458f7f008610541a185a71ece14bc0168d8283233e1c4838eb682d3047c3d380dc82af1dac3d188290fde055a09dc00502d2338c6158cef004e060c67585b1027612442c581a30a1e144c66c81a10fc21e6c155819119c9068e0028ceb030605a467185b119de0fd42fa848d08de019c3b68767034104ee0c1800502d2338c2d883f519de11bc674813b19e106866778ccf19e1060e0028cec82d30014676800519de03bc2fa848d087211d40028169030614440d0848f17c237fc3668579023e1e9c3d484450abd) (ReplayFast.packedGroup 6 0x22419d842f13a63522028c4751a8e350c13d8116809f3c2c6a440439a9a144423985f500ca022c2498d550d5a1b342bc87f500b6352438287e1219a350a020c125041220ec0bb4033892632f2016cd530b9e353a015c51108de324408f4029848a022a000c0010221003619a8118800b000c6d64001800a17d40008029037611bc292805901de003484f804d018a09bc2bd8439012900a60058029000a00042db804501f2033c05d877d01ed0036005852f06850016002800d008632bc045400d81160014000846f08f232bc027804102da00ac00680ad00c2036c35981270059003623785f507ea12ac01980a5001a029c359814b09121444035844880670fd423780f90186360c35e80e0805711e4002816d195e01040278167000211bc04e8067021a040c02885b707ea122428886b30325001600080f7005600cc02a86b30a264524002809d015a049c075400580660014000802b0066015407c8058806700ac00080f70a2601ec0059149021600cc09984ab02ba1ab4042405582da02ea015c00101ee149402a802b031202ea02ac00b068500ae00086b308de17d484f826f0c1a000409c86b30086144c034846f0fc21f9c06f8c91210e14f4254841300a900160b38044800300045fc8002800300a400280c504fe000c45a80d5000200e2014d1490145001602c909f04de452400586210de200ac06c800501ca043c2d380c1005102760198167013904760f48798816301bc05841198bee04742898118800b00140ac40c5800a0312093c0051cd504860028d0882230014685410f800a3902086c0051c85042e0028e368207001471e40f7800a33d2072c0051cf903860028e6e81b7001473840d9800a39d206ac0051a0102f60028d028177001467e40ad800a3992053c0051cc102960028e628147001467c409d800a38e2045c00519ed02160028e5e80f7001472b4077800a3352033c0051c7d01860028e7a80b3001467f4055800a39ca028c0051c7501360028d04808b0014679403b800a33ea01cc0051a0d00ce0028e5080570014733400f800a3432006c0051cd1002636684890afa1842001c0051a0600346d580031b36315462c85191b52363c218801906760022006c0050006366c24283f71a06124c08d85771b5617d42c58da71b5e1b3465e8da90bb2173c53186150fde1fcc3e7800d0f461fd42b084730026061c673881b20dd0036002858b0006340c249849f1b56366c6d784851b4e1b346d480731b1e01bc287807b001a339c8a4873f0de100366d585f51b5e162c6d386cd0006366c2428da90b9e18543f7870900e6363c0238d1d0b2e352c085803312e235c2001cdab000a340c6b885f900d627bc147805b0056369c244800d0fde1fdc384874d230a357c8a48ce708e609ec134826b0006003c19989710eda0494086850f1a6a42740908d4b015a042a015c00518c6340a006c0051a0627bc147815f1b5d002667391491abd001601d8005001200ac022800d095212f425c8bf92292018c6c18d911a3e34dc01c8d60801b00242c8804d08aa0024002847f0c42452445a84a3085e00ec0158c5f001901360028009007611fc01580450a9615240bc86a71b0618848a488b51b6236446b082051b39003601d800d005601146d88d911ac2317400c8d9c80770024002847f00da161428b849100f62fe401d89f280730b1c01c80bd14d100ee00e84e100a2240a00ec04d00f50016015800519d2002423b800d008a001400e90e300760164675843100a9016600480af0145015641280530f3901460438196807700140048477003a3392006c181001222d4004802b008a003481d90490c422fe48a490291b063f2421881a51ff5003600488930c42365c006803b1a49003602291490c42018c006889313e610bc6cb91f908d6145c23f806d092201ec2f9858517f2021416a8409030a1e5c3b386070d4e240c25d84e105ce15b47ee803f049e03da004c0091b5a0144004800519cd014602891490139014601580450012369c62a8c590b1611e488f80ef21ee02ec6d4402b8056002c028402b801200146738051008e122c2aa8045000a019c042805f19c633bc66c83f508d617d4015851519b61e8c3e684fb19e1014603080590aaa011404280a500aa10048a48bf900c606c407280510b2247e42e18b1b03c6077c58a84a714ed018e2c880d880a3029402280a7014a34a4072805900c22fe48a4805100aa00ec022846b07ea122c04589cb2132356409287e10f1e16442db807680ab0154052806100b2155404291490b22188406c8fbb1eae3ee40d8806280ab0294030805900a22fe406a8621008a3e1481a902f00aa403206ac05900c22fe410680a50aaa02142c88621116a03640d880d500c604440da4063831e018a06ccbf902c502960308059136609bc0b7820111fe07ec06c80db1b32356c5fc8d7d014a35b206dc04501b635740008d6281b7011423585f50b2a16dc06d842f10de24b4254860b214e29a206dc631008903660fd820111fe01146cb8d671b4636ec21884c51af103063a0843c80c3016403091490012352c6d68daf1abe05b46c080a51ae102ee6cd842f0032363a04ec0091abd018603080091b59018602c914900a2122c02280091b5e357c6d480610b6634d404981ea811734a404689ca80b30024002805919cd))) (q (q (ReplayFast.packedGroup 6 0x25c4387870d0ece421c011401781120022006c017001a22d46b840179ade00346b8803b0002337c6bb85911aea146419d8008801b003401d8c47188a000466f8143017e052401480251a2900360008cdf001a355c01a8d771af211cc00d8d74801b35dc6bc85f50002337c23980650076124c0378c47188a0034004847500ba012407784390a32021c6bd8d73197a239c2bb86ad0d9a29cc2548460801b00ec0008cdf1aee022414f8c630339002e366807a8003452400580010926005c0068dab1aca348c6bb8bf900c6109410380a11b8234ec0468029058e09c41ed833501160ddc223802e802f4524005800d002e002401f8d651a4635dc6dc80190b6a241a00cc00d00021e3c3ca907504321c7c8438db30102013c0288123003100fe0068dbe802f000400680a91b7e0034292800b1a4645246b28001213e0a2405082c703ca124c4bf81611b72046c2ec8da10b9e2f043588dc0801b00040068017213e09bc002846f1976002c14480a10d6600fc014834301de02a404a805b00d2367c6ba807d1b6101a62fa86b308de183405c87e51ac235cc39e80c680b7359c6bc81731b7500fe0008c0f001900f62d18028802f1884006c001001200fc00284790926002c8a4800d01421df40b68289005241bc00c80131012025c1478187002e10bc863857700d21f2407e40178e5a344c3a58d14801b00fc8a4800b08f20014004834d03de00342fa86b308d60fd401e85b701f209fc04f91ab1a2a1f84217806b234e43dc68f400d8002355c6898d6904f212ac0a5811d001a00a400b8d2a807f0004004847f052a2fe40508425005200fc009805b00fe0abc12291f90b8624cc217806d0d5e0f6c03a8be71ace358c2e78d5c80db35a40d28d7a807f0004445829517f20284212802900c60064036847f092600fc4048009054647e42e180991aae35ec0498d14813309e42c74095808a348c68e8d151a2e346c028806b0bee073468f408f8b460022045c131066a02dc4dd402388de0544011860e810312445f08081010a000403b40858242015c004408388ee124428b84f909da06cc2a44037806e0022040c0270e01019e2fb91c480b3003c02686cd022100060008120803306ec07b849300b2002400c806719b211e48638069229234ec6968d2b1a7a080c3f840678032016400481bb1a76019c044406980b6204c87d83d301d2023a033c0f701f6080a00cc42f00b200246198c37086e34cc69c8d3b1a7a022400c8cd9229234aa02cc47501ee124c0dd805900b610cc40983d313a6063202ccd331a7634fc23a80f7037610e402380ef12660d0c69b8d3d1a6a3364032802a801300246cb4043892621ba004c0590012019c631804280cf01640048c4f0e01010e6c6848507ee0164004804300aa34c40348d991b2a17d4249802d00de00a40cd800308ee145c4f9801d048a004421784cd09c2364c8b689030a96173c20f84ef09da1e843fb8b01051e202400f801300c20abc1cd80f320de034c0bd406190021dc202ac8971bce073a021c58b001336446cc86cd00aa15dc02c8493001235b42fc8d910fea1444021405580b2124c0048d6d0bf20264033802900aa36440378d95055204ac6cc8d930d9a15f403087f517ca075c001851507b62bcc69881651af90026033802900aa364402c849300de016c6c68009048a04ac6cc8d930d9a15f403dc5cf182d002602c805b1b1a019c0148d91001201ec67180630efa000c6b68d95018a01f603585f9039901ee6ca847300ca016402d8d8d07ee019c0148d911b3216440018511234e1f0405940679b2a01546c88059092601bc2cb90c7025636642178d9300c2000c4ac8d3100d214540338473082e338a033c0590926019c04c828f02be1fbc45a80311b19019e02c804b00b6202a030c6cd0bea1224292851108de15e43568a3f148630640ab914b1825015602a85971b2a119c6c884770006144423c8ce300ca12242fa805500c2363464887c100621f346cc80c901ba041c1f6860880c301644f78813225a0a3c0c38d6d1a6202fc0be40559b2211dc00185111b2a17d402c8493005215ec02a8d8d00b61fd43668d9880ab11dc0018d91005211e4671851100ca36542338c910f8202cc6cc40098012010e2c880028013162c004402d835a451a004cd310a26002467180291b2212240c58d9901ba1f343e180b31b29002669880290b1636440058d1900123662014cd511aa630ec61e8029085e10e421b8d471a92353c00c833b1a82452466d40299aa6013c6a885f51a9a022c249806f1266352c288804319b611e486385771aaa04ac36686ad0fea004c02d906f1f6e35240148083005a309a027cd53009e336c0218d4b13e610bc0458477016217cc2c385171a86015409280611a8e00dc6a8827b23d20b3a030cd53009e336c02180af1a9501566a9804f19b6010c6a589f30b0e145c0458477092603c40dc8803035a142443f404f8116124c23c804f0102104403e404f824a022c0288d291aa6350c02a8187009e351419a806102ea344405581130e6a1d443e991491a810186005817e809f11e46a9808b044a27e40bc8d411a22352c6a8827501ce144c23787350e6e1d44084804f11f5015604584930136025c00982a320dd014623c84930209010e0458d51008601046a7805100aa03bc6a340558116) (ReplayFast.packedGroup 5 0x3400285110032122405a401593de11d400a843304b6447c26f89570289006600b800d000a00946e186ad03da041a001c017000a000c6dd80190006008c013802b1ace0a042d983e91b85009e0008cef004b003c0138143017e05240148c6b004a3492011c0030056008c0a1814d017e05240148057001231ac6c480d71a4900ae001800119dd008e006827b0056008c004402b80320cec2d883e91b49008e13d80190a2211bc0018475009210e420a8da30b4e0fdc241820e8033000c00d8db48007005c00d8001000600646748d9d1b620cec0048db7008e347c065800c8033003c249811b0bb2000400c802319ca10e40008ceb0b9e005c23a8003001e124c00d84a3006633c43668a630055008e00b801908ea122400185f5001e124c011802f085e3694366811f02d21ea40c38f750c3100be00c802300ca005c23a800308de003c249806f003610e46d2812b0d9a047c4fd91a6804701940118439002e11d4001802b1b79008e03280170006144423780310fde1e7464887c108ea003c580828f1012004c0258825085e239c2548ccb0079006600b8003001200640448387053500660048489000233ac67280730d9a33c200bc0230032003c147800108ee24cc2c8911f002e10e46728ceb02aa0022011c0010045006600080190047005c6774019801e006401489ef048a11dc00d806f092604ac0118017801e24cc2178439002d008e0008ce919e233ac672857d0b22002a00cc00f003600044f788090086012c21780190bea008c6748cf119d6339424486cd0b9e1104412402388ee003c02b808e803311dc007800119de038c047400f803601340008077001e008c05e86ad0af200bc0048037010a00a40a18018805f003c01180bd000201dc0238045019600ea011c023005e03dc000807708e6006c0268047087232cc06880450146051c14080fe805f008c23b800f0072006c026800100ee0024042833b005206c40a380d50afa16442478111119204ac15a402388ee00e4007801b009a000403b8071022201642fa8023001200dc042833b005203542be81410b22017c24780bb008a04ac0b2812e8047044428e8039000201dc0238cb301da011408a80a28033006401d401b801a006c088800100ee03bc0048091085e0204027800100ee27cc05e814304f6045c01c401b8036020400680ef04f6002401b8089085e27cc002804100ce370c08b8dbc8037006c23b806f0a2e12442c3801d099a27cc0008ceb085e33bc077800900a61e7420f8c6319c9006e0008cf1000a000467580ef0d5a11bc0008cef0102013c00481530fce421c066858b00aa336200cc5f704f6)) (q (ReplayFast.packedGroup 4 0x1e8426787f70c2e0a3c404801300420034004846d13c603d42778d650b4e0ca4030400d81de002e0018121000a36ac00584391265002e00380030242124c08d80051b5617646d08db31b7e370423b806f02561b342e783f7000233b4004846d04163004250800b0afa00a44ac8d3b0a2a003c147882f0bf20032007c003024200146d589591a76001c6df8da10926000467688090136007c009804b030e46cc50387311a45001e0018005116a36aa002c003024200146d9800718c63682003c0030242124c08d80051b6606ac6338c65005a0c24040800119da010423880070f3a1c2426780ef001200dc10589e300f203d44ef8d6504de169c16b8d22800f000c0028db3000233b4238812101de00246df8a070096001c75a906d030e34ec006851321aa1cdc0844005800636fc2888001000633b423880051b42173c0068a0f0fde382c6e0400589121444000800319da11c409080651026061c00685f9002a00241fa87a30f9a03746e040038002006c0078017000627bc002828f001a00646748cef00460054004402389121444035846f07ea22c42e5828a8033006c00c8db1001e005c0018dbb000a00546de81010011006600780170006003413d8005003600540048057003200a46da8143022d006600780170006005400485b107ea) (q (ReplayFast.packedGroup 1 0x319c632800119da00146d584771b82001c6d08dbf0bb2173c00584850102013c0d5802d13e6161c28b80b1061210bc0418011003a17cc266841f0f3a) (ReplayFast.packedGroup 0 0x18db900060484249811b00de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32561 : (runProg 6 (evenMask 217) (s32561,get4 s32561 0) p32561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h68 h85 h88 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2904 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32561 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3841,(R (R (R Z7629 u85 85) u116 116) u128 128),(R u1 Z3 1)⟩,⟨(R Z828 u72 72),Z4592,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1712,Z5782,Z1712,Z1712⟩,⟨Z2762,(R Z6946 u85 85),Z2762,Z2762⟩⟩,⟨⟨(R Z297 u72 72),Z4140,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1114,Z5037,Z1114,Z1114⟩,⟨Z1958,(R Z6099 u128 128),Z1958,Z1958⟩,⟨(R Z3075 u44 44),(R Z7127 u128 128),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u108 Z604 108),Z4288,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1389 91),Z5191,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2267 108),(R (R Z6739 u4 4) u68 68),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3337,(R (R Z7292 u119 119) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z721,Z4444,Z721,Z721⟩,⟨Z1529,Z5472,Z1529,Z1529⟩,⟨(R (R Z2457 u40 40) u44 44),(R (R Z6833 u4 4) u68 68),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,⟨Z3613,(R Z7449 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R Z7740 u128 128),(R u65 Z26 65)⟩,⟨Z922,Z4628,Z922,Z922⟩,⟨Z1788,Z5860,Z1788,Z1788⟩,⟨(R u57 Z2917 57),(R Z6998 u118 118),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R (R u8 (R Z376 u4 4) 8) u24 24) u40 40),Z4182,(R (R (R u8 (R Z376 u4 4) 8) u24 24) u40 40),(R (R (R u8 (R Z376 u4 4) 8) u24 24) u40 40)⟩,⟨(R u88 Z1229 88),Z5083,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z6328,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u121 Z3149 121),(R Z7184 u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z669,Z4326,Z669,Z669⟩,⟨(R u91 Z1421 91),Z5297,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),(R (R (R Z6760 u4 4) u68 68) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3432,(R (R Z7330 u85 85) u119 119),Z3432,Z3432⟩⟩,⟨⟨Z760,Z4482,Z760,Z760⟩,⟨Z1545,Z5506,Z1545,Z1545⟩,⟨(R u121 Z2523 121),(R (R (R Z6853 u4 4) u68 68) u118 118),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3649,(R (R Z7487 u118 118) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4066,(R (R Z7793 u116 116) u128 128),(R u65 Z67 65)⟩,⟨(R u91 Z977 91),Z4670,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),(R (R Z5974 u4 4) u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2947 57),Z7047,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z488,Z4218,Z488,Z488⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5113,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2159 108),(R Z6554 u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7211 u116 116),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z685,Z4366,Z685,Z685⟩,⟨Z1483,Z5379,Z1483,Z1483⟩,⟨Z2367,(R (R Z6779 u4 4) u68 68),Z2367,Z2367⟩,⟨Z3496,(R Z7384 u116 116),Z3496,Z3496⟩⟩,⟨⟨Z780,Z4524,Z780,Z780⟩,⟨(R u27 Z1570 27),Z5645,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2589 u116 116) u118 118),(R (R (R (R Z6882 u4 4) u68 68) u118 118) u128 128),(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩,⟨Z3742,(R Z7553 u116 116),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4102,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1044,Z4704,Z1044,Z1044⟩,⟨(R u101 Z1902 101),(R (R (R Z6014 u4 4) u68 68) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2979 121),(R Z7082 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4256,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1355,Z5159,Z1355,Z1355⟩,⟨(R u108 Z2251 108),(R (R Z6720 u4 4) u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3271,(R Z7253 u116 116),Z3271,Z3271⟩⟩,⟨⟨Z705,Z4410,Z705,Z705⟩,⟨Z1510,Z5425,Z1510,Z1510⟩,⟨Z2406,(R (R Z6801 u4 4) u68 68),Z2406,Z2406⟩,⟨Z3568,(R Z7412 u85 85),Z3568,Z3568⟩⟩,⟨⟨Z796,Z4560,Z796,Z796⟩,⟨(R Z1628 u24 24),Z5733,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2651,Z6921,Z2651,Z2651⟩,⟨Z3810,(R (R Z7593 u85 85) u116 116),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R Z7693 u116 116),(R u1 Z11 1)⟩,⟨(R u65 Z859 65),Z4600,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1735,Z5796,Z1735,Z1735⟩,⟨(R Z2775 u56 56),(R Z6956 u118 118),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u8 Z306 8),Z4148,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u88 Z1135 88),Z5065,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u37 Z1972 37),Z6180,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z3105,(R Z7141 u116 116),Z3105,Z3105⟩⟩,⟨⟨Z621,Z4302,Z621,Z621⟩,⟨(R u91 Z1393 91),Z5215,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2272 108),(R (R (R Z6745 u4 4) u68 68) u118 118),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3373,Z7298,Z3373,Z3373⟩⟩,⟨⟨Z726,Z4458,Z726,Z726⟩,⟨Z1533,Z5479,Z1533,Z1533⟩,⟨Z2465,(R (R (R Z6837 u4 4) u68 68) u119 119),Z2465,Z2465⟩,⟨Z3618,Z7455,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3887,(R Z7761 u119 119),(R u65 Z30 65)⟩,⟨Z931,Z4642,Z931,Z931⟩,⟨Z1813,(R (R Z5954 u4 4) u68 68),Z1813,Z1813⟩,⟨(R u121 Z2930 121),(R Z7023 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4190,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5088,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z2117,(R Z6398 u128 128),Z2117,Z2117⟩,⟨Z3160,Z7191,Z3160,Z3160⟩⟩,⟨⟨Z673,Z4334,Z673,Z673⟩,⟨(R u91 Z1425 91),Z5322,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2336,(R (R Z6764 u4 4) u68 68),Z2336,Z2336⟩,⟨Z3437,(R Z7349 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z766,Z4492,Z766,Z766⟩,⟨Z1549,Z5540,Z1549,Z1549⟩,⟨Z2544,(R (R (R Z6870 u4 4) u68 68) u116 116),Z2544,Z2544⟩,⟨Z3666,(R (R Z7498 u85 85) u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R (R Z7844 u116 116) u119 119),(R u65 Z71 65)⟩,⟨Z989,Z4676,Z989,Z989⟩,⟨(R u37 Z1888 37),(R (R Z5985 u4 4) u68 68),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u57 Z2951 57),Z7058,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z501,Z4226,Z501,Z501⟩,⟨Z1327,Z5132,Z1327,Z1327⟩,⟨Z2163,(R Z6674 u116 116),Z2163,Z2163⟩,⟨(R (R Z3210 u118 118) u128 128),(R Z7222 u85 85),(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨Z689,Z4376,Z689,Z689⟩,⟨(R Z1498 u85 85),Z5388,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2376,(R (R Z6784 u4 4) u68 68),Z2376,Z2376⟩,⟨Z3512,(R Z7391 u128 128),Z3512,Z3512⟩⟩,⟨⟨Z784,Z4532,Z784,Z784⟩,⟨(R u91 Z1585 91),Z5671,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z6897 u116 116),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3749,(R Z7559 u119 119),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4116,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1065,Z4722,Z1065,Z1065⟩,⟨(R u37 Z1910 37),(R (R (R Z6022 u4 4) u68 68) u119 119),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2998,Z7090,Z2998,Z2998⟩⟩,⟨⟨(R u91 Z557 91),Z4264,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1364 27),Z5169,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2255 108),(R (R Z6726 u4 4) u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3280,(R Z7261 u116 116),Z3280,Z3280⟩⟩,⟨⟨Z709,Z4418,Z709,Z709⟩,⟨Z1514,Z5442,Z1514,Z1514⟩,⟨Z2427,(R (R (R Z6805 u4 4) u68 68) u128 128),Z2427,Z2427⟩,⟨Z3574,(R (R Z7419 u85 85) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z807,Z4568,Z807,Z807⟩,⟨(R u88 Z1634 88),Z5741,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2661,(R Z6928 u116 116),Z2661,Z2661⟩,⟨Z3816,(R Z7600 u85 85),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R Z7701 u116 116),(R u1 Z18 1)⟩,⟨Z896,Z4612,Z896,Z896⟩,⟨Z1759,Z5841,Z1759,Z1759⟩,⟨(R Z2779 u56 56),(R Z6965 u85 85),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z326,Z4158,Z326,Z326⟩,⟨Z1164,Z5070,Z1164,Z1164⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6220 u116 116),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u57 Z3118 57),(R (R Z7168 u116 116) u119 119),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z634,Z4310,Z634,Z634⟩,⟨(R u27 Z1397 27),Z5228,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2278 37),(R (R Z6749 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3380,(R Z7304 u118 118),Z3380,Z3380⟩⟩,⟨⟨Z739,Z4466,Z739,Z739⟩,⟨Z1537,Z5491,Z1537,Z1537⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R Z6843 u4 4) u68 68),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3633,(R Z7476 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3963,(R (R Z7765 u116 116) u128 128),(R u65 Z34 65)⟩,⟨Z935,Z4652,Z935,Z935⟩,⟨Z1821,(R (R Z5964 u4 4) u68 68),Z1821,Z1821⟩,⟨(R u121 Z2935 121),(R (R Z7031 u116 116) u118 118),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z465,Z4198,Z465,Z465⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5095,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R Z2141 u44 44),(R (R Z6442 u85 85) u119 119),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z3174,Z7197,Z3174,Z3174⟩⟩,⟨⟨Z677,Z4344,Z677,Z677⟩,⟨(R u91 Z1430 91),Z5346,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2346,(R (R Z6769 u4 4) u68 68),Z2346,Z2346⟩,⟨Z3445,Z7357,Z3445,Z3445⟩⟩,⟨⟨Z772,Z4508,Z772,Z772⟩,⟨Z1553,Z5575,Z1553,Z1553⟩,⟨Z2553,(R (R (R Z6874 u4 4) u68 68) u116 116),Z2553,Z2553⟩,⟨Z3708,(R Z7519 u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4084,(R (R (R Z7850 u116 116) u118 118) u128 128),(R u1 Z101 1)⟩,⟨(R Z1011 u24 24),Z4687,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1893 101),(R (R Z5992 u4 4) u68 68),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2955 57),Z7068,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z508,Z4234,Z508,Z508⟩,⟨Z1331,Z5148,Z1331,Z1331⟩,⟨(R Z2193 u44 44),(R (R Z6698 u116 116) u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3258 u119 119) u128 128),Z7238,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨Z695,Z4384,Z695,Z695⟩,⟨Z1502,Z5405,Z1502,Z1502⟩,⟨Z2380,(R (R (R Z6790 u4 4) u68 68) u118 118),Z2380,Z2380⟩,⟨Z3524,(R (R Z7396 u118 118) u128 128),Z3524,Z3524⟩⟩,⟨⟨(R u8 Z788 8),Z4544,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1592 91),Z5691,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2618,Z6903,Z2618,Z2618⟩,⟨Z3756,(R (R Z7564 u118 118) u119 119),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4124,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1100,Z4730,Z1100,Z1100⟩,⟨(R u37 Z1914 37),Z6048,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7097 u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z588 u44 44),Z4272,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1379 91),Z5175,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2259 108),(R (R (R Z6730 u4 4) u68 68) u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3321,(R Z7280 u118 118),Z3321,Z3321⟩⟩,⟨⟨Z713,Z4426,Z713,Z713⟩,⟨Z1518,Z5451,Z1518,Z1518⟩,⟨Z2432,(R (R (R Z6812 u4 4) u68 68) u85 85),Z2432,Z2432⟩,⟨Z3589,Z7435,Z3589,Z3589⟩⟩,⟨⟨Z815,Z4580,Z815,Z815⟩,⟨(R Z1655 u128 128),Z5768,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2670 u56 56),Z6935,(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3821,(R (R Z7619 u85 85) u116 116),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R Z7723 u116 116),(R u65 Z22 65)⟩,⟨Z906,Z4620,Z906,Z906⟩,⟨Z1763,Z5852,Z1763,Z1763⟩,⟨(R Z2830 u56 56),(R Z6988 u116 116),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z349 u72 72),Z4168,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u88 Z1180 88),Z5078,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u101 Z1999 101),(R Z6280 u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z3138 121),Z7174,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z643,Z4318,Z643,Z643⟩,⟨(R u27 Z1401 27),Z5276,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),(R (R Z6754 u4 4) u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3394,(R Z7318 u119 119),Z3394,Z3394⟩⟩,⟨⟨Z754,Z4474,Z754,Z754⟩,⟨Z1541,Z5496,Z1541,Z1541⟩,⟨(R u57 Z2490 57),(R (R (R Z6847 u4 4) u68 68) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3641,(R Z7480 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4056,(R Z7787 u116 116),(R u1 Z43 1)⟩,⟨(R u27 Z954 27),Z4664,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z5968 u4 4) u68 68),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u121 Z2941 121),Z7039,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z478,Z4210,Z478,Z478⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5100,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2154 108),Z6512,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z3183,Z7204,Z3183,Z3183⟩⟩,⟨⟨Z681,Z4358,Z681,Z681⟩,⟨Z1467,Z5367,Z1467,Z1467⟩,⟨Z2352,(R (R (R Z6775 u4 4) u68 68) u116 116),Z2352,Z2352⟩,⟨Z3456,(R Z7366 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z776,Z4516,Z776,Z776⟩,⟨(R u27 Z1560 27),Z5616,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2565,(R (R (R (R Z6878 u4 4) u68 68) u116 116) u118 118),Z2565,Z2565⟩,⟨Z3718,(R Z7529 u119 119),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4094,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1015 u4 4) u24 24),Z4692,(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,⟨(R u101 Z1897 101),(R (R Z6007 u4 4) u68 68),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2975 121),Z7076,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z512,Z4248,Z512,Z512⟩,⟨Z1350,Z5154,Z1350,Z1350⟩,⟨(R u108 Z2203 108),(R (R Z6715 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3265,(R Z7247 u128 128),Z3265,Z3265⟩⟩,⟨⟨Z701,Z4394,Z701,Z701⟩,⟨Z1506,Z5410,Z1506,Z1506⟩,⟨Z2389,(R (R Z6795 u4 4) u68 68),Z2389,Z2389⟩,⟨Z3539,Z7402,Z3539,Z3539⟩⟩,⟨⟨(R u8 Z792 8),Z4552,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1606,Z5697,Z1606,Z1606⟩,⟨(R (R Z2645 u116 116) u119 119),(R Z6913 u116 116),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,⟨Z3764,(R (R Z7584 u85 85) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z272,Z4132,Z272,Z272⟩,⟨Z1104,Z5000,Z1104,Z1104⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6064,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7106 u85 85) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z592,Z4280,Z592,Z592⟩,⟨(R u91 Z1384 91),Z5181,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2263 108),(R (R Z6734 u4 4) u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3327,(R (R Z7287 u116 116) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z717,Z4434,Z717,Z717⟩,⟨Z1524,Z5467,Z1524,Z1524⟩,⟨Z2438,(R (R (R (R Z6816 u4 4) u68 68) u85 85) u119 119),Z2438,Z2438⟩,⟨Z3596,(R Z7443 u128 128),Z3596,Z3596⟩⟩,⟨⟨(R Z824 u72 72),Z4586,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5776,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2716 37),Z6941,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3825,(R (R Z7624 u85 85) u118 118),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R (R (R Z7631 u85 85) u118 118) u128 128),(R u1 Z6 1)⟩,⟨(R Z829 u72 72),Z4594,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1726,Z5786,Z1726,Z1726⟩,⟨Z2771,Z6948,Z2771,Z2771⟩⟩,⟨⟨Z298,Z4142,Z298,Z298⟩,⟨Z1115,Z5041,Z1115,Z1115⟩,⟨(R u37 Z1969 37),Z6116,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z3076 u44 44),Z7131,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),Z4290,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1390 91),Z5205,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2268 108),(R (R Z6742 u4 4) u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3339,(R Z7294 u85 85),Z3339,Z3339⟩⟩,⟨⟨Z722,Z4446,Z722,Z722⟩,⟨Z1530,Z5474,Z1530,Z1530⟩,⟨(R (R Z2461 u40 40) u44 44),(R (R Z6834 u4 4) u68 68),(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,⟨Z3614,(R Z7450 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R Z7755 u116 116),(R u65 Z27 65)⟩,⟨Z924,Z4630,Z924,Z924⟩,⟨Z1791,Z5861,Z1791,Z1791⟩,⟨(R u57 Z2924 57),Z7003,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z4184,(R (R (R u8 Z377 8) u24 24) u40 40),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5085,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u104 (R Z2059 u72 72) 104),(R Z6334 u116 116),(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u121 Z3150 121),(R Z7187 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z670,Z4328,Z670,Z670⟩,⟨(R u91 Z1422 91),Z5301,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2322 101),(R (R (R Z6761 u4 4) u68 68) u118 118),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3433,(R (R Z7331 u85 85) u128 128),Z3433,Z3433⟩⟩,⟨⟨Z761,Z4486,Z761,Z761⟩,⟨Z1546,Z5519,Z1546,Z1546⟩,⟨(R u121 Z2525 121),(R (R (R Z6854 u4 4) u68 68) u119 119),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3661,(R Z7490 u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4068,(R (R Z7796 u119 119) u128 128),(R u65 Z68 65)⟩,⟨(R u91 Z980 91),Z4671,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1882 37),(R (R Z5976 u4 4) u68 68),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z2948 57),Z7048,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z497,Z4220,Z497,Z497⟩,⟨Z1307,Z5128,Z1307,Z1307⟩,⟨Z2160,(R Z6556 u116 116),Z2160,Z2160⟩,⟨(R Z3207 u128 128),(R Z7214 u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z686,Z4368,Z686,Z686⟩,⟨(R Z1494 u85 85),Z5380,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2368,(R (R (R Z6780 u4 4) u68 68) u85 85),Z2368,Z2368⟩,⟨Z3508,(R Z7385 u118 118),Z3508,Z3508⟩⟩,⟨⟨Z781,Z4526,Z781,Z781⟩,⟨(R u27 Z1571 27),Z5661,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2590 u116 116) u118 118),(R (R (R (R Z6883 u4 4) u68 68) u119 119) u128 128),(R (R Z2590 u116 116) u118 118),(R (R Z2590 u116 116) u118 118)⟩,⟨Z3743,(R Z7554 u118 118),Z3743,Z3743⟩⟩⟩,⟨⟨⟨Z194,Z4110,Z194,Z194⟩,⟨Z1047,Z4705,Z1047,Z1047⟩,⟨(R u101 Z1903 101),(R (R (R Z6016 u4 4) u68 68) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2980 121),Z7084,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4258,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1356,Z5162,Z1356,Z1356⟩,⟨(R u108 Z2252 108),(R (R Z6721 u4 4) u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3274,(R Z7254 u118 118),Z3274,Z3274⟩⟩,⟨⟨Z706,Z4412,Z706,Z706⟩,⟨Z1511,Z5428,Z1511,Z1511⟩,⟨Z2414,(R (R (R Z6802 u4 4) u68 68) u116 116),Z2414,Z2414⟩,⟨Z3569,(R Z7413 u85 85),Z3569,Z3569⟩⟩,⟨⟨(R u8 Z797 8),Z4562,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1629,Z5736,Z1629,Z1629⟩,⟨Z2655,Z6922,Z2655,Z2655⟩,⟨Z3811,(R (R Z7594 u85 85) u118 118),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R Z7694 u118 118),(R u1 Z15 1)⟩,⟨(R u65 Z866 65),Z4602,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1737,Z5805,Z1737,Z1737⟩,⟨(R Z2776 u56 56),(R Z6958 u128 128),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u8 Z308 8),Z4150,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1138,Z5066,Z1138,Z1138⟩,⟨(R u37 Z1973 37),Z6191,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z3106 57),(R Z7162 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z624,Z4304,Z624,Z624⟩,⟨Z1394,Z5216,Z1394,Z1394⟩,⟨(R u108 Z2273 108),(R (R (R Z6746 u4 4) u68 68) u119 119),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3375,Z7301,Z3375,Z3375⟩⟩,⟨⟨Z728,Z4460,Z728,Z728⟩,⟨Z1534,Z5481,Z1534,Z1534⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R (R Z6838 u4 4) u68 68) u128 128),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3619,(R Z7457 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3888,(R Z7762 u128 128),(R u65 Z31 65)⟩,⟨Z932,Z4644,Z932,Z932⟩,⟨Z1814,(R (R Z5956 u4 4) u68 68),Z1814,Z1814⟩,⟨(R u121 Z2931 121),(R Z7024 u118 118),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4192,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u88 Z1238 88),Z5090,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2135,(R Z6432 u85 85),Z2135,Z2135⟩,⟨Z3161,Z7192,Z3161,Z3161⟩⟩,⟨⟨Z674,Z4336,Z674,Z674⟩,⟨(R u91 Z1426 91),Z5324,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2341,(R (R Z6765 u4 4) u68 68),Z2341,Z2341⟩,⟨Z3439,(R Z7351 u119 119),Z3439,Z3439⟩⟩,⟨⟨Z768,Z4502,Z768,Z768⟩,⟨Z1550,Z5550,Z1550,Z1550⟩,⟨Z2545,(R (R (R Z6871 u4 4) u68 68) u118 118),Z2545,Z2545⟩,⟨Z3668,(R (R Z7500 u85 85) u128 128),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z88,Z4078,(R (R Z7845 u116 116) u128 128),Z88⟩,⟨Z993,Z4682,Z993,Z993⟩,⟨(R u101 Z1889 101),(R (R Z5986 u4 4) u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2952 57),Z7062,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z504,Z4228,Z504,Z504⟩,⟨Z1328,Z5135,Z1328,Z1328⟩,⟨Z2168,(R Z6676 u116 116),Z2168,Z2168⟩,⟨Z3211,(R (R Z7223 u85 85) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z690,Z4378,Z690,Z690⟩,⟨(R Z1499 u85 85),Z5397,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2377,(R (R Z6787 u4 4) u68 68),Z2377,Z2377⟩,⟨Z3517,(R (R Z7393 u116 116) u119 119),Z3517,Z3517⟩⟩,⟨⟨(R u8 Z785 8),Z4534,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1586 91),Z5677,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,(R Z6900 u128 128),Z2594,Z2594⟩,⟨Z3750,(R Z7560 u128 128),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4118,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1066,Z4724,Z1066,Z1066⟩,⟨(R u37 Z1911 37),(R (R (R Z6024 u4 4) u68 68) u119 119),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7091 u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z560,Z4266,Z560,Z560⟩,⟨(R u27 Z1374 27),Z5171,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2256 108),(R (R (R Z6727 u4 4) u68 68) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3283,(R Z7263 u119 119),Z3283,Z3283⟩⟩,⟨⟨Z710,Z4420,Z710,Z710⟩,⟨Z1515,Z5444,Z1515,Z1515⟩,⟨Z2429,(R (R (R Z6807 u4 4) u68 68) u85 85),Z2429,Z2429⟩,⟨Z3575,(R (R Z7420 u85 85) u118 118),Z3575,Z3575⟩⟩,⟨⟨Z809,Z4570,Z809,Z809⟩,⟨(R u88 Z1640 88),Z5758,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2662,(R Z6929 u118 118),Z2662,Z2662⟩,⟨Z3817,(R (R Z7601 u85 85) u116 116),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R Z7719 u116 116),(R u65 Z19 65)⟩,⟨Z897,Z4614,Z897,Z897⟩,⟨Z1760,Z5842,Z1760,Z1760⟩,⟨Z2824,(R (R Z6967 u85 85) u116 116),Z2824,Z2824⟩⟩,⟨⟨Z343,Z4162,Z343,Z343⟩,⟨(R Z1169 u24 24),Z5072,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6254,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z3132 121),(R (R Z7169 u116 116) u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z639,Z4312,Z639,Z639⟩,⟨(R u27 Z1398 27),Z5261,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2285 37),(R (R Z6750 u4 4) u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3382,Z7309,Z3382,Z3382⟩⟩,⟨⟨Z747,Z4468,Z747,Z747⟩,⟨Z1538,Z5492,Z1538,Z1538⟩,⟨(R u108 Z2474 108),(R (R (R Z6844 u4 4) u68 68) u116 116),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3635,(R Z7477 u119 119),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4050,(R (R Z7767 u118 118) u128 128),(R u1 Z40 1)⟩,⟨Z936,Z4654,Z936,Z936⟩,⟨(R u104 Z1845 104),(R (R Z5965 u4 4) u68 68),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2938 121),(R (R Z7035 u118 118) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z471,Z4200,Z471,Z471⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5096,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u108 Z2144 108),(R (R Z6444 u85 85) u119 119),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z3178,(R Z7198 u116 116),Z3178,Z3178⟩⟩,⟨⟨Z678,Z4346,Z678,Z678⟩,⟨Z1447,Z5357,Z1447,Z1447⟩,⟨Z2348,(R (R Z6770 u4 4) u68 68),Z2348,Z2348⟩,⟨Z3446,(R Z7358 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z773,Z4510,Z773,Z773⟩,⟨(R u27 Z1554 27),Z5576,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2554,(R (R (R Z6875 u4 4) u68 68) u118 118),Z2554,Z2554⟩,⟨Z3713,Z7525,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4086,(R (R (R Z7851 u116 116) u119 119) u128 128),(R u1 Z103 1)⟩,⟨(R (R Z1012 u4 4) u24 24),Z4688,(R (R Z1012 u4 4) u24 24),(R (R Z1012 u4 4) u24 24)⟩,⟨(R u101 Z1894 101),(R (R Z5994 u4 4) u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2956 57),(R Z7069 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z509,Z4242,Z509,Z509⟩,⟨Z1344,Z5150,Z1344,Z1344⟩,⟨(R Z2194 u44 44),(R (R Z6700 u116 116) u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R Z3259 u119 119) u128 128),Z7242,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z698,Z4386,Z698,Z698⟩,⟨Z1503,Z5406,Z1503,Z1503⟩,⟨Z2381,(R (R (R Z6791 u4 4) u68 68) u119 119),Z2381,Z2381⟩,⟨Z3525,(R Z7398 u85 85),Z3525,Z3525⟩⟩,⟨⟨Z789,Z4546,Z789,Z789⟩,⟨(R u91 Z1596 91),Z5693,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2641 u116 116) u119 119),Z6906,(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩,⟨Z3757,(R (R Z7565 u118 118) u128 128),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z247,Z4126,Z247,Z247⟩,⟨Z1101,Z4731,Z1101,Z1101⟩,⟨(R u37 Z1915 37),(R Z6052 u85 85),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7098 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4274,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1380 91),Z5177,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2260 108),(R (R Z6731 u4 4) u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3322,(R Z7283 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z714,Z4428,Z714,Z714⟩,⟨Z1519,Z5458,Z1519,Z1519⟩,⟨Z2433,(R (R (R Z6813 u4 4) u68 68) u85 85),Z2433,Z2433⟩,⟨Z3591,Z7438,Z3591,Z3591⟩⟩,⟨⟨Z816,Z4582,Z816,Z816⟩,⟨Z1659,Z5771,Z1659,Z1659⟩,⟨Z2700,Z6936,Z2700,Z2700⟩,⟨Z3822,(R (R Z7620 u85 85) u118 118),Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R (R Z7728 u116 116) u119 119),(R u65 Z23 65)⟩,⟨Z908,Z4622,Z908,Z908⟩,⟨Z1765,Z5854,Z1765,Z1765⟩,⟨(R Z2831 u56 56),(R Z6991 u128 128),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z350 u72 72),Z4170,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u88 Z1182 88),Z5079,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u120 (R u104 Z2043 104) 120),(R Z6291 u128 128),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u121 Z3142 121),Z7177,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z647,Z4320,Z647,Z647⟩,⟨(R u27 Z1402 27),Z5292,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2310 101),(R (R Z6755 u4 4) u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3395,(R Z7319 u128 128),Z3395,Z3395⟩⟩,⟨⟨Z755,Z4476,Z755,Z755⟩,⟨Z1542,Z5497,Z1542,Z1542⟩,⟨(R u57 Z2493 57),(R (R Z6850 u4 4) u68 68),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3642,(R Z7482 u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4058,(R Z7789 u119 119),(R u1 Z44 1)⟩,⟨(R u91 Z967 91),Z4666,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1875 37),(R (R Z5969 u4 4) u68 68),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u121 Z2943 121),(R Z7040 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z481,Z4212,Z481,Z481⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5101,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2155 108),Z6516,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z3194,Z7205,Z3194,Z3194⟩⟩,⟨⟨Z682,Z4360,Z682,Z682⟩,⟨Z1469,Z5375,Z1469,Z1469⟩,⟨Z2353,(R (R (R Z6776 u4 4) u68 68) u118 118),Z2353,Z2353⟩,⟨Z3465,(R Z7367 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z777,Z4518,Z777,Z777⟩,⟨(R u27 Z1564 27),Z5632,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2577,(R (R (R (R Z6879 u4 4) u68 68) u116 116) u119 119),Z2577,Z2577⟩,⟨Z3719,(R Z7530 u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4096,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1016 88),Z4698,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1898 101),(R (R Z6008 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2976 121),Z7077,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4250,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1351,Z5155,Z1351,Z1351⟩,⟨(R u108 Z2205 108),(R (R Z6716 u4 4) u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3267,Z7248,Z3267,Z3267⟩⟩,⟨⟨Z702,Z4396,Z702,Z702⟩,⟨Z1507,Z5411,Z1507,Z1507⟩,⟨Z2392,(R (R Z6796 u4 4) u68 68),Z2392,Z2392⟩,⟨Z3563,Z7406,Z3563,Z3563⟩⟩,⟨⟨Z793,Z4554,Z793,Z793⟩,⟨Z1622,Z5699,Z1622,Z1622⟩,⟨(R Z2646 u119 119),(R Z6916 u128 128),(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3780,(R (R Z7585 u85 85) u118 118),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4134,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1105,Z5009,Z1105,Z1105⟩,⟨(R u101 Z1936 101),Z6080,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z3052,Z7118,Z3052,Z3052⟩⟩,⟨⟨(R u108 Z595 108),Z4282,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1385 91),Z5182,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2264 108),(R (R (R Z6735 u4 4) u68 68) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3331,(R (R Z7288 u116 116) u119 119),Z3331,Z3331⟩⟩,⟨⟨Z718,Z4436,Z718,Z718⟩,⟨Z1526,Z5468,Z1526,Z1526⟩,⟨Z2439,(R (R (R (R Z6817 u4 4) u68 68) u85 85) u128 128),Z2439,Z2439⟩,⟨Z3598,Z7444,Z3598,Z3598⟩⟩,⟨⟨(R Z825 u72 72),Z4587,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5777,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R (R Z2748 u85 85) u118 118) u119 119),(R Z6942 u116 116),(R (R (R Z2748 u85 85) u118 118) u119 119),(R (R (R Z2748 u85 85) u118 118) u119 119)⟩,⟨Z3830,(R (R Z7625 u85 85) u119 119),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R (R (R Z7632 u85 85) u119 119) u128 128),(R u1 Z7 1)⟩,⟨Z830,Z4596,Z830,Z830⟩,⟨Z1733,Z5787,Z1733,Z1733⟩,⟨Z2772,Z6949,Z2772,Z2772⟩⟩,⟨⟨Z300,Z4144,Z300,Z300⟩,⟨(R u88 Z1132 88),Z5045,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u37 Z1970 37),(R Z6154 u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u108 Z3094 108),(R Z7133 u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u108 Z610 108),Z4292,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1391 91),Z5212,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2269 108),(R (R Z6743 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3341,Z7296,Z3341,Z3341⟩⟩,⟨⟨Z723,Z4448,Z723,Z723⟩,⟨Z1531,Z5475,Z1531,Z1531⟩,⟨(R u108 Z2462 108),(R (R (R Z6835 u4 4) u68 68) u116 116),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3615,(R Z7451 u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R Z7756 u118 118),(R u65 Z28 65)⟩,⟨Z929,Z4638,Z929,Z929⟩,⟨Z1799,Z5862,Z1799,Z1799⟩,⟨(R u57 Z2926 57),(R Z7005 u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R (R u8 (R Z378 u4 4) 8) u24 24) u40 40),Z4186,(R (R (R u8 (R Z378 u4 4) 8) u24 24) u40 40),(R (R (R u8 (R Z378 u4 4) 8) u24 24) u40 40)⟩,⟨(R u88 Z1232 88),Z5086,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u57 Z2067 57),Z6362,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3155,Z7188,Z3155,Z3155⟩⟩,⟨⟨Z671,Z4330,Z671,Z671⟩,⟨(R u91 Z1423 91),Z5317,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2329,(R (R (R Z6762 u4 4) u68 68) u119 119),Z2329,Z2329⟩,⟨Z3434,Z7343,Z3434,Z3434⟩⟩,⟨⟨Z764,Z4488,Z764,Z764⟩,⟨Z1547,Z5529,Z1547,Z1547⟩,⟨(R u121 Z2529 121),(R (R (R Z6855 u4 4) u68 68) u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3663,(R Z7491 u85 85),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4070,(R Z7834 u118 118),(R u65 Z69 65)⟩,⟨(R u91 Z982 91),Z4672,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1883 37),(R (R (R Z5978 u4 4) u68 68) u85 85),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2949 57),(R Z7049 u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z498,Z4222,Z498,Z498⟩,⟨Z1319,Z5129,Z1319,Z1319⟩,⟨Z2161,(R Z6588 u116 116),Z2161,Z2161⟩,⟨(R (R Z3208 u118 118) u128 128),(R Z7216 u85 85),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨Z687,Z4370,Z687,Z687⟩,⟨(R Z1495 u85 85),Z5381,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2371,(R (R Z6782 u4 4) u68 68),Z2371,Z2371⟩,⟨Z3509,(R Z7388 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u8 Z782 8),Z4528,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1580 91),Z5669,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2591 u116 116),Z6890,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3746,(R Z7557 u116 116),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4112,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1051,Z4706,Z1051,Z1051⟩,⟨(R u101 Z1904 101),(R (R (R Z6018 u4 4) u68 68) u118 118),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2981 121),Z7085,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4260,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1357,Z5163,Z1357,Z1357⟩,⟨(R u108 Z2253 108),(R (R Z6722 u4 4) u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3276,(R Z7255 u119 119),Z3276,Z3276⟩⟩,⟨⟨Z707,Z4414,Z707,Z707⟩,⟨Z1512,Z5430,Z1512,Z1512⟩,⟨Z2415,(R (R (R Z6803 u4 4) u68 68) u118 118),Z2415,Z2415⟩,⟨Z3570,(R Z7417 u85 85),Z3570,Z3570⟩⟩,⟨⟨Z804,Z4564,Z804,Z804⟩,⟨(R Z1630 u24 24),Z5737,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2656,Z6926,Z2656,Z2656⟩,⟨Z3813,(R (R Z7596 u85 85) u128 128),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R Z7695 u119 119),(R u1 Z16 1)⟩,⟨Z883,Z4604,Z883,Z883⟩,⟨Z1750,Z5826,Z1750,Z1750⟩,⟨(R Z2777 u56 56),(R Z6960 u85 85),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u8 Z309 8),Z4154,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5067,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u37 Z1974 37),Z6194,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z3110 57),(R Z7164 u118 118),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z628,Z4306,Z628,Z628⟩,⟨(R u27 Z1395 27),Z5219,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2275 108),(R (R (R Z6747 u4 4) u68 68) u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3376,Z7302,Z3376,Z3376⟩⟩,⟨⟨Z729,Z4462,Z729,Z729⟩,⟨Z1535,Z5487,Z1535,Z1535⟩,⟨(R u108 Z2468 108),(R (R Z6839 u4 4) u68 68),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3620,Z7474,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3915,(R (R Z7763 u116 116) u118 118),(R u65 Z32 65)⟩,⟨Z933,Z4646,Z933,Z933⟩,⟨Z1817,(R (R Z5958 u4 4) u68 68),Z1817,Z1817⟩,⟨(R u121 Z2932 121),(R Z7028 u118 118),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4194,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5092,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R Z2138 u44 44),(R (R Z6434 u85 85) u116 116),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z3172,Z7193,Z3172,Z3172⟩⟩,⟨⟨Z675,Z4338,Z675,Z675⟩,⟨(R u91 Z1427 91),Z5326,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2342,(R (R (R Z6766 u4 4) u68 68) u85 85),Z2342,Z2342⟩,⟨Z3441,(R Z7352 u128 128),Z3441,Z3441⟩⟩,⟨⟨Z770,Z4504,Z770,Z770⟩,⟨Z1551,Z5566,Z1551,Z1551⟩,⟨Z2547,(R (R (R Z6872 u4 4) u68 68) u119 119),Z2547,Z2547⟩,⟨Z3670,Z7512,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4080,(R (R Z7846 u118 118) u119 119),(R u1 Z99 1)⟩,⟨Z1004,Z4684,Z1004,Z1004⟩,⟨(R u101 Z1890 101),(R (R Z5987 u4 4) u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2953 57),(R Z7065 u118 118),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z506,Z4230,Z506,Z506⟩,⟨Z1329,Z5137,Z1329,Z1329⟩,⟨Z2170,(R (R Z6694 u116 116) u119 119),Z2170,Z2170⟩,⟨Z3219,(R (R Z7225 u85 85) u119 119),Z3219,Z3219⟩⟩,⟨⟨Z691,Z4380,Z691,Z691⟩,⟨Z1500,Z5401,Z1500,Z1500⟩,⟨Z2378,(R (R Z6788 u4 4) u68 68),Z2378,Z2378⟩,⟨Z3519,(R (R Z7394 u116 116) u128 128),Z3519,Z3519⟩⟩,⟨⟨(R u8 Z786 8),Z4536,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1590 91),Z5687,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2598,Z6901,Z2598,Z2598⟩,⟨Z3752,(R (R Z7562 u116 116) u119 119),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4120,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1067,Z4726,Z1067,Z1067⟩,⟨(R u37 Z1912 37),(R (R (R Z6026 u4 4) u68 68) u128 128),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7092 u118 118),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z565,Z4268,Z565,Z565⟩,⟨(R u27 Z1377 27),Z5172,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2257 108),(R (R (R Z6728 u4 4) u68 68) u118 118),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z3285 u56 56),Z7278,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z711,Z4422,Z711,Z711⟩,⟨Z1516,Z5445,Z1516,Z1516⟩,⟨Z2430,(R (R (R Z6808 u4 4) u68 68) u85 85),Z2430,Z2430⟩,⟨Z3578,(R (R Z7421 u85 85) u119 119),Z3578,Z3578⟩⟩,⟨⟨Z810,Z4572,Z810,Z810⟩,⟨(R u88 Z1646 88),Z5760,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2663,(R Z6931 u128 128),Z2663,Z2663⟩,⟨Z3818,(R (R Z7604 u85 85) u128 128),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R Z7721 u119 119),(R u65 Z20 65)⟩,⟨Z898,Z4616,Z898,Z898⟩,⟨Z1761,Z5845,Z1761,Z1761⟩,⟨(R Z2827 u56 56),Z6982,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z347 u72 72),Z4164,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1170 u24 24),Z5073,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u101 Z1995 101),Z6256,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z3136 121),(R (R Z7171 u118 118) u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z640,Z4314,Z640,Z640⟩,⟨(R u27 Z1399 27),Z5262,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2291 37),(R (R (R Z6751 u4 4) u68 68) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3384,Z7310,Z3384,Z3384⟩⟩,⟨⟨Z752,Z4470,Z752,Z752⟩,⟨Z1539,Z5493,Z1539,Z1539⟩,⟨(R u104 Z2476 104),(R (R (R Z6845 u4 4) u68 68) u118 118),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3637,(R Z7478 u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4052,(R (R Z7768 u119 119) u128 128),(R u1 Z41 1)⟩,⟨(R u27 Z941 27),Z4656,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1846 108),(R (R Z5966 u4 4) u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2939 121),Z7037,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z472,Z4202,Z472,Z472⟩,⟨Z1254,Z5097,Z1254,Z1254⟩,⟨(R u108 Z2145 108),Z6493,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3180,(R Z7199 u118 118),Z3180,Z3180⟩⟩,⟨⟨Z679,Z4348,Z679,Z679⟩,⟨Z1455,Z5360,Z1455,Z1455⟩,⟨Z2350,(R (R Z6773 u4 4) u68 68),Z2350,Z2350⟩,⟨Z3447,(R Z7361 u128 128),Z3447,Z3447⟩⟩,⟨⟨Z774,Z4512,Z774,Z774⟩,⟨(R u27 Z1558 27),Z5587,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2557,(R (R (R Z6876 u4 4) u68 68) u119 119),Z2557,Z2557⟩,⟨Z3715,Z7526,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4088,(R (R (R Z7852 u118 118) u119 119) u128 128),(R u1 Z104 1)⟩,⟨(R Z1013 u4 4),Z4690,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1895 101),(R (R Z6005 u4 4) u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2973 121),Z7071,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z510,Z4244,Z510,Z510⟩,⟨Z1345,Z5151,Z1345,Z1345⟩,⟨(R Z2195 u44 44),(R (R Z6713 u4 4) u68 68),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z3260 u128 128),(R Z7244 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z699,Z4388,Z699,Z699⟩,⟨Z1504,Z5407,Z1504,Z1504⟩,⟨Z2382,(R (R (R Z6792 u4 4) u68 68) u128 128),Z2382,Z2382⟩,⟨Z3536,Z7400,Z3536,Z3536⟩⟩,⟨⟨Z790,Z4548,Z790,Z790⟩,⟨(R u91 Z1597 91),Z5695,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2642 u116 116) u119 119),Z6907,(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,⟨Z3762,(R Z7578 u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u8 Z259 8),Z4128,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1102,Z4732,Z1102,Z1102⟩,⟨(R u104 (R u101 Z1932 101) 104),Z6060,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7101 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4276,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1381 91),Z5178,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2261 108),(R (R Z6732 u4 4) u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3325,(R Z7284 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z715,Z4430,Z715,Z715⟩,⟨Z1520,Z5464,Z1520,Z1520⟩,⟨Z2434,(R (R (R (R Z6814 u4 4) u68 68) u85 85) u116 116),Z2434,Z2434⟩,⟨Z3593,Z7439,Z3593,Z3593⟩⟩,⟨⟨Z819,Z4584,Z819,Z819⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5773,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2703 37),Z6937,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3823,(R (R Z7621 u85 85) u119 119),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R (R Z7732 u119 119) u128 128),(R u65 Z24 65)⟩,⟨Z918,Z4624,Z918,Z918⟩,⟨Z1773,Z5855,Z1773,Z1773⟩,⟨(R u57 Z2915 57),Z6995,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z352,Z4178,Z352,Z352⟩,⟨(R (R Z1200 u85 85) u119 119),Z5081,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z6296,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u121 Z3143 121),Z7178,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z665,Z4322,Z665,Z665⟩,⟨(R u27 Z1403 27),Z5295,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2311 101),(R (R Z6758 u4 4) u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3397,(R Z7323 u85 85),Z3397,Z3397⟩⟩,⟨⟨Z758,Z4478,Z758,Z758⟩,⟨Z1543,Z5498,Z1543,Z1543⟩,⟨(R u121 Z2516 121),(R (R Z6851 u4 4) u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3644,(R (R Z7483 u116 116) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4062,(R Z7790 u128 128),(R u1 Z45 1)⟩,⟨(R u91 Z971 91),Z4668,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1876 37),(R (R Z5971 u4 4) u68 68),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u121 Z2945 121),Z7042,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z484,Z4214,Z484,Z484⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5109,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2156 108),(R Z6518 u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z3203,Z7209,Z3203,Z3203⟩⟩,⟨⟨Z683,Z4362,Z683,Z683⟩,⟨Z1470,Z5376,Z1470,Z1470⟩,⟨Z2354,(R (R (R Z6777 u4 4) u68 68) u119 119),Z2354,Z2354⟩,⟨Z3491,(R Z7369 u128 128),Z3491,Z3491⟩⟩,⟨⟨Z778,Z4520,Z778,Z778⟩,⟨(R u27 Z1565 27),Z5640,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2587,(R (R (R (R Z6880 u4 4) u68 68) u116 116) u128 128),Z2587,Z2587⟩,⟨Z3722,(R Z7536 u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4098,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1026 88),Z4700,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1899 101),(R (R Z6009 u4 4) u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2977 121),(R Z7079 u118 118),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4252,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1353,Z5156,Z1353,Z1353⟩,⟨Z2222,(R (R Z6717 u4 4) u68 68),Z2222,Z2222⟩,⟨Z3268,Z7251,Z3268,Z3268⟩⟩,⟨⟨Z703,Z4398,Z703,Z703⟩,⟨Z1508,Z5415,Z1508,Z1508⟩,⟨Z2401,(R (R Z6797 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3564,(R Z7407 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u8 Z794 8),Z4556,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1625,Z5700,Z1625,Z1625⟩,⟨Z2649,Z6917,Z2649,Z2649⟩,⟨Z3784,(R (R Z7586 u85 85) u119 119),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z4136,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1112,Z5011,Z1112,Z1112⟩,⟨(R u101 Z1938 101),(R Z6086 u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z3070,Z7122,Z3070,Z3070⟩⟩,⟨⟨(R u108 Z598 108),Z4284,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1387 91),Z5184,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2265 108),(R (R Z6737 u4 4) u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3333,(R (R Z7289 u116 116) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z719,Z4438,Z719,Z719⟩,⟨Z1527,Z5470,Z1527,Z1527⟩,⟨Z2445,(R (R Z6829 u4 4) u68 68),Z2445,Z2445⟩,⟨Z3602,Z7447,Z3602,Z3602⟩⟩,⟨⟨Z826,Z4588,Z826,Z826⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5778,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2758,(R Z6943 u118 118),Z2758,Z2758⟩,⟨Z3833,(R (R Z7626 u85 85) u128 128),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3859,Z7691,(R u1 Z9 1)⟩,⟨(R u1 Z836 1),Z4598,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1734,Z5788,Z1734,Z1734⟩,⟨(R Z2774 u56 56),(R Z6955 u116 116),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u8 Z305 8),Z4146,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u88 Z1133 88),Z5061,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u37 Z1971 37),Z6178,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7134 u118 118),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R Z612 u68 68),Z4294,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1392 91),Z5214,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2271 108),(R (R (R Z6744 u4 4) u68 68) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3372,Z7297,Z3372,Z3372⟩⟩,⟨⟨Z724,Z4450,Z724,Z724⟩,⟨Z1532,Z5478,Z1532,Z1532⟩,⟨(R u104 Z2463 104),(R (R (R Z6836 u4 4) u68 68) u118 118),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3616,(R Z7452 u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R Z7759 u116 116),(R u65 Z29 65)⟩,⟨Z930,Z4640,Z930,Z930⟩,⟨Z1812,Z5868,Z1812,Z1812⟩,⟨(R u57 Z2929 57),Z7022,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z406,Z4188,Z406,Z406⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5087,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u121 Z2093 121),Z6364,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3158,(R Z7189 u85 85),Z3158,Z3158⟩⟩,⟨⟨Z672,Z4332,Z672,Z672⟩,⟨(R u91 Z1424 91),Z5321,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2335,(R (R (R Z6763 u4 4) u68 68) u128 128),Z2335,Z2335⟩,⟨Z3436,Z7347,Z3436,Z3436⟩⟩,⟨⟨Z765,Z4490,Z765,Z765⟩,⟨Z1548,Z5530,Z1548,Z1548⟩,⟨Z2541,(R (R Z6869 u4 4) u68 68),Z2541,Z2541⟩,⟨Z3665,(R (R Z7497 u85 85) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4072,(R Z7836 u128 128),(R u65 Z70 65)⟩,⟨Z985,Z4674,Z985,Z985⟩,⟨(R u37 Z1885 37),(R (R (R Z5980 u4 4) u68 68) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2950 57),Z7053,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z499,Z4224,Z499,Z499⟩,⟨Z1324,Z5131,Z1324,Z1324⟩,⟨Z2162,(R Z6660 u116 116),Z2162,Z2162⟩,⟨(R Z3209 u118 118),(R Z7217 u85 85),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z688,Z4372,Z688,Z688⟩,⟨Z1496,Z5383,Z1496,Z1496⟩,⟨Z2374,(R (R Z6783 u4 4) u68 68),Z2374,Z2374⟩,⟨Z3510,(R Z7389 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z783,Z4530,Z783,Z783⟩,⟨(R u91 Z1584 91),Z5670,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2592 u118 118),Z6891,(R Z2592 u118 118),(R Z2592 u118 118)⟩,⟨Z3747,(R Z7558 u118 118),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4114,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1063,Z4708,Z1063,Z1063⟩,⟨Z1905,(R (R (R Z6020 u4 4) u68 68) u118 118),Z1905,Z1905⟩,⟨(R u121 Z2982 121),Z7089,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4262,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1358,Z5165,Z1358,Z1358⟩,⟨(R u108 Z2254 108),(R (R Z6725 u4 4) u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3277,Z7259,Z3277,Z3277⟩⟩,⟨⟨Z708,Z4416,Z708,Z708⟩,⟨Z1513,Z5440,Z1513,Z1513⟩,⟨Z2418,(R (R (R Z6804 u4 4) u68 68) u119 119),Z2418,Z2418⟩,⟨Z3572,(R Z7418 u85 85),Z3572,Z3572⟩⟩,⟨⟨Z806,Z4566,Z806,Z806⟩,⟨(R Z1631 u24 24),Z5738,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2657,Z6927,Z2657,Z2657⟩,⟨Z3814,(R Z7599 u85 85),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R Z7696 u128 128),(R u1 Z17 1)⟩,⟨Z894,Z4610,Z894,Z894⟩,⟨Z1752,Z5840,Z1752,Z1752⟩,⟨Z2778,(R Z6961 u85 85),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z310 8),Z4156,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1148,Z5068,Z1148,Z1148⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6196,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u57 Z3112 57),(R (R Z7167 u116 116) u118 118),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z630,Z4308,Z630,Z630⟩,⟨(R u27 Z1396 27),Z5221,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2276,(R (R Z6748 u4 4) u68 68),Z2276,Z2276⟩,⟨Z3378,(R Z7303 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z733,Z4464,Z733,Z733⟩,⟨Z1536,Z5488,Z1536,Z1536⟩,⟨(R u104 Z2470 104),(R (R Z6842 u4 4) u68 68),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3632,(R Z7475 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3951,(R (R Z7764 u116 116) u119 119),(R u65 Z33 65)⟩,⟨Z934,Z4650,Z934,Z934⟩,⟨Z1818,(R (R Z5963 u4 4) u68 68),Z1818,Z1818⟩,⟨(R u121 Z2934 121),(R Z7030 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z459,Z4196,Z459,Z459⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5093,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R Z2140 u44 44),(R (R Z6436 u85 85) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3173,Z7196,Z3173,Z3173⟩⟩,⟨⟨Z676,Z4342,Z676,Z676⟩,⟨(R u91 Z1429 91),Z5334,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2345,(R (R Z6768 u4 4) u68 68),Z2345,Z2345⟩,⟨Z3443,Z7356,Z3443,Z3443⟩⟩,⟨⟨Z771,Z4506,Z771,Z771⟩,⟨Z1552,Z5574,Z1552,Z1552⟩,⟨Z2548,(R (R (R Z6873 u4 4) u68 68) u128 128),Z2548,Z2548⟩,⟨Z3707,(R Z7518 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4082,(R (R Z7847 u118 118) u128 128),(R u1 Z100 1)⟩,⟨(R (R Z1010 u4 4) u24 24),Z4686,(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨(R u101 Z1891 101),(R (R Z5990 u4 4) u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2954 57),(R Z7067 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z507,Z4232,Z507,Z507⟩,⟨Z1330,Z5142,Z1330,Z1330⟩,⟨(R Z2191 u44 44),(R (R Z6696 u116 116) u119 119),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z3233,(R (R Z7226 u85 85) u128 128),Z3233,Z3233⟩⟩,⟨⟨Z694,Z4382,Z694,Z694⟩,⟨Z1501,Z5403,Z1501,Z1501⟩,⟨Z2379,(R (R (R Z6789 u4 4) u68 68) u116 116),Z2379,Z2379⟩,⟨Z3521,(R (R Z7395 u118 118) u119 119),Z3521,Z3521⟩⟩,⟨⟨Z787,Z4542,Z787,Z787⟩,⟨(R u91 Z1591 91),Z5690,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2600,Z6902,Z2600,Z2600⟩,⟨Z3754,(R (R Z7563 u116 116) u128 128),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4122,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1095,Z4728,Z1095,Z1095⟩,⟨(R u37 Z1913 37),Z6044,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7096 u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z586 u4 4),Z4270,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1378 91),Z5173,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2258 108),(R (R (R Z6729 u4 4) u68 68) u119 119),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3317,(R Z7279 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z712,Z4424,Z712,Z712⟩,⟨Z1517,Z5448,Z1517,Z1517⟩,⟨Z2431,(R (R (R Z6809 u4 4) u68 68) u85 85),Z2431,Z2431⟩,⟨Z3579,Z7434,Z3579,Z3579⟩⟩,⟨⟨Z813,Z4578,Z813,Z813⟩,⟨(R u88 Z1649 88),Z5767,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2667,(R Z6933 u85 85),Z2667,Z2667⟩,⟨Z3820,(R Z7618 u85 85),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R Z7722 u128 128),(R u65 Z21 65)⟩,⟨Z901,Z4618,Z901,Z901⟩,⟨Z1762,Z5846,Z1762,Z1762⟩,⟨(R Z2829 u56 56),Z6986,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z348 u72 72),Z4166,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1173 u24 24),Z5076,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1997 101),Z6276,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z3137 121),Z7173,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z642,Z4316,Z642,Z642⟩,⟨(R u27 Z1400 27),Z5266,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2304 101),(R (R Z6753 u4 4) u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3390,(R Z7317 u118 118),Z3390,Z3390⟩⟩,⟨⟨Z753,Z4472,Z753,Z753⟩,⟨Z1540,Z5494,Z1540,Z1540⟩,⟨(R u108 (R u104 Z2479 104) 108),(R (R (R Z6846 u4 4) u68 68) u119 119),(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩,⟨Z3639,(R Z7479 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4054,(R Z7783 u116 116),(R u1 Z42 1)⟩,⟨(R u27 Z945 27),Z4662,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5967 u4 4) u68 68),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u121 Z2940 121),Z7038,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z475,Z4204,Z475,Z475⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5099,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2152,Z6510,Z2152,Z2152⟩,⟨Z3181,(R Z7201 u128 128),Z3181,Z3181⟩⟩,⟨⟨Z680,Z4352,Z680,Z680⟩,⟨Z1461,Z5361,Z1461,Z1461⟩,⟨Z2351,(R (R Z6774 u4 4) u68 68),Z2351,Z2351⟩,⟨Z3449,Z7364,Z3449,Z3449⟩⟩,⟨⟨Z775,Z4514,Z775,Z775⟩,⟨(R u27 Z1559 27),Z5596,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2560,(R (R (R Z6877 u4 4) u68 68) u128 128),Z2560,Z2560⟩,⟨Z3716,(R Z7527 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4090,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1014 u4 4) u24 24),Z4691,(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨(R u101 Z1896 101),(R (R Z6006 u4 4) u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2974 121),Z7072,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z511,Z4246,Z511,Z511⟩,⟨Z1347,Z5152,Z1347,Z1347⟩,⟨(R u108 Z2201 108),(R (R Z6714 u4 4) u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R Z3262 u119 119) u128 128),(R Z7246 u119 119),(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨Z700,Z4390,Z700,Z700⟩,⟨Z1505,Z5409,Z1505,Z1505⟩,⟨Z2388,(R (R (R Z6793 u4 4) u68 68) u85 85),Z2388,Z2388⟩,⟨Z3538,Z7401,Z3538,Z3538⟩⟩,⟨⟨(R u8 Z791 8),Z4550,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1598 91),Z5696,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2644 u116 116),Z6911,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3763,(R Z7579 u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4130,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1103,Z4931,Z1103,Z1103⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6062,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7103 u85 85) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4278,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1383 91),Z5180,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2262 108),(R (R Z6733 u4 4) u68 68),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3326,(R Z7286 u128 128),Z3326,Z3326⟩⟩,⟨⟨Z716,Z4432,Z716,Z716⟩,⟨Z1521,Z5466,Z1521,Z1521⟩,⟨Z2435,(R (R (R (R Z6815 u4 4) u68 68) u85 85) u118 118),Z2435,Z2435⟩,⟨Z3595,(R Z7440 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z822,Z4585,Z822,Z822⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5774,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2710 37),Z6940,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3824,(R (R Z7623 u85 85) u116 116),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R Z7737 u116 116),(R u65 Z25 65)⟩,⟨Z920,Z4626,Z920,Z920⟩,⟨Z1786,Z5856,Z1786,Z1786⟩,⟨(R u57 Z2916 57),(R Z6997 u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u8 Z355 8),Z4180,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u88 Z1228 88),Z5082,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z6308,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u121 Z3144 121),Z7182,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z666,Z4324,Z666,Z666⟩,⟨(R u27 Z1404 27),Z5296,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2316 101),(R (R Z6759 u4 4) u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3417,(R (R Z7328 u85 85) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z759,Z4480,Z759,Z759⟩,⟨Z1544,Z5500,Z1544,Z1544⟩,⟨(R u121 Z2519 121),(R (R (R Z6852 u4 4) u68 68) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3645,(R (R Z7485 u116 116) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R (R Z7792 u116 116) u119 119),(R u65 Z66 65)⟩,⟨(R u91 Z973 91),Z4669,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1879 37),(R (R Z5972 u4 4) u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2946,Z7043,Z2946,Z2946⟩⟩,⟨⟨Z485,Z4216,Z485,Z485⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5112,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2158 108),(R Z6520 u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R (R Z3205 u118 118) u128 128),Z7210,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨Z684,Z4364,Z684,Z684⟩,⟨Z1476,Z5377,Z1476,Z1476⟩,⟨Z2355,(R (R (R Z6778 u4 4) u68 68) u128 128),Z2355,Z2355⟩,⟨Z3495,Z7383,Z3495,Z3495⟩⟩,⟨⟨(R u8 Z779 8),Z4522,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u27 Z1566 27),Z5642,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2588 u116 116) u118 118),(R (R (R (R Z6881 u4 4) u68 68) u118 118) u119 119),(R (R Z2588 u116 116) u118 118),(R (R Z2588 u116 116) u118 118)⟩,⟨Z3724,(R Z7538 u128 128),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4100,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1039 u68 68) u116 116),Z4702,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u101 Z1901 101),(R (R Z6011 u4 4) u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2978 121),(R Z7081 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4254,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1354,Z5158,Z1354,Z1354⟩,⟨(R u108 Z2250 108),(R (R (R Z6718 u4 4) u68 68) u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3270,Z7252,Z3270,Z3270⟩⟩,⟨⟨Z704,Z4400,Z704,Z704⟩,⟨Z1509,Z5420,Z1509,Z1509⟩,⟨Z2403,(R (R Z6800 u4 4) u68 68),Z2403,Z2403⟩,⟨Z3566,(R Z7408 u118 118),Z3566,Z3566⟩⟩,⟨⟨(R u8 Z795 8),Z4558,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R Z1627 u24 24),Z5716,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2650,(R Z6919 u85 85),Z2650,Z2650⟩,⟨Z3799,(R Z7591 u85 85),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4138,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1113,Z5020,Z1113,Z1113⟩,⟨(R u101 Z1940 101),(R Z6088 u116 116),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z3073 u44 44),(R Z7124 u116 116),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z603,Z4286,Z603,Z603⟩,⟨(R u91 Z1388 91),Z5190,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2266 108),(R (R Z6738 u4 4) u68 68),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3335,(R (R Z7291 u118 118) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z720,Z4442,Z720,Z720⟩,⟨Z1528,Z5471,Z1528,Z1528⟩,⟨Z2451,(R (R Z6830 u4 4) u68 68),Z2451,Z2451⟩,⟨Z3603,Z7448,Z3603,Z3603⟩⟩,⟨⟨(R Z827 u72 72),Z4590,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5780,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2760,(R Z6945 u128 128),Z2760,Z2760⟩,⟨Z3835,(R (R (R Z7628 u85 85) u116 116) u119 119),Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32561 ok32561)
