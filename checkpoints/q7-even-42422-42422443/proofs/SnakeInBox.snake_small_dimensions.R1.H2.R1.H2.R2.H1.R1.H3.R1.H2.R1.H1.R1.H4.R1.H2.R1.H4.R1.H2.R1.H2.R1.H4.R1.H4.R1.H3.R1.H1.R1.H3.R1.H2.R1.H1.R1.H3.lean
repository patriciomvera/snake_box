import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s35085 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 8117360113933724549152) (lf 57349)) (node (lf 15906349221) (lf 7379535391378320605224) (lf 8781650087062056714310) (lf 15906349221)) (node (lf 7583965257) (lf 1071955128343183392) (lf 7583965257) (lf 7583965257)) (node (lf 140203773255855) (lf 846773490995822606) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1225005489071439880) (lf 3359079) (lf 8707655926492527198244) (lf 1225005489071439880)) (node (lf 516119) (lf 8855337974269622157364) (lf 516119) (lf 516119)) (node (lf 14967087323) (lf 1071986461069115443) (lf 14967087323) (lf 14967087323)) (node (lf 8121131109) (lf 8707556838504631844884) (lf 8121131109) (lf 8121131109))) (node (node (lf 85232590957989897410068490) (lf 7084261376612771282968) (lf 990900775847247914) (lf 85232590957989897410068490)) (node (lf 16980091061) (lf 8412679177889687191624) (lf 16980091061) (lf 16980091061)) (node (lf 53332287299617) (lf 8191093033839028895752) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304224768221) (lf 1062930883168370708) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 55528894275589) (lf 9371729702649489375262) (lf 9445723854422925869104) (lf 55528894275589)) (node (lf 1035945575865450695) (lf 98417296834574) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136904835915945) (lf 693635708220506126) (lf 136904835915945) (lf 136904835915945)) (node (lf 141303956119745) (lf 1044938477978222618) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 891800693055733792) (lf 1409359877)) (node (lf 130853696299174) (lf 9298113868637915480104) (lf 1044957173300052048) (lf 130853696299174)) (node (lf 14430134419) (lf 135805524607018) (lf 14430134419) (lf 14430134419)) (node (lf 62129722499121) (lf 1062952873400696846) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10182981044251920580612) (lf 3457393) (lf 1044943976207532068) (lf 10182981044251920580612)) (node (lf 9076653869361316282518) (lf 9298276004821570879540) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492372788973043788) (lf 1152996279987585032) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 16443547829) (lf 6936714443421567451156) (lf 16443547829) (lf 16443547829))) (node (node (lf 1810621) (lf 7896017195049270280216) (lf 140746079010858) (lf 1810621)) (node (lf 17114341567) (lf 8412724221582542372950) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214430625952) (lf 7305703361494888349704) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304358985951) (lf 720660605593452570) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6912548903) (lf 8412553054010376405022) (lf 8707755018878469062716) (lf 6912548903)) (node (lf 128106595147913) (lf 135803645329422) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579047833768) (lf 738675003700232206) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3383707) (lf 990876586591584282) (lf 3383707) (lf 3383707)))) (node (node (node (lf 22541666164743) (lf 3260747) (lf 127554086961184) (lf 22541666164743)) (node (lf 16174686383) (lf 9297996778346138517550) (lf 130857453863000) (lf 16174686383)) (node (lf 122609976631447) (lf 891816092325429308) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303419347153) (lf 1071971067906097166) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671562903) (lf 3391869) (lf 8707854084876131860516) (lf 10671562903)) (node (lf 12953526425) (lf 9298194943326812946490) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 6051225685288554807304) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141303956185273) (lf 792714904183635988) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8191210140627843104918) (lf 9150485864056349065240) (lf 846773492874969136) (lf 8191210140627843104918)) (node (lf 96718788228421268019740704) (lf 9372026978707803340900) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 130307766132963) (lf 8781496930589865377800) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841345) (lf 7674584209669826576410) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 22542605918217) (lf 9298113863140357341214) (lf 8191345264005464424508) (lf 22542605918217)) (node (lf 876635) (lf 1071938082557026324) (lf 876635) (lf 876635)) (node (lf 68727060930667) (lf 846764694902669326) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326229) (lf 1071984264998666266) (lf 3326229) (lf 3326229)))) (node (node (node (lf 352267) (lf 3244381) (lf 8781713116566119088160) (lf 352267)) (node (lf 1482805) (lf 9298167915131978907694) (lf 8781713150650979549278) (lf 1482805)) (node (lf 66526963769429) (lf 127556637843526) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007267) (lf 1153043558988234766) (lf 2007267) (lf 2007267))) (node (node (lf 88520954929289) (lf 1135002771931029550) (lf 999895880608120874) (lf 88520954929289)) (node (lf 1126003273486450842) (lf 9371909865326282195008) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690051153) (lf 6936696422425988169736) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114816699) (lf 7674737328758622568468) (lf 17114816699) (lf 17114816699))) (node (node (lf 12953329823) (lf 9298239960631389061144) (lf 8117504237917893689392) (lf 12953329823)) (node (lf 680003) (lf 806241099449761800) (lf 680003) (lf 680003)) (node (lf 131407277777123) (lf 990866690986934280) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304359002353) (lf 1153006175592464410) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6789194545579406164104) (lf 7084333443002902364200) (lf 8117504250012521594950) (lf 6789194545579406164104)) (node (lf 5302181903) (lf 1112485875721568288) (lf 5302181903) (lf 5302181903)) (node (lf 1135039063399416036) (lf 999889283538255886) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260709) (lf 9445471644047699640352) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 90119) (lf 3408183) (lf 8781442900588476366880) (lf 90119)) (node (lf 1433647) (lf 9297996775047603634216) (lf 9445804931310846591046) (lf 1433647)) (node (lf 132505178595529) (lf 846775147242684452) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762365821102) (lf 990888681219162126) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1543675923) (lf 3195245) (lf 7674692301558441803812) (lf 1543675923)) (node (lf 1515687) (lf 8855401024664405458996) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 738665108095483912) (lf 14967070931) (lf 14967070931)) (node (lf 8389566549) (lf 720657307058569236) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269909) (lf 8264852997332330070040) (lf 1153030364848504874) (lf 1269909)) (node (lf 4362592315) (lf 8486511190180933402696) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212113) (lf 792708304429465608) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224522429) (lf 8707854076080038838292) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10773348927598900822020) (lf 7896017198347805163550) (lf 9445732861622180626480) (lf 10773348927598900822020)) (node (lf 1035945575865442438) (lf 16576233486) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132506789388457) (lf 792714901499052046) (lf 132506789388457) (lf 132506789388457)) (node (lf 9482770506747171569856) (lf 8117459189826991996954) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 8707755003485306273824) (lf 1006706695)) (node (lf 1450033) (lf 9298185926231953539112) (lf 1062977069367787600) (lf 1450033)) (node (lf 14832804051) (lf 891811144321777712) (lf 14832804051) (lf 14832804051)) (node (lf 13577380161132188794928) (lf 108857557303310) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10268876947) (lf 3424627) (lf 8191291207615796346916) (lf 10268876947)) (node (lf 3825639449) (lf 9150449853951027707962) (lf 3825639449) (lf 3825639449)) (node (lf 14832853205) (lf 666607514460258312) (lf 14832853205) (lf 14832853205)) (node (lf 974951) (lf 792714901499232276) (lf 974951) (lf 974951))) (node (node (lf 18144022454287) (lf 7896044216647034552344) (lf 1071977664975962154) (lf 18144022454287)) (node (lf 12819226783) (lf 9298167937122211463254) (lf 12819226783) (lf 12819226783)) (node (lf 15504023779) (lf 8191147077034557440008) (lf 15504023779) (lf 15504023779)) (node (lf 141304358756543) (lf 7674566195271317061658) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6912532487) (lf 9371783745845017919518) (lf 8117504244514963456060) (lf 6912532487)) (node (lf 128107132035209) (lf 129754385448974) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 891797393312530446) (lf 7315742763) (lf 7315742763)) (node (lf 3211535) (lf 1071941381092212762) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40134926082057) (lf 3211601) (lf 8191345248612301635616) (lf 40134926082057)) (node (lf 16174686377) (lf 8412580084404233699374) (lf 1044957174105358428) (lf 16174686377)) (node (lf 1108003719927611542) (lf 936852084572684348) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 132506789224625) (lf 15569977358) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429642899) (lf 3408255) (lf 8707863092075386617892) (lf 14429642899)) (node (lf 16711622809) (lf 9298276008120105762874) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195679) (lf 7305604282303086018568) (lf 123710025195679) (lf 123710025195679)) (node (lf 1121531563521933496) (lf 8707655917696434176020) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1318945) (lf 9371900836136794882072) (lf 8707709976285125509168) (lf 1318945)) (node (lf 141300197744801) (lf 9372081028500401651824) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789605) (lf 8117459179931387346952) (lf 15369789605) (lf 15369789605)) (node (lf 70927023743041) (lf 8707601877799440515098) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10920724719606218145828) (lf 8412724190796216795166) (lf 9445723861019995635772) (lf 10920724719606218145828)) (node (lf 1925339) (lf 936833390257528858) (lf 1925339) (lf 1925339)) (node (lf 110016824881924623630630988) (lf 990879885126008846) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195163) (lf 9445804907121590779930) (lf 3195163) (lf 3195163)))) (node (node (node (lf 25840603750407) (lf 3162463) (lf 936838887815594020) (lf 25840603750407)) (node (lf 64325524299813) (lf 9298194936729743179822) (lf 9445804952201567518828) (lf 64325524299813)) (node (lf 53332287234073) (lf 127557308932176) (lf 53332287234073) (lf 53332287234073)) (node (lf 2023651) (lf 1071986461069115406) (lf 2023651) (lf 2023651))) (node (node (lf 720660063086346376) (lf 1135012667535679552) (lf 1153018270220419114) (lf 720660063086346376)) (node (lf 68723839311931) (lf 9371954901322555981888) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329689) (lf 8117288043145546956808) (lf 70925010329689) (lf 70925010329689)) (node (lf 2072701) (lf 8707754996888236507156) (lf 2072701) (lf 2072701))) (node (node (lf 15101075617) (lf 6420223629252828135454) (lf 8781587024572645507120) (lf 15101075617)) (node (lf 1736904) (lf 999897532694511624) (lf 1736904) (lf 1736904)) (node (lf 9076870068535266394310) (lf 1071931485487562760) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304358969537) (lf 792718202718519322) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 8560118009301034123400) (lf 9150368779262130241576) (lf 8781587036667273412678) (lf 8560118009301034123400)) (node (lf 14027448519) (lf 936836688792412192) (lf 14027448519) (lf 14027448519)) (node (lf 62129856897071) (lf 1153011673150554126) (lf 62129856897071) (lf 62129856897071)) (node (lf 3457321) (lf 936836688792338464) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 846764696781946912) (lf 155659)) (node (lf 61026049810471) (lf 8265006128515753967656) (lf 1062963868517204048) (lf 61026049810471)) (node (lf 131955422773448) (lf 1062947929356861476) (lf 131955422773448) (lf 131955422773448)) (node (lf 70926084202605) (lf 1071953475719790606) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 5570256915) (lf 3342701) (lf 1044938478649311268) (lf 5570256915)) (node (lf 1466535) (lf 8855446060660679245876) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 891787497707782152) (lf 16846119067) (lf 16846119067)) (node (lf 16980582645) (lf 7674566191972782178324) (lf 16980582645) (lf 16980582645))) (node (node (lf 1319061) (lf 6862945483724127797272) (lf 127557308121130) (lf 1319061)) (node (lf 4228341791) (lf 9371972920119112007752) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490593) (lf 74772696612872) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872513899808129212) (lf 8781650059574266019860) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15369281699) (lf 8855247890182446678046) (lf 8781713125362212110384) (lf 15369281699)) (node (lf 48933166964745) (lf 135801497583630) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803273) (lf 81369766199310) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162371) (lf 8781541976481743814682) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 8117504229121800667168) (lf 4764852231)) (node (lf 4362477615) (lf 6862999539014284247086) (lf 999920069864292440) (lf 4362477615)) (node (lf 16443416725) (lf 990890336124108848) (lf 16443416725) (lf 16443416725)) (node (lf 141303419363561) (lf 1062958370958917646) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117110136316053) (lf 3408249) (lf 9445669804630327558180) (lf 117110136316053)) (node (lf 8120705081) (lf 9371846811632964010042) (lf 8120705081) (lf 8120705081)) (node (lf 16980353237) (lf 7674512142180183867400) (lf 16980353237) (lf 16980353237)) (node (lf 2023655) (lf 990873288056324116) (lf 2023655) (lf 2023655))) (node (node (lf 17044242358287) (lf 8265006119719660945432) (lf 1071978764487606314) (lf 17044242358287)) (node (lf 70922862583857) (lf 8855473106447699329120) (lf 70922862583857) (lf 70922862583857)) (node (lf 15504007331) (lf 9445525674049088651272) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099734106302) (lf 1044923084815204378) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15503532199) (lf 9150449838557864919070) (lf 8781587031169715273788) (lf 15503532199)) (node (lf 745549) (lf 140749501890574) (lf 745549) (lf 745549)) (node (lf 16040960235) (lf 999883785980035086) (lf 16040960235) (lf 16040960235)) (node (lf 3375377) (lf 8707854079378573721626) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110512261243017) (lf 3342673) (lf 9445723845626832846880) (lf 110512261243017)) (node (lf 434227) (lf 9298023799943902789678) (lf 1062977070173093980) (lf 434227)) (node (lf 48934106603545) (lf 1112511166368432188) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445818464107209818288) (lf 999920069864292366) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1253401) (lf 810731500307120152) (lf 1153049058962571300) (lf 1253401)) (node (lf 67623924883483) (lf 8265042170506912530496) (lf 67623924883483) (lf 67623924883483)) (node (lf 9371954918371161194702) (lf 8191047997842755108872) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8389615675) (lf 7674692292762348781588) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509830175) (lf 9298122867041077215256) (lf 891809489148756016) (lf 6509830175)) (node (lf 141300197630113) (lf 806225706286743560) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638241445) (lf 9445624753240890982408) (lf 15638241445) (lf 15638241445)) (node (lf 70926889590849) (lf 846761396367867930) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 128104984289447) (lf 8855464062964560855070) (lf 9445732868219250393148) (lf 128104984289447)) (node (lf 7315628109) (lf 1062947928685772826) (lf 7315628109) (lf 7315628109)) (node (lf 13429788191944845590604) (lf 1071944679626637326) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3326235) (lf 7305649331493499338784) (lf 3326235) (lf 3326235)))) (node (node (node (lf 5435940873) (lf 3318163) (lf 1062939679261016100) (lf 5435940873)) (node (lf 93091568007182266614972436) (lf 8264979113515059462196) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103972048137830297449857048) (lf 127558114238556) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056403) (lf 6493947549655459119124) (lf 2056403) (lf 2056403))) (node (node (lf 828750302635262088) (lf 1144024264971190283) (lf 990895278289027114) (lf 828750302635262088)) (node (lf 1423205656265465914) (lf 9150666030031676768320) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 70925010329633) (lf 8781370829800298774536) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889361469) (lf 8117504222524730900500) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 2885984291) (lf 9297915704756752678942) (lf 127555160703024) (lf 2885984291)) (node (lf 1630279) (lf 1071931485487259656) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 8781641045777941495816) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224751857) (lf 8707655920994969059354) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 10994736881380318601226) (lf 7084360464600666636328) (lf 1062958370959065158) (lf 10994736881380318601226)) (node (lf 16040714439) (lf 98417028825120) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332567638062) (lf 114354578341902) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3244331) (lf 127554086584352) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277117) (lf 8707709967489032486944) (lf 77978150488493595035746308)) (node (lf 91277957943850287122137102) (lf 9371810772940340330536) (lf 1044956073788407888) (lf 91277957943850287122137102)) (node (lf 14430150867) (lf 108863664209962) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202545) (lf 103359999082510) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 7674737337554715590692) (lf 7748434236364146507923)) (node (lf 2023615) (lf 9298194940028278063156) (lf 2023615) (lf 2023615)) (node (lf 105181121531399715726983244) (lf 999873890375286792) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980549861) (lf 1044923084412551188) (lf 16980549861) (lf 16980549861))) (node (node (lf 1810593) (lf 8264925054926368129048) (lf 120952453791786) (lf 1810593)) (node (lf 8523341855) (lf 9372026963314640552008) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942032) (lf 1062924286098227208) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023726687) (lf 8781713109969049321492) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125906229469349) (lf 7084387480700872769566) (lf 891816086218522684) (lf 125906229469349)) (node (lf 15638012103) (lf 135802302988302) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 1062930883167813646) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3318163) (lf 1044949473094664218) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3457353) (lf 8781587015776552484896) (lf 13355901063)) (node (lf 7583834161) (lf 9297969756748374245422) (lf 1062971565098647640) (lf 7583834161)) (node (lf 48934106587207) (lf 1071953475719815216) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303419363505) (lf 990906273405468686) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2080579607) (lf 3506553) (lf 1062939679261392932) (lf 2080579607)) (node (lf 12416622761) (lf 8855446063959214129210) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 8707529810309797806088) (lf 53332690001951) (lf 53332690001951)) (node (lf 13872528070710259515448) (lf 1153002877057581076) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86441664369572614550765582) (lf 9371810764144247308312) (lf 1071986461069115434) (lf 86441664369572614550765582)) (node (lf 70922862469153) (lf 9372063005305799114848) (lf 70922862469153) (lf 70922862469153)) (node (lf 59930162520101) (lf 8117414143935113560072) (lf 59930162520101) (lf 59930162520101)) (node (lf 2105473) (lf 738675004102967322) (lf 2105473) (lf 2105473))) (node (node (lf 15503581351) (lf 8265042151815214858270) (lf 127555966009404) (lf 15503581351)) (node (lf 876623) (lf 990890334245060628) (lf 876623) (lf 876623)) (node (lf 16846282987) (lf 1153006175592333326) (lf 16846282987) (lf 16846282987)) (node (lf 3195157) (lf 8707863086577828479002) (lf 3195157) (lf 3195157)))) (node (node (node (lf 900812294652502150) (lf 3227993) (lf 9445732852826087604256) (lf 900812294652502150)) (node (lf 1482931) (lf 9298113871936450363438) (lf 9445795936206219739228) (lf 1482931)) (node (lf 66526426882121) (lf 1071960072789655603) (lf 66526426882121) (lf 66526426882121)) (node (lf 958563) (lf 1153042459476590606) (lf 958563) (lf 958563))) (node (node (lf 48930482233353) (lf 1008893184392585246) (lf 891809487940616234) (lf 48930482233353)) (node (lf 138001394393243) (lf 9371846814931498893376) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918370892693662) (lf 9445426594857286320136) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980599003) (lf 1044938477575569428) (lf 16980599003) (lf 16980599003))) (node (node (lf 53330676293657) (lf 9150593950447406153752) (lf 8707755012281399296048) (lf 53330676293657)) (node (lf 9445602264933595480224) (lf 720650715156185096) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9003074085041039229092) (lf 1044949471886704648) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926621089857) (lf 990876586591207450) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 128104447385737) (lf 9298239963929923944478) (lf 8781713131959281877052) (lf 128104447385737)) (node (lf 7449747535) (lf 135800423792672) (lf 7449747535) (lf 7449747535)) (node (lf 139104396091621) (lf 891802890870751246) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326241) (lf 8191093047033168429088) (lf 3326241) (lf 3326241)))) (node (node (node (lf 3288604681) (lf 3490145) (lf 792723700276658212) (lf 3288604681)) (node (lf 9002839869819446395028) (lf 8265006135112823734324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8255152219) (lf 129757942800492) (lf 8255152219) (lf 8255152219)) (node (lf 1728691) (lf 693635712381304852) (lf 1728691) (lf 1728691))) (node (node (lf 10404224882845061103626) (lf 1135032458745249859) (lf 1071960072789655594) (lf 10404224882845061103626)) (node (lf 1548475) (lf 9372062987713613070400) (lf 1548475) (lf 1548475)) (node (lf 70925010313297) (lf 7305649318299359805448) (lf 70925010313297) (lf 70925010313297)) (node (lf 68726792364093) (lf 8781587009179482718228) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1017911383462019235) (lf 7895990176750040891422) (lf 8191345257408394657840) (lf 1017911383462019235)) (node (lf 98531217821735768159698950) (lf 98416625664014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608659625) (lf 1062977064535949320) (lf 128108608659625) (lf 128108608659625)) (node (lf 141304224686273) (lf 7674692296060883664922) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1548465) (lf 9150395800859894513704) (lf 8707854103567829532742) (lf 1548465)) (node (lf 6510223439) (lf 127554087215136) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735759) (lf 15569600526) (lf 140203907735759) (lf 140203907735759)) (node (lf 3440943) (lf 6936768493214165762080) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 8191147090228696973344) (lf 155653)) (node (lf 1941669) (lf 8264979106917989695528) (lf 9445732873716808532038) (lf 1941669)) (node (lf 7584096337) (lf 1153019921635999776) (lf 7584096337) (lf 7584096337)) (node (lf 9372026984762366017742) (lf 891809487940616206) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1225023082331373582) (lf 3408231) (lf 8781442902787499622436) (lf 1225023082331373582)) (node (lf 93696104730989123072213014) (lf 9298059832039456702516) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 666607512983814152) (lf 14832853203) (lf 14832853203)) (node (lf 8121131093) (lf 8781343814799604269076) (lf 8121131093) (lf 8121131093))) (node (node (lf 12550660251) (lf 7379409281792660979736) (lf 127556636950570) (lf 12550660251)) (node (lf 16980091061) (lf 8855401035659521736776) (lf 16980091061) (lf 16980091061)) (node (lf 70925010280481) (lf 1044925282630533128) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304224719085) (lf 1071938082557329428) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10773132748219717271556) (lf 6862999530218191224862) (lf 1044957171152568368) (lf 10773132748219717271556)) (node (lf 963883583378350214) (lf 90167939727374) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 128108608430249) (lf 720657306387382286) (lf 128108608430249) (lf 128108608430249)) (node (lf 141303419248833) (lf 8707709964190497603610) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 8117459193125526880288) (lf 2483101701)) (node (lf 130854635831471) (lf 8265105207707556298792) (lf 8707863116264642429008) (lf 130854635831471)) (node (lf 981902380739747986) (lf 130849266098218) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 70926083956785) (lf 1071960072789655566) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10182981059645284720658) (lf 3482023) (lf 8707755005684329529380) (lf 10182981059645284720658)) (node (lf 1515577) (lf 9372062981116543303732) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441812044) (lf 5682263782215928414216) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 16443416757) (lf 7674584206371291693076) (lf 16443416757) (lf 16443416757))) (node (node (lf 990895282853200020) (lf 8855247886883911794712) (lf 999920069864292394) (lf 990895282853200020)) (node (lf 12819325103) (lf 8486511197877514797142) (lf 12819325103) (lf 12819325103)) (node (lf 1859683) (lf 7674638242969750470664) (lf 1859683) (lf 1859683)) (node (lf 141304358985919) (lf 6493974574551758274586) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 3154436131) (lf 8855274911780210950174) (lf 8781541995173441486908) (lf 3154436131)) (node (lf 15638077641) (lf 120958292295694) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052578913616040) (lf 84665214124046) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227913) (lf 999883785980543002) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2751668233) (lf 3293515) (lf 1062937480238137376) (lf 2751668233)) (node (lf 106114751783081) (lf 9371783754641110941742) (lf 1071986461069115480) (lf 106114751783081)) (node (lf 122609976533143) (lf 1112497972228702268) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057660081) (lf 1153035862406725646) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893319) (lf 3416479) (lf 8781641061171104284708) (lf 10268893319)) (node (lf 16711688377) (lf 9150666026733141884986) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 693629112224530440) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153058410315284712) (lf 8117360107336654782484) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 999903581619609754) (lf 9298059816646293913624) (lf 8117414165925346115632) (lf 999903581619609754)) (node (lf 96718788228420168508112928) (lf 9372081021903331885156) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15638241507) (lf 9445579717244617195528) (lf 15638241507) (lf 15638241507)) (node (lf 70927023808625) (lf 738675007189975066) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 31339370061861) (lf 8265105202209998159902) (lf 1044956072446230588) (lf 31339370061861)) (node (lf 99740291233317385855844362) (lf 806232304564568090) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 68727060930661) (lf 891800691847462926) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473689) (lf 1153049058291482650) (lf 3473689) (lf 3473689)))) (node (node (node (lf 3154370575) (lf 3277149) (lf 9445795903220870905888) (lf 3154370575)) (node (lf 33538930286613) (lf 9371954891426951331886) (lf 9445795937305731367006) (lf 33538930286613)) (node (lf 48933972287513) (lf 1062958370958917683) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007251) (lf 129757942218766) (lf 2007251) (lf 2007251))) (node (node (lf 88520954912905) (lf 837768491234181172) (lf 127555160375338) (lf 88520954912905)) (node (lf 1126004372998078618) (lf 8855446067257749012544) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329693) (lf 7305631303900850290696) (lf 70925010329693) (lf 70925010329693)) (node (lf 16846250171) (lf 891794095985967124) (lf 16846250171) (lf 16846250171))) (node (node (lf 15100813471) (lf 9298275989428408090648) (lf 8191291214212866113584) (lf 15100813471)) (node (lf 811075) (lf 846775145363636232) (lf 811075) (lf 811075)) (node (lf 131407277777095) (lf 999873890375893000) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304359002337) (lf 6936768489915630878746) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8560118009301034123428) (lf 7895990182247599030312) (lf 8191291226307494019142) (lf 8560118009301034123428)) (node (lf 7449862223) (lf 846775146974248992) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 127554354970638) (lf 1957999) (lf 1957999)) (node (lf 3309861) (lf 792721498568998944) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 9445525687243228184608) (lf 155655)) (node (lf 26941189349391) (lf 9371783751342576058408) (lf 990906273405534288) (lf 26941189349391)) (node (lf 132506252353737) (lf 1112492473059868708) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762097385646) (lf 999895880608120846) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1812111379) (lf 3244397) (lf 846766895805202468) (lf 1812111379)) (node (lf 1515671) (lf 9150548929844295155764) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 74769609375752) (lf 16846151899) (lf 16846151899)) (node (lf 8389566517) (lf 6493974571253223391252) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684845205) (lf 9150296712871999160344) (lf 114355115524138) (lf 12684845205)) (node (lf 4362592303) (lf 9150593976835685220424) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490653) (lf 846751500763217928) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345131228) (lf 8781641052375011262484) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10773348927599102173188) (lf 8264952079822667284510) (lf 1062977067220303920) (lf 10773348927599102173188)) (node (lf 1646665) (lf 96760446189582) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 846758097832804366) (lf 136904835899593) (lf 136904835899593)) (node (lf 9482770506746634698944) (lf 8191246166121964421146) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1543577607) (lf 3522881) (lf 8781541979780278698016) (lf 1543577607)) (node (lf 35737416622121) (lf 9298239969427482083368) (lf 1071984268622544976) (lf 35737416622121)) (node (lf 14295916693) (lf 936847140595564592) (lf 14295916693) (lf 14295916693)) (node (lf 132507192107241) (lf 990900775847247886) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295408787) (lf 3539315) (lf 1044949473765752868) (lf 14295408787)) (node (lf 8120639541) (lf 9298023806540972556346) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 6493920521460625080328) (lf 139103322218709) (lf 139103322218709)) (node (lf 974935) (lf 846758097832984596) (lf 974935) (lf 974935))) (node (node (lf 34636831121435) (lf 8486340027006813945880) (lf 1153042459476590634) (lf 34636831121435)) (node (lf 17114325167) (lf 9150666042126304673878) (lf 17114325167) (lf 17114325167)) (node (lf 15772459235) (lf 1044931879700398088) (lf 15772459235) (lf 15772459235)) (node (lf 140204578824415) (lf 720660608680460314) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 11342766243) (lf 8412580075608140677150) (lf 8191291220809935880252) (lf 11342766243)) (node (lf 1044949476249747592) (lf 130849266098190) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449960491) (lf 936833390257324046) (lf 7449960491) (lf 7449960491)) (node (lf 3260687) (lf 1153006175592841242) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79791760605869319544422404) (lf 3244369) (lf 1044956070567182368) (lf 79791760605869319544422404)) (node (lf 16174817457) (lf 8486367060699206123566) (lf 8707863122861712195676) (lf 16174817457)) (node (lf 1108007568553853078) (lf 1112503469786923068) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419117745) (lf 129749620555790) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671546503) (lf 3441023) (lf 8781650068370359042084) (lf 10671546503)) (node (lf 33539064422427) (lf 9372062984415078187066) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025162911) (lf 7674539163777948139528) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153058410315186360) (lf 8781442893991406600212) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214846489) (lf 8265105198911463276568) (lf 8781496952580097933360) (lf 2214846489)) (node (lf 141300197728417) (lf 9372081032898448162936) (lf 141300197728417) (lf 141300197728417)) (node (lf 134706081112293) (lf 8191246156226359771144) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023611969) (lf 8781388854094412939290) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10920724715757726105608) (lf 8855446048566051340318) (lf 1044957171957874748) (lf 10920724715757726105608)) (node (lf 15705260238) (lf 936847139119169562) (lf 15705260238) (lf 15705260238)) (node (lf 13429788193594314408036) (lf 999887084514967566) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244315) (lf 738678302637850656) (lf 3244315) (lf 3244315)))) (node (node (node (lf 81605370723245044522893318) (lf 3211615) (lf 90165859401764) (lf 81605370723245044522893318)) (node (lf 93089501971846011145191444) (lf 9298239972726016966702) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 66526963769369) (lf 1062963873282097232) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023635) (lf 1153051255569743886) (lf 2023635) (lf 2023635))) (node (node (lf 828750302635278484) (lf 963880277192015883) (lf 891816085010481194) (lf 828750302635278484)) (node (lf 68723570860085) (lf 9298185939426093072448) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690018337) (lf 8191075019440519381000) (lf 53332690018337) (lf 53332690018337)) (node (lf 68727732019293) (lf 8781541973183208931348) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1008911880453079192) (lf 6641584558137745408030) (lf 9445669811227397324848) (lf 1008911880453079192)) (node (lf 1867976) (lf 127555362422792) (lf 1867976) (lf 1867976)) (node (lf 9076870068535266394278) (lf 8191345235418162102280) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304358904033) (lf 8117360110635189665818) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8560118009301034107016) (lf 9297942731852075089960) (lf 9445669823322025230406) (lf 8560118009301034107016)) (node (lf 14966989007) (lf 936847139521822752) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574767) (lf 96760244813838) (lf 69826572574767) (lf 69826572574767)) (node (lf 3522857) (lf 87966836146208) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 286739) (lf 3178813) (lf 8117414157129253093408) (lf 286739)) (node (lf 34637770743823) (lf 8855301938875533361192) (lf 1071971067906162768) (lf 34637770743823)) (node (lf 131956429430990) (lf 1071946878650048548) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129856946257) (lf 1153018270220419086) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10403094675) (lf 3162479) (lf 8707709969688055742500) (lf 10403094675)) (node (lf 1466519) (lf 9298167918430513791028) (lf 1466519) (lf 1466519)) (node (lf 9224371956933029675162) (lf 936823494652575752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114405) (lf 720657310145576980) (lf 16712114405) (lf 16712114405))) (node (node (lf 12684894357) (lf 7084306412609045069848) (lf 1062963868517138474) (lf 12684894357)) (node (lf 8523341883) (lf 9371981927318366765128) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474257) (lf 990866690986557448) (lf 141302345474257) (lf 141302345474257)) (node (lf 9335178535360133824700) (lf 9445732846229017837588) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229436579) (lf 9150395795362336374814) (lf 9445795912016963928112) (lf 125906229436579)) (node (lf 48933703852041) (lf 103358119960590) (lf 48933703852041) (lf 48933703852041)) (node (lf 136905372803241) (lf 990873288056143886) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227907) (lf 936833390794637338) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3227975) (lf 8191291205416773091360) (lf 10134560903)) (node (lf 7583703087) (lf 7084360467899201519662) (lf 1062970465587003480) (lf 7583703087)) (node (lf 1098999269653364884) (lf 999897535378866224) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192074449) (lf 1071965570347876366) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295670933) (lf 3424633) (lf 990882084149723172) (lf 14295670933)) (node (lf 3825541145) (lf 9298113878533520130106) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520916) (lf 8117233999950018412552) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023639) (lf 127553281277972) (lf 2023639) (lf 2023639))) (node (node (lf 34636696870927) (lf 8855301930079440338968) (lf 129757942218794) (lf 34636696870927)) (node (lf 35738221944865) (lf 9150666047623862812768) (lf 35738221944865) (lf 35738221944865)) (node (lf 15772442787) (lf 7305757404690416893960) (lf 15772442787) (lf 15772442787)) (node (lf 9445881521099733975230) (lf 8707583863400931000346) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11745419427) (lf 9298023791147809767454) (lf 9445669817824467091516) (lf 11745419427)) (node (lf 876621) (lf 806232304161914900) (lf 876621) (lf 876621)) (node (lf 15906726115) (lf 127553683800078) (lf 15906726115) (lf 15906726115)) (node (lf 3457297) (lf 8781641055673546145818) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92369178402950) (lf 3162451) (lf 1044957170078826528) (lf 92369178402950)) (node (lf 483379) (lf 9371810776238875213870) (lf 1071984269427851356) (lf 483379)) (node (lf 53332287348809) (lf 127555966754876) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445818464106941382832) (lf 127558113525774) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 18143619751945) (lf 837753098071392280) (lf 8781713118765142343716) (lf 18143619751945)) (node (lf 94905178124558541550665770) (lf 8855337980866691924032) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8265145767599913156766) (lf 1044919785072312328) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8523833403) (lf 846758099712180244) (lf 8523833403) (lf 8523833403))) (node (node (lf 53330676293663) (lf 9371909843336049639448) (lf 8117459201921619902512) (lf 53330676293663)) (node (lf 7121298999747529801888) (lf 806229004821676040) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16443613413) (lf 936823495189987336) (lf 16443613413) (lf 16443613413)) (node (lf 70926889525313) (lf 891797393312661530) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 128104447402121) (lf 9298185920734395400222) (lf 1062977068025610300) (lf 128104447402121)) (node (lf 1695823) (lf 1071941381091909658) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314358860) (lf 90162772344846) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3359007) (lf 7674584212968361459744) (lf 3359007) (lf 3359007)))) (node (node (node (lf 3288604687) (lf 3342687) (lf 1071946878649974820) (lf 3288604687)) (node (lf 6936804533563976614036) (lf 8855274923874838855732) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1794139) (lf 1062970470351863900) (lf 1794139) (lf 1794139)) (node (lf 2056371) (lf 6936669407425293664276) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 1144024264971190339) (lf 999902477677985834) (lf 1269787)) (node (lf 1423205656064114740) (lf 9298239982621621616704) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 53332555800657) (lf 738665108498317320) (lf 53332555800657) (lf 53332555800657)) (node (lf 68727329366109) (lf 8191291198819703324692) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6644080675) (lf 6641611579735509680158) (lf 1062946276331159600) (lf 6644080675)) (node (lf 56630687899719) (lf 1071955126732570632) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404901) (lf 9445723832432693313544) (lf 132506789404901) (lf 132506789404901)) (node (lf 141304224751841) (lf 8781442897289941483546) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 10994736881380117200906) (lf 7379508369780556333096) (lf 1071965570348023878) (lf 10994736881380117200906)) (node (lf 16040845519) (lf 990890335050367008) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090855) (lf 5905924110) (lf 132507192090855) (lf 132507192090855)) (node (lf 3260715) (lf 1062937480237760544) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204359) (lf 3309885) (lf 8781496943784004911136) (lf 1204359)) (node (lf 131404458762415) (lf 7896107275837910876200) (lf 8707854109065387671632) (lf 131404458762415)) (node (lf 14698586323) (lf 114361222430762) (lf 14698586323) (lf 14698586323)) (node (lf 62129856716849) (lf 990895278289027086) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 3342703) (lf 891802892078989348) (lf 1220629)) (node (lf 1368215) (lf 9150666023434607001652) (lf 1368215) (lf 1368215)) (node (lf 12839366271999406669900) (lf 127552475742216) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 16980549845) (lf 8707583860102396117012) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832607393) (lf 9371729699350954491928) (lf 15569977386) (lf 14832607393)) (node (lf 12953575611) (lf 9372062992111659581512) (lf 12953575611) (lf 12953575611)) (node (lf 1013431976714698912) (lf 1071931485487185928) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 115457138711704186634747966) (lf 9445795896623801139220) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15369412773) (lf 7379535385880762466334) (lf 8117459208518689669180) (lf 15369412773)) (node (lf 13490512009) (lf 108863664209934) (lf 13490512009) (lf 13490512009)) (node (lf 9150666052579048063144) (lf 1071938082556772366) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326211) (lf 8707800036183045177370) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 9445669802431304302624) (lf 13356032135)) (node (lf 11216124835161333678120) (lf 7084387489496965791790) (lf 1071978764487606360) (lf 11216124835161333678120)) (node (lf 52232775721031) (lf 1071955129416925232) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507191877809) (lf 999913472794427406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5838675991) (lf 3539321) (lf 1071946878650351652) (lf 5838675991)) (node (lf 12416622745) (lf 9298167921729048674362) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 8781316786604770230280) (lf 69825498701855) (lf 69825498701855)) (node (lf 113643749955258445950812216) (lf 6936768486617095995412) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122606352326811) (lf 7896107267041817853976) (lf 1153051255569743914) (lf 122606352326811)) (node (lf 96718788228421268288241712) (lf 9372081019704308629600) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 64328745918501) (lf 8191201120230085984264) (lf 64328745918501) (lf 64328745918501)) (node (lf 70927023841401) (lf 6493992588950267789338) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15503515783) (lf 9150485867354883948574) (lf 1062952873400926268) (lf 15503515783)) (node (lf 647179) (lf 127555362521108) (lf 647179) (lf 647179)) (node (lf 1126030764565946594) (lf 738678302235164686) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3227925) (lf 8781650062872800903194) (lf 3227925) (lf 3227925)))) (node (node (node (lf 109962438312073) (lf 3277145) (lf 1062977066146562080) (lf 109962438312073)) (node (lf 1532083) (lf 8855401021365870575662) (lf 9445804943405474496604) (lf 1532083)) (node (lf 48934106505241) (lf 936857586157355078) (lf 48934106505241) (lf 48934106505241)) (node (lf 111830139851395718072385586) (lf 127558247759886) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84628054144109948558278664) (lf 1134993975838007326) (lf 936845484885409834) (lf 84628054144109948558278664)) (node (lf 855787295844221082) (lf 9298113881832055013440) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371950412022486253726) (lf 6051252706886319079432) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980598971) (lf 8707709960891962720276) (lf 16980598971) (lf 16980598971))) (node (node (lf 6510092321) (lf 9298167903037351002136) (lf 8781541988576371720240) (lf 6510092321)) (node (lf 9445602264933327044768) (lf 1112477078017802248) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1892455) (lf 8707800026287440527368) (lf 1892455) (lf 1892455)) (node (lf 70926620958785) (lf 999883785980166170) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 128105521225897) (lf 9298275992726942973982) (lf 9445795918614033694780) (lf 128105521225897)) (node (lf 5436465167) (lf 792721498770374688) (lf 5436465167) (lf 5436465167)) (node (lf 16175177957) (lf 936838887815544846) (lf 16175177957) (lf 16175177957)) (node (lf 3178789) (lf 1044925284241145888) (lf 3178789) (lf 3178789)))) (node (node (node (lf 5436088329) (lf 3514795) (lf 8117360116132747804708) (lf 5436088329)) (node (lf 9002857884217955877012) (lf 8855301945472603127860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241869851) (lf 130857453862963) (lf 6241869851) (lf 6241869851)) (node (lf 9224480056518695862450) (lf 8117261028144852451348) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404368998033136959498) (lf 1135039055815114819) (lf 1153024867290284074) (lf 10404368998033136959498)) (node (lf 16980091067) (lf 9372081002112122585152) (lf 16980091067) (lf 16980091067)) (node (lf 53332555735073) (lf 7674584199774221926408) (lf 53332555735073) (lf 53332555735073)) (node (lf 114852675792889672658419772) (lf 9445669795834234535956) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1351717) (lf 8486285987109820284958) (lf 1044956071640924208) (lf 1351717)) (node (lf 127008023060679) (lf 135800021008398) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 8781713103371979554824) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304224555201) (lf 846761398247063578) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15906349233) (lf 9297969753449839362088) (lf 8781641079862801956934) (lf 15906349233)) (node (lf 7583965263) (lf 1062947929088426016) (lf 7583965263) (lf 7583965263)) (node (lf 131407411994799) (lf 129749620178958) (lf 131407411994799) (lf 131407411994799)) (node (lf 3178801) (lf 7305703374689027883040) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 286725) (lf 3473717) (lf 1044931881311010848) (lf 286725)) (node (lf 1941693) (lf 8412553059507934543912) (lf 8781713137456840015942) (lf 1941693)) (node (lf 101553901350691461298487368) (lf 98417296883748) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9372026984762366017710) (lf 936845484885409806) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1225023082331373576) (lf 3424615) (lf 9445525689442251440164) (lf 1225023082331373576)) (node (lf 1515699) (lf 9371846808334429126708) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 693629111150690312) (lf 16846135515) (lf 16846135515)) (node (lf 8121131061) (lf 9445426601454356086804) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983952621714) (lf 7822131139562495524888) (lf 1062958370958917674) (lf 981886983952621714)) (node (lf 2072765) (lf 9150548940839411433544) (lf 2072765) (lf 2072765)) (node (lf 106390194929471084095537184) (lf 8707601867903835865096) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224719069) (lf 8191345242015231868948) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10773348927599102173218) (lf 7084360459103108497438) (lf 8707863098672456384560) (lf 10773348927599102173218)) (node (lf 1035941177416278150) (lf 135800692178958) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136905372803301) (lf 738671705165299726) (lf 136905372803301) (lf 136905372803301)) (node (lf 9482770506747171700960) (lf 9445579727140221845530) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 8191246169420499304480) (lf 2483200005)) (node (lf 1071961176731410598) (lf 8855446054063609479208) (lf 8781650092559614853200) (lf 1071961176731410598)) (node (lf 1744981) (lf 130853897093162) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323242032) (lf 1153024867290284046) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10182981059645083369476) (lf 3359091) (lf 936838888352776228) (lf 10182981059645083369476)) (node (lf 4362543157) (lf 9372080995515052818484) (lf 4362543157) (lf 4362543157)) (node (lf 123709890978005) (lf 5903624711100845686792) (lf 123709890978005) (lf 123709890978005)) (node (lf 991351) (lf 8117306064141126238228) (lf 991351) (lf 991351))) (node (node (lf 1302559) (lf 9297969744653746339864) (lf 127558113525802) (lf 1302559)) (node (lf 12819325087) (lf 8855446079352376918102) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 792708307113869320) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887647) (lf 6936696432321592819738) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6912532515) (lf 9150422816960100646942) (lf 9445624781828193304636) (lf 6912532515)) (node (lf 14027399305) (lf 122057803939854) (lf 14027399305) (lf 14027399305)) (node (lf 1925227) (lf 792718200033984526) (lf 1925227) (lf 1925227)) (node (lf 3326217) (lf 127553684307994) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899151881) (lf 3342667) (lf 1071944679627096096) (lf 4899151881)) (node (lf 132503030849705) (lf 7379562416274619760686) (lf 1153051255569743960) (lf 132503030849705)) (node (lf 1108007568553951430) (lf 936852081955274803) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419314385) (lf 120952453791758) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14429659287) (lf 3359103) (lf 9445723847825856102436) (lf 14429659287)) (node (lf 12416524441) (lf 9298239979323086733370) (lf 12416524441) (lf 12416524441)) (node (lf 123710025195735) (lf 6493947543058389352456) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445854497302812360888) (lf 8191147083631627206676) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 999903581619609750) (lf 9371846792941266337816) (lf 8191201142220318539824) (lf 999903581619609750)) (node (lf 106115691323553) (lf 9298276037806919712880) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108474425509) (lf 7674737322161552801800) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023808609) (lf 8117306067439661121562) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 26940786647049) (lf 8412679154799943008286) (lf 8707854098070271393852) (lf 26940786647049)) (node (lf 1794255) (lf 806241100657721370) (lf 1794255) (lf 1794255)) (node (lf 62129722662989) (lf 936836688792256526) (lf 62129722662989) (lf 62129722662989)) (node (lf 3490073) (lf 8781713113267584204826) (lf 3490073) (lf 3490073)))) (node (node (node (lf 5301854223) (lf 3293533) (lf 846766893926006820) (lf 5301854223)) (node (lf 31339638464533) (lf 9298185929530488422446) (lf 9445804944504986124382) (lf 31339638464533)) (node (lf 66526426865689) (lf 114361222496336) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007219) (lf 130857453862926) (lf 2007219) (lf 2007219))) (node (node (lf 101715094446217) (lf 1080962874132160564) (lf 1062946276330831914) (lf 101715094446217)) (node (lf 1548349) (lf 9150593972437638709312) (lf 1548349) (lf 1548349)) (node (lf 53332690051105) (lf 7674566185375712411656) (lf 53332690051105) (lf 53332690051105)) (node (lf 16846119099) (lf 8117459186528457113620) (lf 16846119099) (lf 16846119099))) (node (node (lf 12953329817) (lf 9372062965723380514840) (lf 1044949474571059248) (lf 12953329817)) (node (lf 15369674953) (lf 936847137911209992) (lf 15369674953) (lf 15369674953)) (node (lf 131407143526599) (lf 127552476348424) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304359002305) (lf 7305703371390492999706) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8560081976655523119240) (lf 8264925063722461151272) (lf 1044949476047454278) (lf 8560081976655523119240)) (node (lf 6375989263) (lf 1112492472791433248) (lf 6375989263) (lf 6375989263)) (node (lf 62129856929895) (lf 1062939679260966926) (lf 62129856929895) (lf 62129856929895)) (node (lf 3326245) (lf 846764694902751264) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286727) (lf 3359035) (lf 7305757417884556427296) (lf 286727)) (node (lf 61026184060971) (lf 7379562412976084877352) (lf 999913472794493008) (lf 61026184060971)) (node (lf 1080987069898670280) (lf 936847139790258212) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9372022478413690945710) (lf 127555160375310) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5570207763) (lf 3260781) (lf 8117414159328276348964) (lf 5570207763)) (node (lf 2023609) (lf 9298122882434240004148) (lf 2023609) (lf 2023609)) (node (lf 14967070875) (lf 792708304429236232) (lf 14967070875) (lf 14967070875)) (node (lf 7852564533) (lf 6936696429023057936404) (lf 7852564533) (lf 7852564533))) (node (node (lf 1548443) (lf 9297870665461944008728) (lf 990906273405468714) (lf 1548443)) (node (lf 4362592287) (lf 9298167929425630068808) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 891787497708011528) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872513900345131196) (lf 9445723839029763080212) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11342749859) (lf 8412526032412612132894) (lf 1071984266475061296) (lf 11342749859)) (node (lf 48933703852103) (lf 98418102239246) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835899561) (lf 891794094777597966) (lf 136904835899561) (lf 136904835899561)) (node (lf 9482770504547611443392) (lf 1044943975536443418) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 9445624766435030515744) (lf 2617319431)) (node (lf 3288719401) (lf 9298275998224501112872) (lf 8781713142954398154832) (lf 3288719401)) (node (lf 16443482325) (lf 1112503468981616688) (lf 16443482325) (lf 16443482325)) (node (lf 141303419363565) (lf 999907975236206606) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12147957909) (lf 3252619) (lf 8707800041680603316260) (lf 12147957909)) (node (lf 4362543145) (lf 7896107285733515526202) (lf 4362543145) (lf 4362543145)) (node (lf 15101305045) (lf 6936642379230459625480) (lf 15101305045) (lf 15101305045)) (node (lf 2040055) (lf 891794094777778196) (lf 2040055) (lf 2040055))) (node (node (lf 52229017165851) (lf 9150422813661565763608) (lf 127558247759914) (lf 52229017165851)) (node (lf 9371810785588751483038) (lf 9372081014206750490710) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369789603) (lf 8707655911099364409352) (lf 15369789603) (lf 15369789603)) (node (lf 140203773386943) (lf 8117288053041151606810) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11745435815) (lf 8486367051903113101342) (lf 1044949475376365628) (lf 11745435815)) (node (lf 647245) (lf 130853897093134) (lf 647245) (lf 647245)) (node (lf 7181459499) (lf 84668301131790) (lf 7181459499) (lf 7181459499)) (node (lf 3293455) (lf 8191345245313766752282) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92919001325703) (lf 3260753) (lf 8707854082677108604960) (lf 92919001325703)) (node (lf 1080969475564880040) (lf 8855301942174068244526) (lf 8781650099156684619868) (lf 1080969475564880040)) (node (lf 53332287348821) (lf 103366106218556) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445818464107210014896) (lf 130849266401294) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14429708439) (lf 3473791) (lf 1062977066414997540) (lf 14429708439)) (node (lf 67624059232299) (lf 9372080998813587701818) (lf 67624059232299) (lf 67624059232299)) (node (lf 140202833862863) (lf 693629115311538184) (lf 140202833862863) (lf 140202833862863)) (node (lf 2056315) (lf 9445525680646158417940) (lf 2056315) (lf 2056315))) (node (node (lf 35736342749209) (lf 8855401009271242670104) (lf 9445579739234849751088) (lf 35736342749209)) (node (lf 141300197695665) (lf 98418102820912) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906709733) (lf 8707754990291166740488) (lf 15906709733) (lf 15906709733)) (node (lf 70926889590897) (lf 9445471640749164757018) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 10920724719606218145800) (lf 9150593953745941037086) (lf 8707863105269526151228) (lf 10920724719606218145800)) (node (lf 6241787981) (lf 936833392875012122) (lf 6241787981) (lf 6241787981)) (node (lf 13429734148749317144652) (lf 127554086502414) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3277083) (lf 6493992592248802672672) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2214715401) (lf 3244383) (lf 990882084149346340) (lf 2214715401)) (node (lf 93091568025198314593337380) (lf 9298276001523035996206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426767385) (lf 1071971072536854608) (lf 66526426767385) (lf 66526426767385)) (node (lf 2023603) (lf 5903651739295679725588) (lf 2023603) (lf 2023603))) (node (node (lf 828746454143238280) (lf 1008916274136809483) (lf 936852081955274794) (lf 828746454143238280)) (node (lf 68723839311925) (lf 9150620994035402981440) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329681) (lf 1044923083607244808) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889492573) (lf 9445624759837960749076) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1335331) (lf 6862945487022662680606) (lf 990888681219489840) (lf 1335331)) (node (lf 15302557896) (lf 135805256400904) (lf 15302557896) (lf 15302557896)) (node (lf 9076843046387410583718) (lf 1044956068956569608) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304358904001) (lf 8191147086930162090010) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10994520702000933650442) (lf 9371729708147047514152) (lf 990900775847395398) (lf 10994520702000933650442)) (node (lf 16040730831) (lf 936836691409895456) (lf 16040730831) (lf 16040730831)) (node (lf 69826438291503) (lf 103358119886862) (lf 69826438291503) (lf 69826438291503)) (node (lf 3162411) (lf 990879885126090784) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548883) (lf 3195197) (lf 8191201133424225517600) (lf 548883)) (node (lf 61027123585067) (lf 9150449844055423057960) (lf 1153035862406791248) (lf 61027123585067)) (node (lf 131956429430984) (lf 1071955128611618852) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946225) (lf 891816085010481166) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161191059) (lf 3211631) (lf 8781496945983028166692) (lf 14161191059)) (node (lf 1564839) (lf 9371954894725486215220) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 74772696383496) (lf 1810525) (lf 1810525)) (node (lf 16712114389) (lf 8117288049742616723476) (lf 16712114389) (lf 16712114389))) (node (node (lf 14832378005) (lf 7822176175558769311768) (lf 1071971067906097194) (lf 14832378005)) (node (lf 4228243487) (lf 9150666034429723279432) (lf 4228243487) (lf 4228243487)) (node (lf 123709890896033) (lf 999873890375516168) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445872510601273245884) (lf 1062977065341255700) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12148088997) (lf 9297969747952281223198) (lf 9445804919216218685488) (lf 12148088997)) (node (lf 1477229061658451976) (lf 103366105989134) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 132506789159081) (lf 999880487445102606) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260675) (lf 8117504225823265783834) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 1044949473497317408) (lf 11208302727)) (node (lf 4362477609) (lf 7379508373079091216430) (lf 1071977664975962200) (lf 4362477609)) (node (lf 1761367) (lf 127555362750512) (lf 1761367) (lf 1761367)) (node (lf 132507192074417) (lf 1153030364848504846) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954862087250813074) (lf 3449251) (lf 999889283538681892) (lf 954862087250813074)) (node (lf 8120639529) (lf 9150548933142830039098) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 8191020976244990836744) (lf 1826911) (lf 1826911)) (node (lf 2039929) (lf 1062930883167993876) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915343) (lf 9150449835259330035736) (lf 130857453862954) (lf 52228882915343)) (node (lf 70922862567473) (lf 9298240000213807661152) (lf 70922862567473) (lf 70922862567473)) (node (lf 1053968771944571042) (lf 7674692286165279014920) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 9445881518900173848766) (lf 8781370839695903424538) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15503515811) (lf 9371810767442782191646) (lf 990895278289256508) (lf 15503515811)) (node (lf 647235) (lf 806241100255068180) (lf 647235) (lf 647235)) (node (lf 16846266603) (lf 1062934181702746126) (lf 16846266603) (lf 16846266603)) (node (lf 3490065) (lf 9445723842328297963546) (lf 3490065) (lf 3490065)))) (node (node (node (lf 109961364447366) (lf 3227987) (lf 8707863089876363362336) (lf 109961364447366)) (node (lf 417827) (lf 8265042160611307880494) (lf 1153049062720667740) (lf 417827)) (node (lf 66526963769431) (lf 1062952878165819452) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445818463007429755056) (lf 1062970465587003406) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 48930482233365) (lf 1008889885857349643) (lf 9445795905419894161444) (lf 48930482233365)) (node (lf 94905178124558541550665754) (lf 9150485886046581620800) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194654) (lf 8707556831907562078216) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114833147) (lf 8117414150532183326740) (lf 17114833147) (lf 17114833147))) (node (node (lf 4362346521) (lf 8486511163792654336024) (lf 8191246178216592326704) (lf 4362346521)) (node (lf 9445602264933595545776) (lf 720650710592782344) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676901) (lf 8117504215927661133832) (lf 15906676901) (lf 15906676901)) (node (lf 70926889394241) (lf 936833390257455130) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 97318121808009) (lf 9371972897029367824414) (lf 1071984267280367676) (lf 97318121808009)) (node (lf 5436465223) (lf 806234503990509600) (lf 5436465223) (lf 5436465223)) (node (lf 132507057873125) (lf 792723697592205326) (lf 132507057873125) (lf 132507057873125)) (node (lf 3440927) (lf 738678305724858400) (lf 3440927) (lf 3440927)))) (node (node (node (lf 5436088335) (lf 3375457) (lf 7305703376888051138596) (lf 5436088335)) (node (lf 9002857885867424759972) (lf 9150422829054728552500) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376104027) (lf 1071977664975962163) (lf 6376104027) (lf 6376104027)) (node (lf 1859795) (lf 7305604288900155785236) (lf 1859795) (lf 1859795))) (node (node (lf 32437673615379) (lf 1008923970718318603) (lf 127555965780010) (lf 32437673615379)) (node (lf 1423205656265465908) (lf 9372026958916594040896) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 70925010313305) (lf 6493992579054663139336) (lf 70925010313305) (lf 70925010313305)) (node (lf 68727329366077) (lf 1044949472692011028) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2886000675) (lf 6862972508620426952734) (lf 1071953475720118320) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1153019920025387016) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 8707863076682223829000) (lf 136904835916005) (lf 136904835916005)) (node (lf 141304224751809) (lf 9445525683944693301274) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 12685025445) (lf 8264952085320225423400) (lf 8191345269503022563398) (lf 12685025445)) (node (lf 1071978771065200838) (lf 127554086658080) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 140203907735787) (lf 120952453414926) (lf 140203907735787) (lf 140203907735787)) (node (lf 3309867) (lf 1071944679626719264) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335431) (lf 3326269) (lf 9445579730438756728864) (lf 1335431)) (node (lf 104465417232550) (lf 8265042157312772997160) (lf 8781641085360360095824) (lf 104465417232550)) (node (lf 14295916691) (lf 15570722858) (lf 14295916691) (lf 14295916691)) (node (lf 70926084186193) (lf 999902477677985806) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 46732801155093) (lf 3375473) (lf 8117459195324550135844) (lf 46732801155093)) (node (lf 2023591) (lf 9298239976024551850036) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861204) (lf 1062924286097997832) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549813) (lf 8781370836397368541204) (lf 16980549813) (lf 16980549813))) (node (node (lf 1548437) (lf 6862999526919656341528) (lf 129749620555818) (lf 1548437)) (node (lf 12953575599) (lf 9372081006510169096264) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564941984) (lf 1152996279987814408) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138711704186634616894) (lf 9445804903823055896596) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1026919682362613922) (lf 7896044219945569435678) (lf 8191246184813662093372) (lf 1026919682362613922)) (node (lf 128107132035271) (lf 135802974158862) (lf 128107132035271) (lf 128107132035271)) (node (lf 8855486620552901755048) (lf 1153002877057400846) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3514795) (lf 8781587012478017601562) (lf 3514795) (lf 3514795)))) (node (node (node (lf 891803995751907463) (lf 3195211) (lf 990879885126467616) (lf 891803995751907463)) (node (lf 11879702697) (lf 8264979110216524578862) (lf 1153043558988234840) (lf 11879702697)) (node (lf 48934106488855) (lf 1153019922709741616) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419347177) (lf 127557308121102) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080563219) (lf 3187075) (lf 8191345250811324891172) (lf 2080563219)) (node (lf 16711622837) (lf 9298185936127558189114) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 9445399573259522048008) (lf 69825364418591) (lf 69825364418591)) (node (lf 13872496543863466033208) (lf 7305703368091958116372) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 855771900802187414) (lf 8265042148516679974936) (lf 7305757426680649449520) (lf 855771900802187414)) (node (lf 96718788228421268288241696) (lf 9298194966416557129828) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13134604257418382426148) (lf 1044938476770263048) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70927023841393) (lf 6936714446720102334490) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8486285992611741450374) (lf 9371846796239801221150) (lf 1071960072789884988) (lf 8486285992611741450374)) (node (lf 745539) (lf 1062947928283119636) (lf 745539) (lf 745539)) (node (lf 1941613) (lf 87963749056526) (lf 1941613) (lf 1941613)) (node (lf 3277077) (lf 9445732849527552720922) (lf 3277077) (lf 3277077)))) (node (node (node (lf 122891) (lf 3178845) (lf 1071984265401319456) (lf 122891)) (node (lf 1466531) (lf 8855446057362144362542) (lf 1062977070307311710) (lf 1466531)) (node (lf 66526426882073) (lf 1112503470458011718) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023669) (lf 1062971565098647566) (lf 2023669) (lf 2023669))) (node (node (lf 84628054252200188107210760) (lf 864783491928686632) (lf 96762929217578) (lf 84628054252200188107210760)) (node (lf 1126004373065261234) (lf 8265105220901695832128) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1843297) (lf 720650709988802568) (lf 1843297) (lf 1843297)) (node (lf 17114816747) (lf 8781496937186935144468) (lf 17114816747) (lf 17114816747))) (node (node (lf 10625756967207516225560) (lf 9298185917435860516888) (lf 9445624775231123537968) (lf 10625756967207516225560)) (node (lf 9445602263833815416992) (lf 806234502379896840) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13208400242012121219142) (lf 8781587002582412951560) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 70926084087873) (lf 127553683931162) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 128104984289417) (lf 9372080983420424912926) (lf 9445804925813288452156) (lf 128104984289417)) (node (lf 6375989319) (lf 806241101060374560) (lf 6375989319) (lf 6375989319)) (node (lf 16980517101) (lf 90165859352590) (lf 16980517101) (lf 16980517101)) (node (lf 3195173) (lf 8707601881097975398432) (lf 3195173) (lf 3195173)))) (node (node (node (lf 5436219401) (lf 3424613) (lf 8191147092427720228900) (lf 5436219401)) (node (lf 516153) (lf 9298023803242437673012) (lf 516153) (lf 516153)) (node (lf 6376087579) (lf 130857454428270) (lf 6376087579) (lf 6376087579)) (node (lf 2007157) (lf 8191048004439824875540) (lf 2007157) (lf 2007157))) (node (node (lf 10404369013426501148682) (lf 6641539518842936737816) (lf 936857579513495594) (lf 10404369013426501148682)) (node (lf 1581245) (lf 9371900862525073948744) (lf 1581245) (lf 1581245)) (node (lf 70925010313249) (lf 738665111585325064) (lf 70925010313249) (lf 70925010313249)) (node (lf 114852675792889672658288700) (lf 990873288056700948) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29139809902627) (lf 8855220868584682405918) (lf 8707854091473201627184) (lf 29139809902627)) (node (lf 118210990497927) (lf 98417028366350) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404841) (lf 9445795890026731372552) (lf 132506789404841) (lf 132506789404841)) (node (lf 141303956250849) (lf 8117414153830718210074) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1941681) (lf 9371756729744811786280) (lf 9445723866517553774662) (lf 1941681)) (node (lf 6510223437) (lf 1112518861070893088) (lf 6510223437) (lf 6510223437)) (node (lf 140203773485231) (lf 130849266024462) (lf 140203773485231) (lf 140203773485231)) (node (lf 3211569) (lf 7674638256163890004000) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 8707655924293503942688) (lf 548869)) (node (lf 129754989985956) (lf 9150422822457658785832) (lf 9445795924111591833670) (lf 129754989985956)) (node (lf 123709085573321) (lf 806241101328810020) (lf 123709085573321) (lf 123709085573321)) (node (lf 8855513644349823500462) (lf 96762929217550) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 3178861) (lf 7305757420083579682852) (lf 1204243)) (node (lf 1564857) (lf 8265105214304626065460) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 720650709317566472) (lf 14832853147) (lf 14832853147)) (node (lf 8389566565) (lf 6051252713483388846100) (lf 8389566565) (lf 8389566565))) (node (node (lf 1319067) (lf 7895918115857467949080) (lf 1071965570347876394) (lf 1319067)) (node (lf 1564735) (lf 9371909869724328706120) (lf 1564735) (lf 1564735)) (node (lf 106390194929469984315408416) (lf 8781388844198808289288) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 141304224653533) (lf 1044956069761875988) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10773348921001831055364) (lf 7822230222052832739358) (lf 8781650074967428808752) (lf 10773348921001831055364)) (node (lf 1035945575462789254) (lf 12012830734) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789388489) (lf 81366679191566) (lf 132506789388489) (lf 132506789388489)) (node (lf 9482770506747171700928) (lf 7674737332057157451802) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1105927) (lf 3473729) (lf 1044943975939096608) (lf 1105927)) (node (lf 130854635823270) (lf 9298167911833444024360) (lf 9445732879214366670928) (lf 130854635823270)) (node (lf 51133264076821) (lf 846775148047990832) (lf 51133264076821) (lf 51133264076821)) (node (lf 13577380161132323012656) (lf 936857579513495566) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10182981059645284720644) (lf 3391859) (lf 8117504231320823922724) (lf 10182981059645284720644)) (node (lf 3825639465) (lf 8265006138411358617658) (lf 3825639465) (lf 3825639465)) (node (lf 15101305051) (lf 6051198663690790535176) (lf 15101305051) (lf 15101305051)) (node (lf 1040503) (lf 1044925283435839508) (lf 1040503) (lf 1040503))) (node (node (lf 18144022454295) (lf 7822257240352062128152) (lf 1062970465587003434) (lf 18144022454295)) (node (lf 17114325179) (lf 9150593984532266614870) (lf 17114325179) (lf 17114325179)) (node (lf 6913024035) (lf 8117360100739585015816) (lf 6913024035) (lf 6913024035)) (node (lf 141304358887615) (lf 7305631313796454940698) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6912598055) (lf 9297996769550045495326) (lf 936852082492309564) (lf 6912598055)) (node (lf 15638012041) (lf 15570722830) (lf 15638012041) (lf 15638012041)) (node (lf 7449976939) (lf 846761396367736846) (lf 7449976939) (lf 7449976939)) (node (lf 3162383) (lf 1062934181703254042) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4899282953) (lf 3178833) (lf 1153009474127724576) (lf 4899282953)) (node (lf 12953460905) (lf 7896071250339426730030) (lf 1153052355081388120) (lf 12953460905)) (node (lf 1108007568553951382) (lf 936852088599216188) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419314353) (lf 122052099637262) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671546515) (lf 3383707) (lf 1044957170347261988) (lf 10671546515)) (node (lf 16711622825) (lf 9372026955618059157562) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862875) (lf 6936669400828223897608) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153058410315284664) (lf 1044931880505704468) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 999903581552459926) (lf 9298113859841822457880) (lf 1044938479454617648) (lf 999903581552459926)) (node (lf 141300197744817) (lf 9372063014101892137072) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676963) (lf 891787498916200456) (lf 15906676963) (lf 15906676963)) (node (lf 70927023808577) (lf 1044925283838492698) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 31338833158153) (lf 9150548917749667250206) (lf 8781641074365243818044) (lf 31338833158153)) (node (lf 1925327) (lf 891811142845382682) (lf 1925327) (lf 1925327)) (node (lf 68726792429645) (lf 87966836064270) (lf 68726792429645) (lf 68726792429645)) (node (lf 3162395) (lf 9445795899922336022554) (lf 3162395) (lf 3162395)))) (node (node (node (lf 5301985295) (lf 3342685) (lf 891802890870800420) (lf 5301985295)) (node (lf 33538661720085) (lf 9150620984139798331438) (lf 1071986469256413292) (lf 33538661720085)) (node (lf 66526963769417) (lf 990906279244038224) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056439) (lf 140753058660366) (lf 2056439) (lf 2056439))) (node (node (lf 101715631349897) (lf 1135006070465912884) (lf 1071953475719790634) (lf 101715631349897)) (node (lf 35738222026805) (lf 9298167925027583557696) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690018385) (lf 720650713075810312) (lf 53332690018385) (lf 53332690018385)) (node (lf 9372081034554964132026) (lf 8191246162823429537812) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15100813465) (lf 9372080980121890029592) (lf 8707800048277673082928) (lf 15100813465)) (node (lf 15302557896) (lf 990890333439754248) (lf 15302557896) (lf 15302557896)) (node (lf 131407143297191) (lf 1062924286098604040) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358969569) (lf 7674638252865355120666) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 8560118005452542083208) (lf 8855220874082240544808) (lf 8707800060372300988486) (lf 8560118005452542083208)) (node (lf 7449731087) (lf 1112497970349654048) (lf 7449731087) (lf 7449731087)) (node (lf 69826572574823) (lf 1071946878649925646) (lf 69826572574823) (lf 69826572574823)) (node (lf 3424553) (lf 891800691847544864) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 548871) (lf 3391803) (lf 7674692299359418548256) (lf 548871)) (node (lf 61026184060943) (lf 7822284270745919422504) (lf 127557308186704) (lf 61026184060943)) (node (lf 123159329751240) (lf 990890335318802468) (lf 123159329751240) (lf 123159329751240)) (node (lf 1974385) (lf 1062946276330831886) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 3309933) (lf 8191201135623248773156) (lf 1812127763)) (node (lf 1564851) (lf 9371909858729212428340) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 846751500762988552) (lf 14698569883) (lf 14698569883)) (node (lf 7852433461) (lf 7305631310497920057364) (lf 7852433461) (lf 7852433461))) (node (node (lf 1810587) (lf 6641584554839210524696) (lf 999913472794427434) (lf 1810587)) (node (lf 8523358271) (lf 9371954905720602493000) (lf 8523358271) (lf 8523358271)) (node (lf 123710025113761) (lf 936823494652805128) (lf 123710025113761) (lf 123710025113761)) (node (lf 9445872513900345000124) (lf 8707863083279293595668) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905424130211) (lf 8486313008707584557086) (lf 1153049059767877680) (lf 125905424130211)) (node (lf 44535120453641) (lf 96765009592334) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474212521) (lf 936830091722391566) (lf 128108474212521) (lf 128108474212521)) (node (lf 9482761497348356702400) (lf 8707755000186771390490) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 936836689329520672) (lf 4764803079)) (node (lf 62125695688745) (lf 9372080988917983051816) (lf 9445795929609149972560) (lf 62125695688745)) (node (lf 14832803989) (lf 98418102566960) (lf 14832803989) (lf 14832803989)) (node (lf 132507192107217) (lf 127556636950542) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295441557) (lf 3375481) (lf 8781587017975575740452) (lf 14295441557)) (node (lf 4362543129) (lf 9298059835337991585850) (lf 4362543129) (lf 4362543129)) (node (lf 16980386013) (lf 7305577260705321746440) (lf 16980386013) (lf 16980386013)) (node (lf 2089207) (lf 936830091722571796) (lf 2089207) (lf 2089207))) (node (node (lf 52229017165839) (lf 9297996766251510611992) (lf 1062971565098647594) (lf 52229017165839)) (node (lf 1581121) (lf 8855464099248444571744) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 8781442887394336833544) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099734106334) (lf 8191075029336124031002) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11342766215) (lf 8855301933377975222302) (lf 8707800054874742849596) (lf 11342766215)) (node (lf 630851) (lf 135805658841102) (lf 630851) (lf 630851)) (node (lf 8255266859) (lf 990876586591076366) (lf 8255266859) (lf 8255266859)) (node (lf 3326223) (lf 1044956070164529178) (lf 3326223) (lf 3326223)))) (node (node (node (lf 110511187370119) (lf 3293521) (lf 8781641058972081029152) (lf 110511187370119)) (node (lf 1466419) (lf 9150449847353957941294) (lf 9445732885811436437596) (lf 1466419)) (node (lf 66526426882133) (lf 135802303217724) (lf 66526426882133) (lf 66526426882133)) (node (lf 8892402629997261095088) (lf 140746079010830) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429642887) (lf 711652308504789016) (lf 1071984265669754916) (lf 14429642887)) (node (lf 34638576050203) (lf 7896107289032050409536) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862815) (lf 8117261021547782684680) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523849851) (lf 7305757411287486660628) (lf 8523849851) (lf 8523849851))) (node (node (lf 4362346527) (lf 9150548914451132366872) (lf 7674737344151785357360) (lf 4362346527)) (node (lf 141300197695649) (lf 98415417606152) (lf 141300197695649) (lf 141300197695649)) (node (lf 16443580645) (lf 8781541966586139164680) (lf 16443580645) (lf 16443580645)) (node (lf 70926889590881) (lf 792718200034115610) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 92919941079177) (lf 9298167906335885885470) (lf 8781650081564498575420) (lf 92919941079177)) (node (lf 7315529805) (lf 127555362570266) (lf 7315529805) (lf 7315529805)) (node (lf 13429788193594314408012) (lf 1062937480237678606) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3293467) (lf 6936714450018637217824) (lf 3293467) (lf 3293467)))) (node (node (node (lf 3288457225) (lf 3277151) (lf 127554355019812) (lf 3288457225)) (node (lf 93091568025198314593337364) (lf 7379535397975390371892) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103971162662587912732344344) (lf 1153035865829670992) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056419) (lf 693635709294297108) (lf 2056419) (lf 2056419))) (node (node (lf 828750302635278472) (lf 1008916274136809539) (lf 103359999082538) (lf 828750302635278472)) (node (lf 1423172670715281460) (lf 9298194946625347829824) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 53332689952801) (lf 8707583853505326350344) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889492541) (lf 936830092259754004) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2617548835) (lf 7084306415907579953182) (lf 999895880608448560) (lf 2617548835)) (node (lf 1867988) (lf 1062947927477813256) (lf 1867988) (lf 1867988)) (node (lf 9076870068535266164902) (lf 8707854069482969071624) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304358772929) (lf 1044931880908357658) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10994736874783047434250) (lf 6862999535715749363752) (lf 127556637098054) (lf 10994736874783047434250)) (node (lf 14966972615) (lf 1112503467907874848) (lf 14966972615) (lf 14966972615)) (node (lf 110620845065368920025317422) (lf 108856349114382) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3195179) (lf 999887084515049504) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548899) (lf 3244349) (lf 1044938478380875808) (lf 548899)) (node (lf 61026049810447) (lf 9298023796645367906344) (lf 8191345275000580702288) (lf 61026049810447)) (node (lf 102157552558725185994768402) (lf 98418102239274) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084202577) (lf 936852081955274766) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14161207443) (lf 3285391) (lf 9445579732637779984420) (lf 14161207443)) (node (lf 1564823) (lf 9298185932829023305780) (lf 1564823) (lf 1564823)) (node (lf 68725987057749) (lf 990866690986328072) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114357) (lf 8191075026037589147668) (lf 16712114357) (lf 16712114357))) (node (node (lf 1548449) (lf 7084333434206809341976) (lf 1153035862406725674) (lf 1548449)) (node (lf 8523341871) (lf 9298239987019668127816) (lf 8523341871) (lf 8523341871)) (node (lf 141302345375905) (lf 127552475971592) (lf 141302345375905) (lf 141302345375905)) (node (lf 2089087) (lf 1071984264596013076) (lf 2089087) (lf 2089087))) (node (node (lf 15369314469) (lf 9371756724247253647390) (lf 7674737350748855124028) (lf 15369314469)) (node (lf 14027399367) (lf 103362079457294) (lf 14027399367) (lf 14027399367)) (node (lf 136904835670185) (lf 127553281097742) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293443) (lf 8191291202118238208026) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 8707800039481580060704) (lf 13355786375)) (node (lf 7583703081) (lf 9150395804158429397038) (lf 1153042459476590680) (lf 7583703081)) (node (lf 52232775721043) (lf 1062947930162167856) (lf 52232775721043) (lf 52232775721043)) (node (lf 141303419363537) (lf 114355115524110) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1237015) (lf 3473785) (lf 127554355396644) (lf 1237015)) (node (lf 8120639513) (lf 8486511182484352008250) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701911) (lf 1044916486537379848) (lf 69825498701911) (lf 69825498701911)) (node (lf 13872528070710259515480) (lf 1071938082556952596) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 86441664369572614550798350) (lf 9298023787849274884120) (lf 140753058660394) (lf 86441664369572614550798350)) (node (lf 70922862567457) (lf 9298276029010826690656) (lf 70922862567457) (lf 70922862567457)) (node (lf 1876069) (lf 846751502642413576) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 9445453626350655242266) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11745419399) (lf 7896107270340352737310) (lf 999902477678215228) (lf 11745419399)) (node (lf 745551) (lf 936847138716516372) (lf 745551) (lf 745551)) (node (lf 16040943843) (lf 1071941381091704846) (lf 16040943843) (lf 16040943843)) (node (lf 3178773) (lf 1044957169676173338) (lf 3178773) (lf 3178773)))) (node (node (node (lf 109962438189190) (lf 3342675) (lf 8781650066171335786528) (lf 109962438189190)) (node (lf 417811) (lf 9371846805035894243374) (lf 8781713149551467921500) (lf 417811)) (node (lf 53332287348761) (lf 1112518862949941308) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007733) (lf 1071977664975962126) (lf 1007733) (lf 1007733))) (node (node (lf 48929945329673) (lf 783713201077731358) (lf 846773490995822634) (lf 48929945329673)) (node (lf 94905178124557991190806554) (lf 9298059838636526469184) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9371954918371161129118) (lf 8781343808202534502408) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980599019) (lf 8191201126827155750932) (lf 16980599019) (lf 16980599019))) (node (node (lf 6509830169) (lf 8855446045267516456984) (lf 1044943977012838448) (lf 6509830169)) (node (lf 9445602264933595545760) (lf 806232303356608520) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443547813) (lf 8191291192222633558024) (lf 16443547813) (lf 16443547813)) (node (lf 70926621089889) (lf 84668301262874) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 101716168319113) (lf 9150666011339979096094) (lf 1153049060573184060) (lf 101716168319113)) (node (lf 6376005711) (lf 98417028448288) (lf 6376005711) (lf 6376005711)) (node (lf 15906726117) (lf 846766893925957646) (lf 15906726117) (lf 15906726117)) (node (lf 3211553) (lf 8117306070738196004896) (lf 3211553) (lf 3211553)))) (node (node (node (lf 5436219407) (lf 3440993) (lf 7674638258362913259556) (lf 5436219407)) (node (lf 9002857885867424759956) (lf 9297996781644673400884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241869907) (lf 127558248456286) (lf 6241869907) (lf 6241869907)) (node (lf 1859763) (lf 7674539170375017906196) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 1135032458745249803) (lf 1062952873400696874) (lf 50031738740763)) (node (lf 12953559227) (lf 9298276011418640646208) (lf 12953559227) (lf 12953559227)) (node (lf 53332555800609) (lf 6936714436824497684488) (lf 53332555800609) (lf 53332555800609)) (node (lf 68727329235005) (lf 8707800032884510294036) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15235063971) (lf 7084333437505344225310) (lf 1153018270220746800) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 98416222961678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659657) (lf 8781650052977196253192) (lf 128108608659657) (lf 128108608659657)) (node (lf 141304224686305) (lf 7305757414586021543962) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1450149) (lf 8412526037910170271784) (lf 1044956073117319238) (lf 1450149)) (node (lf 1712209) (lf 127555362619424) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 122052099260430) (lf 132507192090799) (lf 132507192090799)) (node (lf 3326251) (lf 1153009474127347744) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 10872832134) (lf 3350935) (lf 7674737335355692335136) (lf 10872832134)) (node (lf 1071961176731410598) (lf 9371846801737359360040) (lf 9445723872015111913552) (lf 1071961176731410598)) (node (lf 14698602707) (lf 129754385449002) (lf 14698602707) (lf 14698602707)) (node (lf 70926084186161) (lf 127555965779982) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10182836929063844724740) (lf 3441009) (lf 8191246171619522560036) (lf 10182836929063844724740)) (node (lf 2023575) (lf 9372026952319524274228) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441861196) (lf 1071931485486956552) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16443547861) (lf 9445453623052120358932) (lf 16443547861) (lf 16443547861))) (node (node (lf 1810581) (lf 7379508360984463310872) (lf 130849266401322) (lf 1810581)) (node (lf 12953575583) (lf 9298239993616737894484) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564843680) (lf 6936768480020026228744) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358985967) (lf 6051252716781923729434) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 3154452519) (lf 8264979101420431556638) (lf 1044943977818144828) (lf 3154452519)) (node (lf 114912455614601) (lf 114361222430734) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150634525732254580904) (lf 720660604922314766) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3547567) (lf 9445669799132769419290) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3244363) (lf 999887084515426336) (lf 1122313)) (node (lf 12953460911) (lf 9150422825756193669166) (lf 129757942218840) (lf 12953460911)) (node (lf 122609976631495) (lf 1153057306105086000) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507057856721) (lf 1062963868517138446) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893331) (lf 3219847) (lf 1044956070835617828) (lf 10268893331)) (node (lf 12953526441) (lf 9371972912422530613306) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186958) (lf 5903651732698609958920) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 13872528070710259286072) (lf 7674638249566820237332) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 999887088878043286) (lf 8855337958876459368472) (lf 7674692308155511570480) (lf 999887088878043286)) (node (lf 96718788228421268288176160) (lf 9150666049822886068324) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1603345245797105700) (lf 8707709954294892953608) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 70927023841377) (lf 7305649328194964455450) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1384489) (lf 9150539910550412492830) (lf 1153024867290513468) (lf 1384489)) (node (lf 876611) (lf 1112518860265586708) (lf 876611) (lf 876611)) (node (lf 62129722712165) (lf 792721498568917006) (lf 62129722712165) (lf 62129722712165)) (node (lf 3293461) (lf 1062977065743908890) (lf 3293461) (lf 3293461)))) (node (node (node (lf 221195) (lf 3195229) (lf 1153049058694135840) (lf 221195)) (node (lf 1466515) (lf 9150593962542034059310) (lf 1153049062854885470) (lf 1466515)) (node (lf 53332287332425) (lf 990900781685899334) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056437) (lf 1071978764487606286) (lf 2056437) (lf 2056437))) (node (node (lf 84628054252200188107194376) (lf 1080959575597277230) (lf 990888681219162154) (lf 84628054252200188107194376)) (node (lf 9224227824150620029082) (lf 9150548936441364922432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051161) (lf 6493974564656153624584) (lf 53332690051161) (lf 53332690051161)) (node (lf 17114816731) (lf 9445579723841686962196) (lf 17114816731) (lf 17114816731))) (node (node (lf 10805829785) (lf 9150666008041444212760) (lf 936845485422542896) (lf 10805829785)) (node (lf 581699) (lf 98415417835528) (lf 581699) (lf 581699)) (node (lf 13208400242012121219110) (lf 9445669789237164769288) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 141304359002361) (lf 1062934181702877210) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 128105521160329) (lf 6641611585233067819048) (lf 936857580050448454) (lf 128105521160329)) (node (lf 7449731143) (lf 792721503333777440) (lf 7449731143) (lf 7449731143)) (node (lf 16980484325) (lf 990882084149297166) (lf 16980484325) (lf 16980484325)) (node (lf 3227941) (lf 8781388857392947822624) (lf 3227941) (lf 3227941)))) (node (node (node (lf 5436219425) (lf 3457381) (lf 1044931881579446308) (lf 5436219425)) (node (lf 466967) (lf 7896107282434980642868) (lf 466967) (lf 466967)) (node (lf 6107586587) (lf 140753059078272) (lf 6107586587) (lf 6107586587)) (node (lf 8389599349) (lf 1044919785877618708) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426299748362) (lf 6862900447727854010392) (lf 108857557303338) (lf 10404369013426299748362)) (node (lf 1548469) (lf 8265105225299742343240) (lf 1548469) (lf 1548469)) (node (lf 70925010280529) (lf 8117306057544056471560) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304224768237) (lf 127553281654804) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 55528894308389) (lf 9297942726354516951070) (lf 8781641067768174051376) (lf 55528894308389)) (node (lf 127008023044231) (lf 90163376324622) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835915977) (lf 9445804897225986129928) (lf 136904835915977) (lf 136904835915977)) (node (lf 141303956250817) (lf 8191201130125690634266) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1548453) (lf 7084387486198430908456) (lf 8707863110767084290118) (lf 1548453)) (node (lf 6510223433) (lf 1071944679626792992) (lf 6510223433) (lf 6510223433)) (node (lf 131407143362735) (lf 140746078633998) (lf 131407143362735) (lf 131407143362735)) (node (lf 3375413) (lf 792721501253402656) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p35085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6640f87d8a6bb4ca439284b326b74bac2685359a6ae0f2a973c6b325cd4d5e2dc85b70cf54d4637786f123f14d268f386f923c14cae71886f91c55478e8f183e51c4d4c8e99582cb0fe61f3407e5321a63e47a41f191e2a63f0f641eb92008fdb0ee41db83ad0fda468498f900d02223b3c08c919b26921284447c86510e2223c2e7531f8fda01cc70a52d78116027a773c48126524b5c26b47eda63e4d44088806507ca1fb49908ee7110e22f43e3810725da3e2a3f6d31f0fda04449a883d300de0194287840f074a0ee41d68d4d195e173c44388bd0f8e4bb40838cc88fdb4c8c98f83b9075a479c71385cf00ce221c45e87ed21fa4cac0838f86a6ab13d424c53538a2a103a9a8c11107720edc1d68e311b1a173c446889710c6046471584a1084e38a298cc51126314d3e07381d700b54d36330866f0e254d2e3928608a68b1a443895343a68601e40398c90a687370c0378ce2a6831b6c16e53339c6201cc814531f87720edc1d6931f00e638c46f785cf110e223445e88970fda20644319341269636a298fd34d264608a41e9901f1b864c7c7f383e700ce0f9444693432056409444b8f2710c61234999810f06b21c44579934514a14d369918335066640b480f8dc3263e0f9c446902b112e218c999534b821e38ac24f84f71c514d069a082cb05e14d06118833326814d262139198902b22fc40a534794120b9c4fd53458bee0f2a9a1c2cb26560bc43f688bd10254d069958fe6a67f138c24f533da04a01e46a5532b87760ee4995533ba55a221a99cc51702354bb61dd83b725d94cde28b8412a66b038c02a533387a60edc1d6863708261374289849f20454cc61d2930aa65f225c40c485f917e217a996c88d2556127a995c2cb03e14ca624087250a16135a991c3db07720edc1d693230b9e223444b886307f201fc6e18119093e38aa993c69b0e194c962a8836aa6470f6c718532187720eb42e791fea63f0ee41d685cf20514c7635986af09b54c6e35986af09a11f5614886770ad51f3644b87cc82731f5409c53198e4a135a98bc03707360e1298ac5f910c94c4e12f825d003d4c4698884f30a024122988d23109f640fa987c56307320e12986d30d261e139c279924ea61f4c3490f84df244d4c3627484ff09ea485a937d26f05420e141c381ab07de007c2108446a61710bc1b4530980ae015416280eaa60f068493545f990e2223a26cc2c501dd135626c83c509a917d62fc85f507954c1606484468e671abc399530384b202b415d827685b7096c16d411b8c6e104a089c11b022610ca980c42b0cf54b6e3228412908b21141e142db864a0b6a363c6ad0d8d1e8e45687a28d971ab436548c5a5b6231297fc8bf11114a76356929ca5fb4b3413752fb85924a7297cc0af01d50b5612982d4a5ef0a2c143813ca5eb2084979c8c711894bc623e813501f54bbe0b48358a5db022c07d52eb819a4b9a974c3a5081d4b9e20c8448900722d4401409d813a09ba406c8c710194b960d8856c84870c7412152e3828609ba3e2c6ad058e1f12121c1ad04860872970c6ad0b1a1b122ecc6990bb21c2a96fc6ad058e1a442c986c4914b164c45252dd8ce21c3a405c32b0c0d1f56141880b0fa909be128826ea5b7231c45752d5856a1a9496a47e991461fa2171c25b0dc20b8a96cc825116722d4459427b84b209ea96bc6d50e194b560e686bd0fd2228c45b4143900222c209fc13f052e050a969d01510573cbc1658fee8f3f1e7c41552d180860372452c6ad0d2e0af436247a18f42229432d52cf8a5215b2966c8231003230c40048078f42201c14148a1904a1f9e45a87e69103231c44047c58d221b123dec8a311410ace15981cd01ba1fa445187c28f3b1e743e2427584b209d213cc25904f10b4e368822384a60b4a110c221052a088a38ac8970f7909ce12c82728e231c5432f8710a597096c36d82e0a5931acc0628419088d4b1e356869325614b1634c8713258719bc2ac52c184b60b6a95dc6ad25754afe34d8712a57b2854507846114214a361a08283251a20824a9c6ad12a50d7635881b50a6215aa078c65f0ce210ca074c0f1051603a21acc35d050e0d6295dc2c70d2a1b2295cc287052a079a5a2caf1168a1d045a352b781de044407647f9869a0d1c150421984320a0c3fc880b916a202a95ac6ad058e1b2a959c30b062e24e20f5c1b10add07960f2828903d54ac616386c892cb0b24365495385921b224a4c96512a6113c4a452af8d261b0a0f7c06103dd4ab645e87eca557225c43147f58d3219ea3ccc7990fe94aa632184128fc721c43f152a787da089a3f7c8bf0fdd4a0694087eea54b12341e552a387d61472950c3ed0c66104294fc5ab041a07ba94ec6910d8d4a6e00e929983ba015a94bc2c503c54a5646188a6905f22f44175293803a015a948c6150b994a3e2d485cca51b231c403528b8c5e4a261f684108f4f22f43d3528781c20a82942c8bd0f8d4a0e3e49281917e1ea23efc8ad0fbd49fe1e3840ea4fb09fc140833ca4f7125c34486fc90f321ec43c52798152007a937c6b103620a82028c2c5018a112493780ed07de00dc0288384a4ef0b040b280eaa4eb0c340a98340a4e706e42b85271836215aa29ec5250a7949be0628446a4db076c0e882a086770a94173833aa4d714942af418d831a007a35bc6a50d6d) (ReplayFast.packedGroup 6 0x4c2a2a2c3f1070514d62a285610a6922fe2d488bd841607c245ac5a7041e17c2456c563070922ae1f98ee680a3106402848a987da4ce2453c3f32631228e02f92f0912f1aa498341ed80c207b20f9c06103e5224e354926a8abb1aa42ae455f8d52157a0f8c06103e11c76030929e85af094c16b46bb8d4a1aea35fc6a50d7d1ae635286b88d7b1a9435e46a78d4e1c7238dc6a70e350de61af83788203017c08040f980be03e207fc05f01fd03f602f80fc86ef0d7c1bb40fb80be03ea135c25104d509b6128826c84e30944138406b80ba01aa1bac35f06e90cee184833a90ff096c9a0487da6420f5498f487b87e24c3a416c3f32651204641688108fd720b43f54843916a210a40fc8b510f91e6e40f879a903b207c40e47f7903e1fda3f2c81f0fc91f4640f87d08f83207c3e047af903e1eba41dc8bf10751f7645f87dc8f6b21ec3da4871914621fa3d9c8a30f6520e6451883890d3230c453485b91862302407c8c3101d1f4e46387d2903721c440d4859912e216a420c8ad10811e4e456879290af22b442c4833915a20ca41fc8bd107d1e5645e87948f2322f43c84855917a224a429c8bd10d1196e455865a908722a432d441790ae105a420c855082d20fe4298416878721041e1483d907e0f0a41dc83d0785202642183c28f2b20ec1e1428390120a0a00cc79500311e6e3cd80188f2f1e5c00c47938f2600623c8c79100314bee35692faa5cb1ac497252e188424c12967c2c725c14ac635892cea55f1ab495752738d5a4ac20f5c6b103d51cbe357872e85c3096c17047378d5e1cda398c6af0e611b2635686c88d8b1ab436246c38d5a1b0a39ac6af0e69026612f809884ef096413b456d8d6215b2938c6b124e515c635885708ad31ac42b447d58d6249c22b5c6b10ad515be358856e82f309740bc44458d661112223c6b3088d112e359844a8cdb19b43ea52df8ee24b7a963c58d258d21be44b886ea74300dc1cd836b00aa015c1b481dd085a10a42ac852900a20e1a0eac03703aa4e7e1cd8056a73b10b49cdc55706dd4e661f883caa6f712149bd5397873601529cac43b07860dd441e88bf106122664388898a727150c2a7867aa7231c642f8538f809605f404f538d80664e321a2c345043609329c6c03505414e2e2d385f0a7130e9c8d647a5903e1e929c3c1dd00b54e1634c870ca707144c20953818df2127a94ac2830cb64a54404532387760edc991537f8d321c4a9bec41b09254dee241867aa6434c841ee83df24494de62459344a6ef4c542e8537583be0a829b9c7990f9d4d163c593450f191f2645f87c8a6e30afc1a9536f8b4616842948570a6db109c8db536b8dbe1cca9b4c6f90b9d0c961d1864c85bf096c19282dea65b0ee41db83ad0df24cb24b2c6ad12c94d8e1658ff2a0a31bbc37c8e5885bb096c16e4863874a0da23f6c6ef0df24142130c26101691f1e3e380a1117a1eda269c4d307c20f5470b84d307c20f5471f87ed07720edc1d681191c721be42e7888d112e218c25081111b1e109c71b535f866a0bc2224c6b30891221645a8884a6bb106433d47ed89a60f541f087ed1c2d4d460ad849ea65b4cb42e748a7914e196a40cc3bb076e4d723f6c4d307aa1fb41f08e3e8fdb1fb426983e107aa0ee41db83ad103238e437c85cf111a225c431849f09ee38da40cd35109a51fb626983e107aa38fc26987ed26a20ccc1f083d507720eb472186ef0b9e223444b881926be0bc29b0c9b3029624da9a8c3e107aa37123f6c4d30fda0f541ee850b07c238ea3f6c4d307c20f541dc83ad0fda38fc6e28e4306661bbc2e7888d112e20641ea83e105e24d441ea83e1059637c29afcdf105964d429aec2f101fa4a1440952ed874e4c2a3f6c4d307c20f5471f84d307be0f841ee83d507a60ee41d687ed0b9e221c45e87c71c7639049948125023e363c9769351821e36aa9a4c0791aad317629b85cc8fdb1ba426983df07c20f741ea83d3174238ec720848126b9134e1e987ed09a6468462e934926a2466c37691a50a2e104c31b91a307ce38529a8c1192693134c70a807320194cae0609308a407126c71ac85f1091222644488bf10913176269919707b63852269c7ed07a63174269935126560f9c1f2936124061be49038e352409480e8fe91fb1c6b143408d47b9917e1ee2269cc5d0fda134c9a486ef1c6a480a99ec29706a5480e1e9840f08261bbc08c83a5267a480c31b902d00f23542901c3e3205601e46a74e358a2638d41f29202a69338c41f291fea6674ccc2595343885a10a49ab5333885a2f9e214935889a731743f68119266614243748481023212cc3778be709a601cc71a44d38dd2142424084b307a6134c994872509a24bae35992ea89a71ba4284848109660464087811f07a60ee41d6934926be10b421484d3024a4bb43e388bd110e173429b934326b70e941b544d3a63a134c22480c926c52f9e240850907a640b46e18be707ce4d6c81553678c6610329b2c4d10d6603342245363a63a134c26b84490e420a4c067867b079614cc00f47bb915a1eea9afcda907ce3e429a4cd8d07ce3baa43bc8b310ed478e322840c98bb1fb4374935f23ce4d2437791e323d6120428584b30a16120462e83d31c4e0f9c8f4935ba6521c949ad535f8fda0f6c9af932aa6c347d437c91fea6bf04641ed807f1b85)) (q (ReplayFast.packedGroup 6 0x31129f8c3e30f2909de15d8276a7df126c05093ed8f82219a9f5c32305b94fa62108448a50f139494353e7824a136a408c4810965110622084228cb7204432d53e5825a4f8e23e80faa7c316ac0f753df8b660f2a370c3270dc20b72072c0e527194f7600e819ca7b700ec15053d9811602829ebc5b110f522b61f888aca7ab138c24c53d38f321e5a9e8c5b127314f3e3dd87caa7531a5c9d453cd8a9a0daa9e5c2bf03c516ce2da85b30cf54f26350827aa78f20cc43053c588760dd29d1c5ab02e24e8a9e1d37b0cf616d41e553bf8b5620ea9d5c83b10d54ea615e86c690ff123c33d40e1864621fa034c069188e312c9d48107023204447bc91a91da2080c045908903fa0094876913f02e24efc8cb80370736015402b80d101ce03840df91a724de385c2138295041602840f187bf0f761f8c3cc8861030e1c740f7853723620ecc2d293aaa77f4efc70b53c18f321efa9dfc35f00d2080c84490ed02e207f489f81111da200940838f79011604648d4847b00be311c62583e10062082c3cd87910f2620dc43387b70f961fc4451871d03de46ac8d883b30b4a0fcc9df836b06d20f2c2a385530836122c33d53bf87160dd494f80a10936115c8d353bd8e0619ea383c7070bc14ea670b8d3500d207f49d453ab8c560b449d585e0a7771fc49dcc08b0f254ede3c7878d276b1b5439b53b38a5215aa9d5c6e909414e9620c8446a6331f341e152f188f603fa943c475093523660739286877711d446c405180a20e1a1dac4c1075b21bc41a418d8d361c3a034c1071ef20444768808b00d20edc876818d024a057c9d987cb1c2e0eec1da83e1232e4e5c69a802100521e4c0b8908903ee4ea20c6ce1700d20f948d583e1232e0f9c8d881111da204648d483b9076e0eb48d793a527661f3c94285f910ba0634978820726324eac2e853a580ca01a20c6d1af00d20f948d583e1232e0f9c8d883d303ee44fc9d28111020e04648d483b9075a236c2e685cf236614dc37488a70e4a14441b7836b0792122426a843308860dec1be86950d460264306818d0f12067418e81b30439032e39284d080d301a470b40c7818e032c00f406980d243b29d9c10702223de476893a7811603ea034d1af0b524e9c1e8805d00d204940888ed1020e05847bc847b01163b9c07d88870fb61f341e18017000e0d7c0079281232e0824105913f03ee42249d585cd030e183c0df824ca50301ac94081eea7630f44376861f0ba54ebe0b881eea75b158c1c0406980d2385a9d5c53706d60e648d648d989be126a43dc3f325490b46239847507960fcc8d5416d8a6e0daa034c2d111b234d4034816d004e00c48cb83f1073621ec1c2836b00ae01542b38197252d05b60b690eca73f0da49bcc69f0ab14c1e012818b014a317629b842506dd0de601b801e82db01a489f88d91a6a4e9c0838f7908f6044402e91af07a20b442d4820b27561ea4418806b026a46ac1f9816d002e0d7c0f79197255a0e6c9d2888718ba0daa0b6d1af0b524e9c7bc847b1da20f4416888450f2a1fdc443885d03de4bc40b688db23661c9426a837911f70f244534379886a0fcc1e5848906f2465c01b844311d3026400f437986ea0de41c5855b06d6180c29b860f0b99236e1e886ed0c3e173a034c8d91a6a041c7bc81111da2022c9d3847b00ba46bc1e882d103ee422487680250b5205c446d88df108a1f443fb80fb00d207ba46dc1f7211243b40b8835f11b6465c1f8839b006e0da402a92c9070523669d481111da2008401481071ef2022c9d3847b00ba46bc1e882d103ee422487685a911be05c446d91ab026a3b9c42e92f1260e236246dd1af21da16a41e88495273e4de48d9871111b6018c0f788e10fe608fc12092ab11d223ec3ae849ea6f318e445383510a221c949bc53ab8fde01742d4820b1076005c0f753a980de44fa46fc5a902e21e6c42242d19c2e46c446f82d09197232c0f74c498f2a311642e849a91bf46bc30a913f0c2246cc1a891ad020e3de40888ed101164e9c23d91af0b4e0f4402e81f7211243b4012821702e207bc3f887f30f321eec955880925e20d7c0b5919701a20e640508843884a0da2420d38d00a50b468d8884305a2081a293c7c111210b468d791b1274e210c89f81071ef20444768806f1a6a083c876822105a20d7c46f91970c9e0e6c99242d1811611ec10783d100ba169c6228c49107621143ca883d112a1f443fb888710ba17bc2f888c711461c742e785cd25e21c5c16883132356149c37686f30a6e1354353836f086a2324212884110d1210e9d391af020e04447bc8ed108f60f4402e85a703ee42248768025042e05c442181ef001e232e3fb88449087022c1e8805d0b4e311462481f7211243b410b817103de1fc43f992ad0fde1e4c3e68887112a0d8c1b088c71146173c2f882cf05a21bb437986a71086232a9d3c11923514e96307861f236646b439288a70ac614d61e4860282ef05dc29a53a3842e07ba9cbc037272d4e7e37693190a2246ca9a0c47b01f94ce61e0849ea65315242ab867aa6431234453531f8d2615d42948558a6331ba437691b306a218e4987c7250f154c1e26f91a6a5e313749785305806e4e7a773d28508f63b9c07d52f189364a7e21391a6a4d74a1423d80ff1dcf00543ca48c788f6230e04580fe918349b412645618732) (ReplayFast.packedGroup 6 0x428423a84e506be07f40fc90cd07a2017484887950df2217424f47d789e242fc20784110c1e190c32590cd21a20f44376888f09ba13c485f93511d4e50f425144f1821e510c83f945921561f5c8378fdb26a23a9c7a38931218e014423e812d0f961f24419886b09e21054209838b07a60fa46f190a100620dd421d90b689e3192c31d90d1219e13c41f1945d8e32130a498d0b728b242ac3eb83eb082641bc7ed840f074a340c03c907f0c9643449a88ea701a6140c07481210496424419b8930a8b341bca2c8fda8faf41bc7ed87d728b742aca2cc0751bc51f5e26e906f1fb64d4475385090a2642dc86390d101aa510c83f81f921220cdca2d87d702ba04b4a2c545ba0de3f6c9a88ea70f920144a2cc10f1e8d510e83794431fb5515e1d28410a8ab10eca29c03106e95146321863b219a169c867543d884e42da991c47b274d41be8378119217d41be9a88ea720de340c0108107022e42dc7a39091084e035c04580a1287a1eda837d3511d4e046485f9323219a07f483f8107022e3d1c848906f0596231c3e787991bc601dc45e90ab0b56433ca27c3a52515513621383baa647378c08c90bf020e045c7a393232121512e1cf840ea6470174a25906f00cf019c0329322a89711ec1e893511d4e41bc16585a9118e1f3c3e687990786005ca1f5351a6a204447ed5351a6a243340fe9444a6a34d440848f46a6a3047c85f8de300e641fc0fc90910df241bc1e8847b28960b2c9a880fca89704a46f153518f9e4a1440d885d26a20bc2a24c5c30b7e5062a23c7d110cd511683f944380e6378aa20c28901d950fe2d481f291430ab4450543da50a231c165906e8b2f165c939543b8d021adaa1cc1b90ad522860e688a1068150de36b86d9079550d616480ee862f0c5c38d5433841a07c2a18c3a1006e22b2a17d2c725760db2a16c78d0f1650ae3489272a853145420946898d120abc176809ca84f416c82f86ed20955096186833ca8470c0c981542188c21aea16fc10305bd507e36a8732a67f11d499f541d8902506e1f983caa823138420253fb8f3620da0f7c795110e173a0bac175034e07ba86bc7e910090b46392878c84c3006413082d100ea323a767c50b01953126218930085a3006403d826180324fec1308d331a3e342c670835f022204640fe8061195a34e469f8d3709e60f3421381070b52331c23d8c4884c3006413083cd079e0b447fc81fd20310b46168811922850b4608c90d684c3098400c811100e23702130c01904c23b3c80681190042466c8cc84f3084e041c06b93ef1eed098600c93fb071601c41308dc128360b4408c84f31c350b4608381191c360b4475d8f630042035ca01c42727df11ec04593ee85a3041c017835f03fa500c76d94111f06008406b82d0a80716a46c580d7084e369c010940284c300bc1af8eab21de3f9413081190042035c08390f11ea213cc168c42708f60b44430849a81970fcc065541b80c200bc1af91411da604640fe8021236a07dc8dd81072116503c7bd54198786505e9558498a7430eec23a93a0a82b15441b7541381ae0282a08c1f703fa424aa07c08b08f6237a86bc1fd23891f963f2889084c3435c0fb9064810f021c13053fb87b64feaa05c171030d212e419884aa80b11ec41d53fb87aa38529dfc52d0a52007c1c3838507de4b829d5c3ef25914e3e1f78384a71316c430451afa63203fa8d6c399264946a69d584c09da3017c2d488450fa21fdc76851a787be4efa768ced101f5465e245848927fd43b62d485cd201f17e44044f7989160f2a70bc5a90f2920f6419883c9a6b16a441d4069874e4f3200cc069201e385ca0280190212017400c8069201e3de469a81fd234e047c8d791a921da11ec27b83d10b524e248cb835f07c21e548d6885d074e210c24d538987364e5c94fc0af06d134d6034900f00da34d28d8c3f126b146ae10581eca27f082c844c5a903dd3b4600981ee98971bb427e84a2988f0aac35c42d18116017c3d187bb271e1e4a028c08b27c900669fd8069201e312c70b8019006e0e6c1b583690d3e01cc9cb8057227e07dc0fe81dd0ab214a402840199c2e0174768801923524fec94f8069201e311c625919706be0f84039913f024607f487691af0b520f44844938906d60da434f82d126ae1074a0742d180d2403c43d82d1281646aa844c019235201a48078073227e07f48d783d121da07dc84481711da200942d4919707c200c49fd929f189646c49d182170fe21fcc95692810fbe4aac443815109461bb48d9938906d614dc0c385cd037e183c02b805b235a00cc01a936f0d8203aaa07c5b10a5607dc2ac929b03ba18d400f805b006649dc075824d059217ec2d0540d842e4a02a05c3c325564a1aa04c491091e4ffaa01c05f011611ec05087c110894ffe2a385530cf54e8695583c2803301a48078c4b2742500c9fd91971da2006470b532ba656015200cd1a700324ffc89f540788be11341ba401980d2403c06a8e1721da07dc8448171004a022c02f835f0062006438a80a1084a4e241b453fba7f634d29d0ce1700da34d49d0940580e644fa9d0c1f703fa4e82a01c10f1ef150062a8819ca7ff01a4039900ea7fb20cc3e553fb80d2403c0368e16a7f31f3400c53f787364c2a9fac0cd08954a462d39290a6eb074c9ba53f388f64f942728c45a50a))) (q (q (ReplayFast.packedGroup 6 0x21aca2a84c1234a10d444754f387d20e0aa78c427093546ce8df94df1a8653c417dc2fb236553c6a6f8d43071a46948eb803700ae38940ee8077229953be7128107203a53bca6f8d4305f70bec8eb5309806e0fa498454ef80ea0062a76c7df0fe14d9e1f69366a9d70fa41cb8410a9cf1a54361535987a2217c97f849b07821732252c429094a4d62a72c3a32649538631d9288a9bf43eca7094df23b616a4a7283e9072e103c20884dd0c1e0daca2d8537084a12b48e483d10b9a223495594e729d6126aa72d4ed23a253948e491a5005e0d7c0308119023e407476f810f00f200847c2914d00a2022c0fb87cb212e05c43c954eda9ca4724a7083eb0a12103c1d191d6a9d711ec7c254e986be11d41ee8794a9cb53947c294e79c4a01b4083901ca9cb537c8ed83d1234a00bc1af806108f63894037806d07c2453480e811103ee3b7c84b80210116237aa71c3a32541538600c80711c49537e0fe914d00de3892a6ec3a32799536e1f48410a9b30e6c1b454d787d6104aa6ac6490829534e20c8444a9a311d49f854cf8c7652361d29288a3bb0faca4642fb87520bec02d94d100a90bee1d492a123ba38941f382fb03ba07f40fb864900ae476c87d9097082a104401385a702e2085c0b383eb2502407409791d085f70ea4712914d299e534c20a816705f5533e8a68e25006e4694a6782faa9a70ea402b85891285534601b91a5299e407471281dd00e64532a67c3a91c4a4a848ee8111020e3b7c7c2808b29a2059c2879387299d534695091dd081e10541f58649299f47448a694bf841e4a0a305c08b25050bee039901c81c30bec07046058c160f1c3024143a97e050c62351af80be0b2c2d591aea78b0f749e254cd818a03aa300c5fd0c020f2aa65cf25026a405237ec6d10df91bee34386d10b861beaa64c68d04dd09de35180b104ed531e0d385e91125531634090d1856a1ae215bc2b721a1529e18994a6a9870d0497ad2f50d4d165e34a8596a983164c95a54bf8d0a09b2a5ec69d04e90b0e3ba82c3253952ee65f82cb19b952e66de8dc10596367aa5bc46b28a71a14a2954b586561cd2a59ce25026a4742a58c825295f22cc35c54ad86461822a55c341104e1ef4313540f804a503a0f8d2ad250a07c40f683c1002603faa54c6d30d4d09e60978fa283330ae4350819904f1529e36984bb0d4d0af634b82bca94b0c7c1ab42bd857a1b22a51c2bd0d2e09d2a50c1710305527e31d9428a93b0824126549b8c761822a4cd4991b8e04b47235499826a04a481f437d819e0df4973488f87d2223aa4bc69512a5525614b84468f5f1ebc4395283826a228c94190b6a92711ec165947326e650caa48c2fd06b11c760b8871c805b12041f59490805700ac01654918a12135aa47d35728390bc619a82f0a86716aca19548d8a1e103aa45c2bb04e5522601b80568faf0f343eb548780be0b2c2d5926a902b022c3dc87c9102a027c0a6c0f9029a0bba237c42708dd38d671a849ea90b1d2c56a5483803a0d741c2489b8fee226aa40c3e9073e51fe01b8384a8fb14a42b4547b88f604a407e42f18de20bc2a3cc3bd002a0efca3982cb28ef1f3ca3ac79903e551ce16580fea8e30ae4139546f855609c2a36c075193951ae31f8410a8d3017c2d482cb078620243e6879901fe004ca1f5467872200bc21d83b506e9519623d80faa8bf139423a8f1787a24e024a1c3a706d505d60ba889284ff09fc77c89431e2e1424a2f4f1784fe3be41e9840f07463c5aa31c509081d250e4a18eeb07c2366aa30c31d043d250e4a1945f9e220f946cd508982e24222a2dc39706d1250e4a1945b06d14c261cf805507060314984545b84fe0e5c77c494384fe3be41e9839712860e0c21f84330d3e0daa4a1c27f1df20e5c0788f0328b63c6478583d3006e00ec1b58cbb0d3e10cc33a843f070215ac2b98575081a143c2868e9d01d23c7486780d90dda25444a1845912c5516e13f8ef907a60e5c208827f1df218fc78b54598d3610ca13fc3db1b35037e1cc836a81b7037c13f80daa8a70aac35d53db80724f6a166c2cd252900b60168806a8a305fca22c1c921ae09c29f3c71727cd4eb61f893aca8870a5c14380eea87b0fac207538fa7ba014a9a8c59503c943b61f09452a1a3119434186baa19f12ac34d870aa19b11249c78446a18f188430e914c96bb303403e8b5c96bf305c60d807d16bd250603090ec8ba702c44a045cb937226ec22a89b6817f030c05f801e8767172c1d985d2964f01f40388b8c960b1f7c3e549598192007a4a0c6a304f124f6037807d1c79115e4a7895908ae24f422a894088af117422b8b0a92b3253c57f893b08d62c124a7c959164e252c233894e964f11b42348b2692b3114c22c845b12b142fe9078e4900ee45c243ad2f310e942de01883e100d542ae1eb84e70809311e3428c46a14322cc44f509187b6380a83fc3c9078a41be35886af0c053f6e01c83849e8f0a4c01e93129d4f10ec6f1c26714fd1da61e483c50ed21dfc3014d358aee4ac2681c3ed0c6e1032498c5a707b21e52447c03707051f5e23a83d710751b6e0308d3486ef00c41bb42df8db60b7a278d06f1fb651148378fdb28b613c43eb83a51a051f5e8378fdb00da378a278c4f128a24a2486785a703fa4332278c4f1217e41bc7ed87d707a60fac1f48de3218e) (ReplayFast.packedGroup 6 0x2c8a3dac7b51051570e29585bb0cbe1562ae0d47f2b7f1f4443955bd9dce2172addc267150d56e6338870cab6f0094133809eab6b10ec59255b3818a112aad8c17118e956be23e82cb28ef05c42d594771185566e133818890db10ec096947f08fa21ac43687c91066566c07d4bbf977e2ef415055ad8f9221ac26155ab887646a23f0c0a70e2b1c543f055a9a916016aad3c31f04994b7633192dc97fb2fec5fe82a0ab4b132c22340f981f203f400983c103e5568e0319340ab4320cc3f854f3806e0e7ca79559f85360a24075559da4e21682acdc00b278901060c1800b0082027aacac2892b2956668dc93c52395565e01b839f2669564e1659592ab2b0a1c1135593876e0ee407fc0ff002607caac8c6f1267d563e0968daa973b2e6c5ce867aab1b085c899558b8d6a1682ac4c31b0499389620a86ad0a264a84712936eab0f0f841ed9098ab0b0f841f2919ca8bb0f9c23e813528b9039602b80e500b5560e16480eaa91f156ca474321864218221d0c1dd074156061f584da8d5b1ac435685a0a9130e7ca44557f87da1822a6dc39d29b555f626e8414aaf70b2ca1f801301f1050e39d8142aa3f1bbc19b82f48d5f12c438946678cba199c357951ea76f16ec1e55273a76e50b4939865f0e6d55e624983caaaef160c12655758ac64eb47ed86031016111c3388732aa431bb4a9043c3878655ce95584a0aae300dc1c3556f8ce21c2aab6c931110d2db65b68b6b054155ae23286bcaad3169c30885c8aacf1abc302549f87da527aab2c3c10931558e1e28410aac3038c9c3555f89fe187420255218c225482aaec6ad0d5e1e32aadc64b2aa55566a4b878e915b191c1f88563115a3f6caa7926caaaf169c30985ceaaab169c30985cc915b191c456487f90fe0412aa9c5170829554609290b687430e84a4448ad87e2158c45685a11fb600ec36082a12a9f086c3938604aa9b144c681554b8e521e328f1c51323c520462848810aa9313aca845547859607c243ac6152455141635388750a094fc61f193f0a8670b2ca195545a62a0ecaaa1c8890809550637c83b2aa7f08342d58171119554f61658abaa6eb4dd446c805a9c2f018470b553b88fa1b6aa08c3d7282154e60d681e2a5af034c13392d6aa6f00bc9e255358b4e5342a99c0d901a63bbaa98c5a707be1e5241dc5a707be20eaa97c10f199554b637c81eea91f082430247058e0a523aa95c6e305c154a61659352aa4f40f437c9010aa4b16a42e753bf80c24efa498c05f1261548e37c95218b4e173a44bc8691106225aa8fc7130f0d547623e9468aa3711d47c2493188f624c2a59d4b30809546623e91aeaa2f1c94285878caa2b0bb40a15513821a081aa88c25904ba0672a87c28b03c5543627d9178aa17065415c82ff04e5075e0908206839f075c0e782a0aa1310eca3f550788f651a2a82c61323194c462779310aa070c8c10f550186560c743c4422f8bf216a494787990fc6502c11793aea9ff11ec24d54fd8b52502ca7dc7e50ba153e604f87bb102d53de10685f083df169c30a81ee903b207444854f580260292a77d4e929bf2174a2f54b39262211a3e3c0d300a2022c3e354a9859650cc9b99352a8ff04b423e84c0a8f3017c23e931900a151ce4078282a35311d427291a8a7e3017c9f8546f863e0d4aa33d271073a15aaa2ac47b08ea3342a25c3d907aa353aa11c4f31d250e263588388a7c305c49f054219962332c0288d56a7e311f43ca53bf88ea16ac9f8539187b20f548fd538388f611d47cb535388fa04b407e487f892221fa990c6a104e94bee1f19390a5cf030407546698cd24efa935c05f24d53b9e02f8ee6a5c30f74a334931879e24c28d3c061234d22d630a88b4a5330ea494c501d806e40720a1c2ab02854b3e23d9472a553005ca3c51db87c251527a3c2911e8d475e3259382a3a31a0ca10483f86c220fa20bc361082d0dde1f08376a3930c4ca5451bf87d2512a8d9c68528dd46ae09d9320a34b1dcc97d45d38576174a8a6c69d284543ee06292e682ef16dc0bb50978d664b825d5c693259d095612a8baa98eb16ac0f94c59890e4e6261cc39d07d251aa611c3eb0a1e4aa2609c3e9073e10425ffc6150bdd2f4e28a8414978311d4260480b9016180a5b8c3e9073e4d4a3eac5290af21f52428c55106d9095e3e0885084ab2f4c61c825718ea094c12a825103f207f462c8c8118461be42d481f30fe64cbc179425784ae047c5e0425798262dc40108bd31872095c129825504a2308c08c81fd17fe3204069943f2782027a609cbd3182630e263dc39b06d5304e129825504a207f40fc81f7190231646098c23287e31ec3f887f30fbe4cbc0c480251782047c84b8c74a03b0e6c80e80570afa53aa63dc537128631ea84bc6f905e52f4e61190970fe61f34129807317fe0444083811917822f4c4638c74a12f094c12a91aaa03b0fa4a3f4f8589d610ec1ee84c09dbf14242094e258d8e198434985710b39350e16486c6911f0e9c94c42fb85f6537c6a183a723ad0beea6f8d43111e4074712807505f5223e8df81192392223c00c84f3079a53bc7c2847b02223b7c213849b10ca21743cc92852646389403b8063229a07f40fb91db21f6422484b488fa9de3e14a6f8d430232472423d91bf236604448ee8edf23a252cc712932307ca137c3e587c91066)) (q (ReplayFast.packedGroup 6 0x774ac54c51a33a0d7c32590f300c25914b1b91c118a20e2c20894e107a6473c70e8217236e232c1c8847b1a76472c7bf810925320774b25c0350066016cac1936eac930fb420956479c3a58dc8e082fb0dda591480a84fd07a2591c7bf9649094621942fc9521239e58eca705649ac6e4704084936d1dad591e8e082fb0dda405427e85bd0e2203cc094813f0a3a273ab22d637238204440fb8ed7211e38740fe8107239a3dfc87983d108f6591417d86ed2c8e127c27a91b6ac8f219442e8799250a42240319322ac8b58ecaad56438c9259061d18410ac7f19d43308432ac7b4abca73836eac6f58dc08c9014ac770e8c8e5442f885e516ab1bc11f2c6d58e61d1930aac6f58dc69d806d1c3958de70e8149261246740878f7f025201ccac28031228a07dc0fe908f21e647340b885a92502085ca6791ceac6b12b41b456339c3a40540368d3aac630e04b17cfdb274958b61d4962b8c8a554ab14c28704392b86b14873d16962be422c8ae0ac531cf45a58ad8ac4f117449f562588f6137cb11c1350769588600d8056ac3f0c74194816a96972d245a28af796922d2a39ec73d168a2d24b0f473d8e861d2439e8af696971d4c5a54b498eb21d1c5a4561f8e861cec5794b498ea22d22b0ec73b0e8a2b9aa9cc2930cf2111a122c2452a71586e331865f0212124a334cc7b073600dc33493dc875b4f141d68f849097212c8ed53c3a7862172b0cc36b06d21a7cb0bc52b0ab118361f9860d0c0e1c9432a561587de584e01b83850faa015a211c67b0856108ab08c3a523b9583e01d93b306d558361d29462ac17169c1e8861526d1518e1f59462ac130c1438855a78c7653aaa8ad2c5257e0dba987c511261d51061b49343a6865072681c50d1a054f7663d937929b14ce63178412a5d70b2c0f8881305dd48f60da85310ad9485699c85d0876b0f9421d83b521d9435e20c843298e71d44a8a41cb84da435c0e54c118b0a4aba44bc6a90a4a225a2aac55526b52efe5df923709c248525dfc4e309da482a5ded30d247a483427c923096cf0a6ca204b5f8902032c975882c96bb4f7402c44cd8da6088a210c4cd098e0f2a04cc42101920262509c6950d8d279e4f38239046627824f3c9e70462284a3e8c1e72b4e0a8207fc7d10fee03fa5a8c3c9024a229a246cb9d177e12345a8807d16ba04445de4b5d96a607f45da4b5382222e725a8c11116a112365df8c1103fa2e741fb93130406045c08c802716ba2d7c0838171004a018462a807d16c62d9c2468b5298ab01846138c31178a1236165848c96bb2d746034c11977e2dbc0388ba897a3017c04581712c152efe5ce8291051e0a1414996091752017403b8c370232045c989810703ee04446398c55004e2f446088bbf27f2307ab05c7930f964b3ab04c1fd2c11568e94295a303e158260348b9d2626080c0838117022204640138ba700ba01dc60b8c07178a309c5da8c3127f305c41658025091b022c95493f9118d0106246825b04be01029a5c3f32695581e10b8c16abd316c4a0e54018cca19e42a8813b88660dba06fc54d01bd010609d8104801b00340204bc3978608341078b86984b013400f4bf18a9a17825e1cbad041630925d9c03125012e765ce807f173a01dc5be4b9dabd22e7403a81fd03ee2fec5ea83cf280207e45eb8be30b522ecc2e886f917e22fca5d9c171110e222c95687df287e0b2c5e181092b362ecab02c3c10941580e175943eac031f7c0c155ff859657f601295fb81164ee69e9943e973b57a433b86730cca19e45be807b169e07f41bc8ba9173a0f3c1ea86770cf219943398379173a0d7c0fb8b8103fa2ea4989802703f22e1c5ca85a902e24ee45bc810f02122e8c5bb86f9004a099cafd95ddabba1742afdc53712862e9a9dcc17100c20b2cae2943f17461fc408f8b77004a4ee2afcc1712b370094acd55f783f2048a5f8c285052607e40fb8bf717e20e9c08f81dd01d6016a5f8cbd517c62fc49898291050a0a4c12c8b57007a03bc1c98399023e2eccafac26701ae247aa00d31305220a4c29b836b17ee0e9c1cc803c84bb097412c9400abe74aa4ae2437984ba097c1bc55f18d1e0a94af7c2e725fb4bf419d55ed850a0a4c07746fd8d161bf2af5c25b04b257acaf68abb05ce2a4aaf6c25b04b20ba41768a70abd7096c12c8a79154e0bac57355e9971a01d45ee53c3a50a4b3a2a5c54b2785579e1e8888710ba173424d8537084a0db2ac9d28507a2564ca4346c18f1e1e2c36087290541255648c85e912a9098629b826106d557962798404abc73fc480b95071e61578623d91aea63311f498c9352abbf07f467755dd8fca06223ebc3cd0fae2124a0855d382e20184ae955db905e1edaaecc043030556b6096805108fa56b240ec2670dde2072aebc12d25c157561ef843b2a6e1c6441a886f097d574e04582cb0f261fc4ad8532f84ce022c16595b1029b1fc43f987bb0f9a4cbc0a695b6aba30b2cad8556986be11d441e9536aa430f44a90540f8dda55a240ed51f103a0eca166c3d100c2503a046c26702e2018401287bf0f6e1f8c3cc87910312060c8448c75011a022429c853b0382071c10a82ccab9f1be425155cd8d3a09eaae5c649082157263f285ccab8f56dc9e0943e84af101412b95b6ab83570402855c588f60f44a344b23a53e0152414c4eb0876) (q (ReplayFast.packedGroup 6 0x44da805d2c106465622298c1b50a6205e2766c17f09e1384e0bf81a128891b2e16486cb0d8e0ea433080ef0536030c0bc92789a631434a6b4c3f852a0a1c0f04c3d85ce2652448c11d040d20a607f88908fcb502c3f2928e8bdb384c8c485ed1d9a30f461f918f22d60fac088900b214246048bb84f7105234c4842935b074a464c29b8369082204741e884250c1e0becae7941b8df25512414c5ed1d9a0444414540f81fe219a9efd1970bae0f2a8aec5b1283542161f583a526b60da434f919708564f7a7bac6090c0606e42b64e138bda3b3470981112015384e709940f096a4284842851d1eea45741f48397081d42862f690a0a82311d469d94dea1d303fc4224f758bda3b34088900b21d221ac1ee811f021246047ba84e52a1245da8c7d08529e143a6842900b0bda3b343e4811d02120bec7ba952921d142162f681111d9917b62f6918f22d6041c7ba808b0232460423d811705f645dc8e5908510b9463e8c785ed020e3dd408c91812c220e941b491891c2659441f2813522ee00dc26f915d237710ec8dd528da78e51328ddd3232b7e2f028c7d18f1a614656045847b004246ea8c7d177004217b408c81072302045c7ba842705f6022ca0987b7210b4a1496790e88bdb17b46988829a51a402a2f6d1772a0a0e941b492a30bda18cc8c745edaa0a4d6c2ed91930c1e384c04d930922ba0f841d283690a6e402c8ca864d29ca15cc2c4908500b643eca089181021e58342568f75231220a404584eb2b5a17b494154118b4e0f442e68887255a5042951c415082212b49515505a2d653c680580751c25519e28483eb081950469d190e8a81f01d48b553fb80620b329f4c491091e4e4a9dac117040d4a360368e12a143047c7664807910a227a047d0a10c4d00ae35481a1039207344038023275e05c4015808f27a53fde15c94bc9e6f3fdc1658f3686871aa415681a125190cfe19593b486030c040ca94a284fb0d0c13e833ea7b713ac27291b4a6db2b9c59a874916754c369868c570dda46d2986c6ef0de248ca53fc391087629fa971c35f005e4fec76d52d9878a0f1c3734bbf8d0a4b8c6234b49a5b2311a5a2c4b5261a2efa57ac73d168a2d2457a533985120a6c0775311806e0e6c9cb805725921f54ab8526f80ea38628ecc39b006e01628e9cd3d239f0714278473d8e2e1cf23a3c7472c391bf617586fca39b0fb499c51a787a2503a8d0c3cf2aa921d63108874a2930f3caab50938c425412847c3cd28211f1e01087c6a033052498850158372519a7c1c35f234d22d61f388b4899b0c4c2664edf87d63b7a064c0c927d12fae5ce8bea98d7123463548df80c2237a710d3db24dd232e03088ca9a7f1b741e54c579c4234fc62b908e9db70e44a9b4e21a12600649ad8e212342407433481972911388662b91491c4240548ec820f239a152c0399019020e04447c1860b1db54736849801918ae4524710961100e6406280ad09300320e9495091d298af40548e6901918ae34fc0368e2098af424c00c8c57074a533c1b491d30c924a640ee80350066016c9b780af2b05473680a9019212600641f483972b4e38840368d3f2c264d6a87bc42b27254056849801902223b6c08390f71f06022c71090151a7e4704a679611234247642a591c5842e4a0a80ad093003240548e95093a12634fc0388e20a377109c8e593ed2825424e71080772292424c8e091a0a127388403b914921ee07dc849817100ea40640888edb004a041c7c1808b0232471423d805d06be00c43c8885d2376472e1e684f329e1470601b81f7111e19a28dbd4d918f6467634f8432a28b04d423e84e7076943ce2ad84350e4a032c1f98534a11f45240378e20a02b1924a6d91a1005e07dc849806d203204447bf91bb1db6152c1c8843b278a035c41888350fde216423791c5293e47649d190f688df137c2374f7f8a1e535a76bc50d0a9538761c895689a770d7ca984ae1874e4c922a5cae10a9607dc8a24ae195c200648478d3b239a0f3c70e83db00ea40540888107023243cc76b8f7f238211ec8ce936d15c2006424d84f3236d46762d4886510ba1e647738063211134ee0fe91450a972b8400c80771c3915062a0854a915b0e644564ae1a3962b8469d806f1c392b868e59637074a4d6c1b48e1d00e6405408896510066595428b816902ce4e9417d91b701e2016c0c68bab233a4a2c2ed872f15c146769ad91cb1c3a0e9403990152caa059c02d819706d258dc34f8111086619d428b82fb2ca200dc8ce835f2b0a47040838f7f08f601748e6855907a21bb495081ef239d5956b1b83a506d2472c70e8073202a594401b919d06be56148e081071efe11ec02e935b0a6e4ba4b2383ed239a473cb29c3d1201f169c8079290aca304449ad869f074a015c02a819702ce591c20a84330b12593e33a8558ac9b0e949ad83e929d618dcb09411b87da046ab23c4150bb60daab22c3a9082158ee1d492a0ac67180c405936a86730ce417d560586d614dc1b485d1084a5812ac5c3c70bc1472e8a2847188e207f48e6447188e207dc8474c5187d20e5ca75840f0c96147242bc24d006a00cc3fc4471ac7658dc8e083d12c8e192c87981710b5253ac628919d2c8a40541b4841129c2105421283d3239e137470e93a3042e46dc01887f1250220cc42b91cb06ee156c0a5963308e2) (ReplayFast.packedGroup 6 0x1c6c4b789ab02fe2612333c3e700ba1a74896912521ea1e3489944b9897207dc08f81fd03f212dc388864b1a620424088866f0daa199c11f877b08260f4c1f4813f0ad213c433887c380ba1b5c34e912d224a43d489991350f1b440c39bc3d128211a7638d805d0db2499c8ea869d24a51b6610b86d88e3704bc0948fb68db326044bd85e712f91b5e82d90531e623fc482e90270b5204d40b886a7842e2eca34ed5f307a23edc7e094111f1919c67298e1f1bf236ccaf98e628ccf1b540fb811f03fa07e425b92c50d6a1c4432586a6897312dc35a811f03f207f4388864b03ee0fb4209877b0ec6199c25c87130ce219cc33786d90dae46c47ba408f811e1ae225bc11f03f207f4388864b1a6204241ca877b0ec612dca7083ed286e1c4c34e95770c091a7611e86b50cc6197c34c84930b3617ee2fd83ca896f07f40fc811f0e22192c35a9641061f04440fb81fd03f2047c08487110c9634c4022839501b61dec3b194db0e724b2c11483f7080e4a7c1b492bf0cde1b3422681bf047a077434e8671061e052c2228537096d1a7649c891712664acc8bb44b7932612dc2cbc0631b92373c6de8dbb190e0f4401194fc896f28ec5298a47097a20aa226d59d04990e56388864b05e70e8c20a40db8e22192ca6d92cb0ef61d8c06d86630cbe198434c8493061e4edc325873904520fdc2f1813f135e26644da827186261b4c46640db8e26036c1f6943681b71c4c366866f0e221d8c3bd864b29b61ce411483f7027e26bc4cc89b5062645dc46685e712ee49c44d64045823e07e40fe87110c9634c406d82f30b2e047c0fc81fd0212044404d8271027e0112138c7110c96536c15886b5065e1ce496581f704520fdc20984150f1a0fb43e183a90daa12dc39b833f04e21c4c14a8307288622dc45d86610ae21ef43cf86270682056c0aa8954808b047c0fc81fd0e22192ca6d82b10d6a1ce408492cb04520fdc04d8763008a1c4c331867d0cc21a6434e84930d7222bc45b92f30f7a0c3c1e585bb0bc6189c22689a2861f0fb420385a30b3207442b84045865e047c0fc81fd0e22192c39c8109259607dc088809b0ce21b6436b8445008a1c6c18787c307950c3e15886810d7222c440088b70f7a1b3411483f7096e189c2f18973230246cc4d4817f061e45dc4ba4045823e07e40fe87110c961ce408492cb03ee08a408883f701364b341b494e1015e02cc25b89732302311c4cd899d11fe22dc22c804510720e524b9c6cd0cde265c1879177231e25cc938898e8e370cbc114871b0f8650da2cbc0db0d6a0cbc08f81f903fa1c4432581f7258a165c38986d50d4f1e34353836a8e3726848c0898c8d4f101ca1b459783ee07e40fe811f0973197ca8a44b7896e460409f8990896f04fc4d1444d8612460454f86d30e350bce06d82b1065e047c0fc81fd0e221ce4084822902220fdc186814f0682209441388b30f66020c0428a9b0e2619c4a1b871104e21434a65864b0e7207dc1f484070f86111462386bf05e629fc09a8f2684e31ad4388864b0e721e3436a87130cfa1ae206dc11f03f207f4388864b0e72042496581f70222026c4e88a9b0e2619c433786cd0daa036c3b994a329ae104c20a83ed07d24b34138844d029e264c17984b7152a12f42228a86896f12ec25c8445151d0bce6e58fef1e5e20ac03181f110260bca226c09b022207e408492cb023e07f438887390e2619c433786cd0daa1dcc32594d7082a104c1f683e903ee4b34138813f2946262c4cb815b0b2e261c2228989089a12dc81f4597822202bc2cb88fd12d6010c1d183a519d909c609f82290d4e09c417389d708e21a344e489d5096e11144e24271854a08a44d0899f13521a340ad830f06822094410880325e609c438d817f0bd625d64b6823d12e91a9e152822907ee0c340a7899306820b9c4128821104e200c97987b30106018c3538abf14861a3411e827102fe282a353c71b0d4e179c25d8a3d202a2ada06dc6d50d9a19c4197811f03f207f4388864b0e72042496581f7045204443c6850d137e036c186943707d211143e18993134a29d45658ab5054a12f4a6149a585ce20ac55184bd1515264ea658dc08f8752f47fb8289050e4a9c12640db823e07e40fe8711065e192c36a878d0a1a0424088813f022204240fc92cb023e07f4388832f0c961b543c6850d134a26fc338873904520fdc04d943707d2101c22289bb138e264c485804508b6036c04287b30f85264e04d8992937f047c0fc81fd0e220cbc32586d50f1a143439c8109259608a4088809b029e05544d2813f1216264e05780ad137e57c44c949a5827e269254dc6990d360dba539c3e90795275e15292fc93a31c443258739259608a44e886990d221a7459f8ac323262a6a4e8c7110c964b2c38986710daa2744286877315862d1ca1b83e9027e11144eb8b2b029e12f496949d18e261b54366832f0e22192c96581f729ae10543c692cd294604fc4e88a73153e2a444c8815b09764b4a4e8c64b0e7208a415289d113462b1c55c830d24ea12ec97a49d1854a192c39c822906760b9c4128471100653245978b4109762742966c3a32589464e152833b05ce4b34a64518f8bce23328c4c5e324e1460615886852bdd0dfe84b801f06fe033c22551778bd6233638d86270f7a23328b5d2ab0fe5428617d8fc30596))))) (q (q (q (ReplayFast.packedGroup 6 0x1132232c85f25fe4852226ccd300da36ca1dec02b0212047c7d7802b023e0b2c89241eb81b2257206dc02b0212047c0fc811103d6036c7f68f2d0596404a06dc11103fa07e4084811f005607ac05b83d1089a036c1db83bd2bc511361e888650bf217441dc83bf2bc5036e0fe80b707a2127c80b80db09ea137c79b8395105507ae0fe81eb20b50e563258d3083d707dc0f583951fe216a42e88887250a4ab40f9801302e24bc478f43959fda3f5c187c5a902e2174499d81f283d70f4482540efaae6223206dcf2b05963faa05bcc5726c63cca05ad4d7027d020e575814f13a500ae324826b005501966fa806d1a2500ae324811f0222036c05a81090222047c022802b03ee07f40fc813f0c92536c11483f7013602dc12381dd01de07ac032897f1366020c10b8feb1e423f9c7f78cdd072258947f6408392fe0c2c4ec8083061e209c4ed834129460a944ca406580c601944708a6b14ca088c82a8f2f20923fbc7ec85a90b8a11ec0b888ca8447017409a8f2d1e663c8465f8f271e560f442d48e1c83d7372c6e48d9f1b7a373c6e18dc7190e0f4402f85a903b70f7470e40ef83ba076c0df8649045214dc2c792c72642105426e851d0f0e1b840778597134e26cc4ed9181132903be5288a41044628e205bc0b7008a00ac324824d0c92536c08481f902220e8c1b494e108221054951842b03d502de324802b049a044408f80b701de0bca0e8c9d912fe17ac4ee40ef8f02147205bc6490746168a041c7b30f7a020c3138a6b00c6276205ac1090222047c022802b03ee07e409f864904520fdc06d80b70bc653841f683a9082614740e88247069a1dbc3c086050a6215dc05a80ef067f030c93c40b58676189c44f88b306fe0cfc0598275016a19f435b437f93b6052c4b1433f988e27eca628a96867727640a5896083a3093404281d109b2030c1899278816f192405b9640810b02149b0431382f219d433785332af102d6189801b016a030c07740b5867602d4990859a862749e400f80ab212e0c4c195433b86260dfc1954313829625fc4b889db1382067c13840b78212044409f811f0c920c4c05b432b92c6251c227895086271924a6d8045021207e41d1836b06d21054057842b010a4d840f5c2470ede1e0480586ad25b24dbc148939281b71ce405bc51d05e502160a78155121900ae0fb81f903d6528c06d81090c9208f4805823f0412011408f81fd0222026c0158739010a0c4c28e8413082a0fb42c594b526da1d2c05b43138c9209ae1f59640816f2d0c5668a2f0d9605fc173896702aa3f3a042c739153a1d743a48a9306262a92015c64929b608a41fb802b082210541f584dd027e02dc53b89fb1506265418482ad008e021205bc13f04520fdc15280b704462abc4d38047061a02160a783410f6a0212111c2a504520c24173833b18ae275c23888251042195c3478803101a088c13582d5211211f43f992ab10de127480991b52336053c7c240b7827e28244b882e7029e264a015c3a90b1615fc05b833f005628248c98a2880570a940d0802b06120caa19fcac123262cf2015c2a5034200ac195cabd0d1a5142015c1a1054a0944173833b13ae209441086590cae1a3444287e7101a088c47b88f90abe0b542d5802a816f29dc4fd8a9904a60c2405b814f02aa265449280c1286902de0d08343114202dc0219435124907ae11e823f03d50c4e195851d08421b742fe8730861f0ac43ac94aa854f02bc059892481b708f411f80db03d70e8c0f542718d06010c23292d483d71924a6d94e10b46113429485a081b7011411f823d142e19240fc81f70452026ca518a7d01b610441f58045047e08f450b809b045207dc0fc94a314fa036c32484150212402c5558af3023e044428e83f70e721d9c57d86d30626463c577857506d5036e153858b0afe2bac577868d1c250116084811f03f207f40fb81110e22192c6988045096e07ac09f827101b61c44187839484e304fc9a687110c964b14138833f061e104c1e983ed07d215a42f387650b05179e4d6806314950c3e3bd8773061d0cfe388934d258a09c4325855b1072156c388934d258a09c4325833f0eca1dec20983d307d2160e09f87c309e10cfe09f87110c960934a15830f949e018c4d842718c961ce4965822907ee08fc11e8271067e160c18787732946104c1e983e9027e13c434e86d6861f2bc457c830f155109c639c83f70bc60fb420987730ec62bc457c82711551160e09f943915da26b43b9871b00ca104c27883e90dad07ae0fe81f9023e12dc02287110c9634c4084811103d6036c388864b29d619c471783dd1cb50c3e2f3827081b70e54388864b29b608fc9a68739259608a41fb87730ec6036c5788af915520c64369918f119a462457641eb896e011408f81f903fa1c443258d310e720424965822902220fdc0f5830f072a1dec3b9876301b62bb45788af915520c64369918e861f047c0fc81fd0e22192ca6d934d0b0615c40e8824d0ef61dd418784128b07192ca7083ed0b06104c3bd824c83d707f40fc811f269a1c44325878d29d607acb24856883d7192c3bd8763049a4b940f5852f2afd1e360fe811f03f21c4432594eb0f1a20e61f686050ec6104a3c6c11f03fa07e408486d4897350b412644b7823e07e40fe81f7096e12e4a8a46d59c5e19c41ef8e648d3b) (ReplayFast.packedGroup 6 0xfb41e995290f9e1f243cc886b18ea495c90284e52a12490a042c1f7010a3f747998ff3016e41340b886f120c6192c698905501660f4c1f683e920c2373c81485ab0062085c09a92808167192c23d81710826137482180b326821f3c3e4879910d656c40f990610772569c260843b205102ce09a8dce810b07dc37c87ed1fda3f5c796864b1a6216a40b882cb209207cc23e87f30f9a03f409a8dc8808b00ac084811f03f207f40888c57008a3f948098f2507a211ec37682fb0c9634c42388993010a0f4c1f683e9203637048068f830062085c3d4806a810b104420984dd2a4e53ac1d2900d25c23382022c1fd03f2315c0158109023e021402280b30252386a059c11f03f201148e18649016609ac2a540b3823e07e40228109005607f462b8085238646d432494db233611f49ed92e11a7207741d480a9a53e016a022c1f9023e042401581fd18ae021402282290dda1bac17d864b1a6211c405484e5025a11ec1e8805f07ee46e487794db0b524664a74835f07ba221c36d93191da2173443582cf22ee130a054c1f9005607f462b86ed05f6192ca7581f903fa315c08f81090056021402f847b0dda0bec3258d3108e204b4054919f016634cc0368e14816707e40fb908721d605c40fe8c570b52310c620864b03ba591494c83a901ca38541e98027068e527494040a989ca0f441af83dd1f0a4b84435883b0db6342ca6790f8810b3e047be8f510c92536c1e886ed00c216a47bb82fb06be34c47bd847107ba10ec8d4812f1b4d011629b810903f201147c0808387460daa022c1fd03f2315c01585c70a6e047c1b5935b06de0e5c1c583a31a7a10948cf91c3237200bc23d86ed09ee0bec24d864b1a62217441795988057042408f81f903fa07dc08880450056020c29b808518ae405c27891c31f020dac9ad836f072e0f4423d91b9071634f4212919f09420364011802f10c20a9c3d1817f0095023e0368dd6810b030c054802b021204440428f3105963fc2042c0b504e2020c29b802b021207e40fb811106d64d6c1b78087080e10ac042813f0a1a13241e592f7011e0a5c14c828f052a0ca43e8408fa5ee04f4149829b053e4d5c11380da810b020c29b836f085602bc1b58397022207e40228085011e1114224850d05160a5c1ab408f8056020c29b836b072e0dbc0558111045207f40fc811f0212011413881f726b6021c05780b3010a08fc12381d1003e48f420380c30152023c18981790a1a14ccb1e842102ae0542047c08506760fdc1448295011d0746042833b07ee0df40e8803d05120a540dd808f8d920d5c0a8837f0e7234c43b7868d0556023c30286670da90746042833b07ee0a2c14b86c906ae05441bf87391a621dbc34682ab011e178c0e8871b0da9055e27890a102fe28ac5168743145d0546550892513f62a34021845d1ac9036ea5281e7049902d61388111021202d40418537008a036c0a880af06dd05460ab81510296256a0abc9cf02ae243206dc0db048e09c420983e907a6044408480b529ae030c05480830a6e011408f81f903fa52e4415935b06de088ca5d80af121a010c4b840db84e2104c1f483d30222042405a94d7018602a40418537008a047c0fc81fd01b652e4415935b06de088c0598c3d136509c606180a9010614dc0158045021207e4088864b04960dac9ad836f081602bc05990a104e2405c8dc8d3d0a0603644ad42718a6209c41658ff10a06446a138cf310a063e920f5c9b300c6294206dc0db15ce053c4e740db82b605444d940c3810614dc015810903f20b8437292c12a5607dc1b5935b07964ae4204900a8153020c29b802b008a042408f81fd022202a49ad836f084a02bc49780c306d62b14205864b04922aecb1e8a091592010c2358ce68187416c7988ff1209617142df847b01fe219c25040a9810614dc015804503ee0dbc05780b3125e29dc0aa8aab048e3b34504408788620dba041c02b008a042408f81f903fa07dc114811107ee036c043808301820b84054824b047e091c5628a411412067c06185590cba1994218869306d22acc56483a504e224bca2182c126720a842ba833e8187067c291852b0a522b042f4855f1102227431387392c7a2b243ab874315762b34210851c815304240fc81f703fa00ac02280db010e020c06082e101522aaa060c65f258502a60fc8109008a036c0438111029e055405482db125e02bc0608369074a510c09e40a983f2042402280db010e04444d38085258202bc431944281072af496082db0636020a043c02b023e07e404391c303fa07e462b80db005604241e891b91f0243d427b847b0b524ddc24f408783ee04441de844d08f60b2c0f5836f28b60da41d2808701524ce42ba801f018600f22bac52d02f114c654982e715cd021e23d81eb06d20e9406d80871a2201b46f9408783fa036c23d81eb06d20e940438d1900da37ea043c0db09ee11ec1e8849f10ca21742fc881b250a0ecc2e8860f0b4a14c40aa814b05ea021ca32453186d20dbc01580450212047c0fe81f712b6101c1e585311a621314b1e832a8a63586c2ac84d98cea19bc24941eb81b600ac02281fd084a02bc88d913309ee0f4424e88650bf217442d3913529c2533c1b281eb1a2d11361de80db005604240fe844d084a3d747d28fbf09ee0f442d484b7a6ee128a226c369074a)) (q (ReplayFast.packedGroup 6 0x3732238c01900a201fc238453389ca13847fe452ba00a383403a91648a4740cc80180771b95132635b88c52391130e6cf80771e451306800903100ee3722238c051003201dc6e0444d889a325c03b8d54889b01bc03e8e38886f10dc037807d1b5510de6658077190902d6028801900fa02d2204c4610e9e48da203cb4517790ef60388e52877355c41c183f106b90dee1c89624835f0dec2244185835e061218bc6d3101a4bcc266820d062d0ed6847849b0716210a1d6c3cf296509e60108427282501460288ff904f2347c1d6854b023204448a181071d763d8c010808b2282035c21380a10f6e4a144518e00875b09e468f83ad003201c470043ad87d601447fc850f081e0e8c8a3437f879a11ec45184e118890df64988887234109e60288ff9022204648a08279227a00dc8db839b29b231ec02b8419070655c41f887d484f338040288ff90232450c0838f6308f6017c0888ebb06be0f84138854b2c2200641e684f3071a472c42e92ab105e1e5442683770b4a10142ad860f0bca452c1f986030e4a431c13c8c5684e30f8409a84df23750146028914084d75854988423f827e270a028c23f2286047c75d810f1ec609ac138854b025a11f402887c910d63e1489e831b87d20e5ca2d84ad081d09ae18d8018847f0c6c00c823f074a09aa153c3d1189508fe18d8019047e152c1f58e0106fa09e420782a71a3d0df662b823f0a960c6c00c83eb081e143417d86ed0822183c26e836b0a6e0da4212833f87a25514251423f847e347c25a831b003212540a4833f227a0fa4207964d0a390cfe8a0823f1a3e3804097847500ba0c6c00c835f1f0a09e44358c57228e0f44950883b22950cee2dc83ca86531434326431b80ea3802189c50d25b50b3e376933e854f143c0368ff884f301a48a342718a120fac974826b9a3e08fe0368e0084471b0c95786910bc107b65228a550e96295a0e8c3a71a6d062e0ca8ff6830b06ac00f415d8d021ae20abc22905160a6c1a981e113cd05460b882cb25d60bbc1169601102d03f61cb8d46818707f462b40b580ee323a042d4991e5609e46d64065831600140c2405389e245ec0e28d6c808b1f243f7957a805704440fe81f9023e04240158045010a014c37786f9016a030c0ab80fd2256440432583e908220e7c03240fd83ee03f40a8864b0c9249520a8c3eb1a6210441cb91fc81fb036c8fa80fd02a1055e0fb90c5213a03f632594ea818702d4022802b00a61be4377811103fa07e408f8109010a07dc06180fd1a6205742d482cb02ae42f4096847d01fe21cc7c290b282bb0424088811f03fa07e40158045010a014c37c8065008a00ac02986f9023e37d401880b503ee04440fe81f90212021437780c301fa34c4891847d025a057489281dd015105761c583ad2231055e06d81711ca204a41f0803103ce493403694e1074a35aa07ec15107d603f2061c64b0c7644ac72c90c524b605c409483e1018503f620884130716137407e815d02ae448c059911882bb42f405990b282af036c1d1924882a344ac92780db218903f669883a324a9036e165952902e24dcca1f40b5808a00ac02986f90dde04440fe81f9023e042404281f71eb23ed47a2864b1a623eb46d7817107ca04bc05a83ed07d23ecc0618f88816b104403683a5199d014e08881fd03f2047c084802b008a02140fb8053016a3ec43788fc70c9610442098d31071613747dc8fa708ea36d406d806d076a33541cf8f8e816b07f408f81090056011408881f9010a07dc02980b502a2055c0b8815d01fa395409483e10062079c0e8925683cf16aca0641d180da533c6b740fd82e20b2c378847b03ce03f43e787cb0f3220ccad881ed03e6074410485a508220e2c11183770ab6181c9348d3124c1079e094822282bb02d40f3815d0252395437882239cba0e5473541e7859611cc23d91f914e654aca75864b0c760904125925924ae0cdc72a8217147505760ab8171059603f43e787992b6207b40f982090b4a05748fc924b24ae29cc31d8609098e104a0aec6f103a2057493095a723fd0746325863b24d1057669894eb240d055e0fb90c121921bc41ca90d482a301140fe811f021200ac08881f9010a07dc02980b5059612d4096952908fa1f3c3e4879910d6055c0a8815d18a2428a0aec4eb2a521f2443587cf0f3211f409682cb02e256c40f681f304120ee42d285ad0b5e51fc26186ab086e1c5c0ae949b24ad057637886f7062e23244348c812b4e318a0a8d5290f9221ac3e7879908fa04b416581f7261a42e4919924502e213940a881f30e2e0ee426141579f0a48cc7c283dd0de213942618717248a054632590b902e256c40f681f3248608242d28608816b3d7c89386f12276192c6988411082644bc1c584dd223a53ac88280b387ba21b2029c3d307d60fa40598f5f220a449c838912f1bf61bc4272812d2276014c85b87ab10de02d2029c64b02a2000c009812d1842307c10480b510d621cc3e487dd0fb24d4c03682e905d634640ae818301a206fc42b805282a34f943e4886b016b542488e40b387d20fac1f680b3002605c47a490d31bca428c8e290c881670fac05a80db016604a472e40db9f7204bc6da40b587d20fb41e980b51f1e3f146da80c38b561a9a05ac3eb07da0b2c059924b2192498472e934126e64e8a059c2cb07d2) (q (ReplayFast.packedGroup 6 0xc661d383178a420da2100c14104022edc088835685570714634825d181908060a08b5300ee2dda0a0c0411856050461d8b9d0402087e08c8c30840312345ce86f92292221c9568107178a564c60b4141828230aa089c113185608040a0c14100a108060898c2b091a16f410086730cca0b9410f8c310e261be4230421f985604645ce411384021ce4020860f0ce6199412c8113173a12340a485bd0c9e0aac172831702320444389821f08c219f437c876d0efe1e0c0b281611772099c4fe89f913ea243c4b5846b0631118610f84610a0a285a22fc26713f50c5e18b825d18290c5e24683cf173a169c18b82e50b7a19cc33281190e26087c11d87fd25fe4da42e68c0f0a6e544218bc20d04ba3012155c14100ee2e520a0c1171739044e31e8113028219cc33281170032087c08c8712828331940898beb066600640908beb0cca0a1433c829318ce04745db80eb0866035421389148227010431e864f18d6080433282850cf20a4c0a08019055616443bf877d18ca2834508845f08d2283c0898912855712ec00c804118da1ce430786650cf2096c12c82fd13e227fc46e8a150da20aac6238bbf115e22c404d885b0dfa12541e8831714321dac508927b0866283a18bd2f3101a0c5c26691c904764efc3fd44bb80320bf400c8305142d0506020863d0c9e31ac10084bb028211863bf8771142d0506100863d18d6010432784bb05ca1ce43398665051e0a4c12d82590a0a27c44ff8a17142a1ddc38987610d0a311c50884950962286445788b9257a283c979887908c2529c28384b512de052408781408a0b0b9439c828f050a096c12c876d0ef21e0c1a98a2f141227ec5168a27188e22bc0b092f3294e25c225dc2e50e720a3c142825b04b21be437a867d0eda1dfc3c18353029214142c384bb05d6282c5018a071402119c0b0831912d912ee4fa89f913e6119c25d45058292096c12c868f13ee27d44fc850508d60594487468f82920bac5028a03140e14140b2846b122119f612d825913e20bac4ff463d840218f4634421f84b609649a3825b04b20ba417689ee840301043398291051e0a1439886510b7a12346368c2b18de087c60d820d0d06303410083550cfa0062341c0410c1e0a44147820d0e3a087c4f692ad0bba1fec4f58741047519f619a89e08ce30e5c1b545fd8232044409d45218cca19e408c84328227044c97c433f8ab24d6a020c041067e16f4317848d18d10cfe2fe86650cf20cfc2908c6b07da0e9432c8369175201cc219811117f5148619f85fd0082183c29083ed0cb219dc332867926b60e942ac819706d2016c05784328cb34ba41d296348a430d5c2908077079e0de45cd83d506f22e6c1af811917460444083813b16f214dc23d8941170d148608c837918b6319c1af83d1173e0f84088810702762f2c29b847b1282306a1abcb9d17d601cc5cf433f808219cc332828f050a0a4c32c833f0c7631ac29081210232043c3868357173a2fac09e824118de2e7c00c83370dde07aa290c6650cee07dc2ac86730e1631c409d81f90222092c5ce8beb0a4231bc00c84fd2bd504ee332867902750cfe32c85fd0082183c2f6865507da0cfa333c35f07c24fea19fcc370cee1994974935b074a137429b855906d207fc21284ad184e30c4377833e8cb317f41bc86390c6e30dc6148c2b06be0f545ce83cf023230c40838117178a309c23d9469182d17f62fe86390c6e1964333866b964e30aa333c65900de01f45cf465996ca2d8403b8b4e8caf4aa4a8345fd850a0a4402085fd045207a432b95110cb2199c33580790ce21234114828f050a09641aa82070c5e31bc5f58c0d0032044419a8bb704ce27c2338c28505220a3c1498671022e2ff2338c62f022e2faa335c48d16ca18bc5b74667808217f41428291045207a432b828f05262db4a88804100f208a45fb8667022e314a333c5bd05ca081a32cd1cf05220a3c142829316d9195e1428291051e0a4c5b68229050a0a3c2ed86650cee15640ff83550ce61c34149806f00f2195c021823518fe314c63c86ef256e24da32bc229050a0a3c14881e90bb6199433b855903fe0d54339870d0526195c5fe8c0317c61bbc19a8a168caf08a42ed811117520a443328679052616f433386548bfb19941488679052617f432b865918562e340368bdd0222199e9898119007a10cca2d46598bfa010431d8c688caf2d9431d8b608bfb01041428291051e0a4c5b68071174d010631a862b0c6601042fe8605185517f63028b6500f217f45f54605973a17f6088811928024ed2020c0410bd7076412e40418c6218cc31586350c1e50c402085eb18de01dc5d845eb98d619cc33285eb17022e7c5ce81190e162e8c3768117051e0a1412c8355172a0cd453e826702222dda2f5c073276a2faa020cc6b0bda2e346148c2b00ba0f6c5ce83cf023230c437680410b52305a2f3c38d080901061af85cf110e53a43ca8c3308f601045e245b987324eb42dc836906d610649c945e5806a015a299d0030a6640022e3c5890b0e4a4a2e2c5d52c2d16be1f584108b5b0a540f1459b8cd610ca2cbce0900e2349a2c1c18503c51416a1d88770a0d12ee283887911721ada18cc6cf09760c6428244c980ee3912230c4610e8a13222bfcdc71c0e01fc71b452b8a56157e2af807300ee40d22afce3d00fe) (ReplayFast.packedGroup 6 0x53ac635871318ce2edc29b8559183600646068b6507a200841cc86f904ce53f40238a8281c719dc3328679173a12342de80e3022e04640fb8111020e044c09d8559073210cc1b44113891a0f3c60c8b9b18be31045e383db0cad038e0fb8371091a16f45ce86770cca0a4414993130232044401e813b06321562024c04916c2038c3354049986a01242f58c06820b0a3c10e40f5a9d63d1a071c049180e539461a404980920de40718c3b18520f7c024804104b6097c5c6803101ea0e94208956307d630cc60b817103ce049409a8105178903d6614835f01c630ec6158b9d091a046408385fd18622f1429b837c81c701240bd8041291a30ac5ce848d0b7a4ed2024cc35009207bc61540bd8e7a2d2c57d4049986a010402494db185101260248041017a16bc61940bd852619e41b88449185e2d841c8835f009230d4011829102f60a140f08b4d049e096c12c8edb14fe0f7421d8831106a23ac5568a1b10de07040e3817d02fe4b8c580854d186e038c61884df08ea2f041e884bf0db60c4407a80bd0da60a0c40782d681c70dc40208291050a3892024c3a31869010602080e30092044c3248ba7042e3072020c0490492092c120811302860104324866d0c96190c01f833f02f607d41d283690cca19cc38682850d8a314c0e584cc8227044c07180490ce6199412d8259173e07f46358241049607e400c8c1b042e31a43238c6f0e1a1bbc5288a3905ce29020a1c0490cee19941488293262600f40fb81430c920e5c1b586430ab1050e02481f7022630340718113173e2d9402481f90032306c9d181710fe21f7c0368beb022217f45db85372b35038e02080e318da044e02481f7091a16f45ce86770cca17f408885590b0e0c5a071c0410092192463e40498092305c5c680e3186e010461d814316c200a41f3811300da2f740888bb5004207a432281ed03fe041c08c8c27178a3154618808b002e0f44af041e98092050c5b08b8d00da2f740718c37008230ec2f681e9110e548410f41e981c6010432680490bda050c5b08b8d00da2f7460b82010226183c61b8c3b0b4e07a4956885527c24bec6038c332a22161c8ee41ed8cee19941488293262600f42ac8670828701041008041009230ec07181e90226183c61a86450bda0ea461b85a7050a0a4c12e8369180e050c44a92fb1866016cb0892f882871fbc9f08c1681c70124089863f1869012602480410cda15cc2bd836a8093044c148828f050a0a4c07180490c8a050a024c0e30082044c024832505220a3c14282930c7e050a024c0e30226010402481ed174e18fc148828f044a080417e8ba9176219cc332828f050a0d543868469172907b602080e3055601240718291051e0104112811300de2dac31f81ed05fb045caf64049851e038c1488285052601240a1cba700de2db2024c14300910aae107806f16e507b65b78b750ce61994147828516c60d5438684688287044c147867300821cc40f48291044a0a14100806f16e62dd40398b5723ba2da438c89ed046a294c17e83548093044c147867300821cc40f48291044a0a145d68b4f00920d6c1008bb102861c648ee8ba4828727b4021891a80932d3c5d88041022618fc14786730e6207a414882250cee3d1c1f48381040216ec0248a73098a54e2024c1ed0286012448d89170e9624620a1c9ed13c21d2c4f240e382860d2c25d81130c7e01040718bad00e64ed460040e380820804089863f0c8a5204148828f044a183c0718ba917622e045cd8b870b4e0f7c38e92ad0fde4d6c44388950a6e1614a90938b25f60ecc5d18ba50a121182071c3e7022618fc03980e3276a2f52071c1e902260ea402082010c7e1914148828f044a183c28285370b0a0aac2d380e317ae1c7495687ef110e225428385f081c7038c02d42ab80b6038c155450786d2016c1d9929107a2141c071c0e3062d141e6018bf3095a1182282c3a90cca0a14363859e897707a4148828f00820894089867304b231f45d384f1041e0cfc320873118fe307434182350bb629240bf8a32867f19dc332833e8697050c08981e9051e0a141a583a90c8a0d6c0b2805a8697044c25d8ba700820a3c08982850696190408b835a869719341a5807317ed12ee33b8665051e0a141aa8641067d050e089948103d20104a8885db03fe050c1d284ba899b19cc332825b04b228cc51d82eb0d5e29420a1c28f0ce6199414286450b0a1cc41aa870d0285072e12d82590a0a0ab40e58a39148229b453482e70d0a13320e5c2ad04b609642838a67147e28dc0d082e90d16072a283c25b04b21d4463982fb05d228c2282c9df13d231cc4f544cd8342072a1abc7eb117643420a1c17b05220a3c1128bc304b609641ab84cd14a628cc51d8a4f05d6050a266c23513be31cc4f4435793d608d45284201978630ecb038b8c83d3044c142829106ae07a41d283570082044c1008285052207a4a4084bb986a31f45d38c61041e01cc5fb8111020e47745dd8bcf0c1631da1abc1130b1253941ab4469866a1bbc52844618e761cfc52f435785220a149ad81e085570a44147828505262ea40398bfc8227010408982ab0b1216541b542ab85220a14327820303c508062be866c82270104089848d0b7a193c0f7c48d0b7a18120a0c35f03dd044e0a0811304020aac5b24201828231a410083570136)))) (q (q (ReplayFast.packedGroup 6 0x6542c98244855f2b641188a57046a287c0d682290292251415782f983162ac4191821c83170c2419e82e505ce0ba4542818b1639040e17c81028c7b08c418583408bd30b942f44629a5762bf2181c303031517a60b08ad905ce0bb455882df16390d4e1168050855b0afc1238352840310cc20c8b0682ff137420a815b1632100c3ae8239065e0494100863d0fce17a450f82ad24ea209c3de817f128a05ac02d804319c917a61008b111632100c3ae82390c8649d441387bd0c52170c2f48b1c8c870b1c26e832f054a0abc54289450d2e1b1c8a6878a8c7b1d74412827d24ea0b9415182a5055a2a1450f86058d2e065413a420189ba0cbc100812509ba10540ad8b1908060cbc0b5903482ff2c4426e84151632100c3ae82390c52170c58e85e902fe287a2f4c4dd1632100c3ae82390b020c045898a850bd2295c0708605156105fe156914d060a2a1400c817f05ce0724313cab101c2295a302c2e70bfb0c142f545e98bd2531c40386268bd72c645878415080600622d7c7550eb608d458e8b1b25be287a2cfd2f728dd06e630181b90c11012e01780d7009516567e68fe3200e3a2c33382588b23022ca5f457b88f6551424f456796662cd43a88ae28ab314dc9ad45218d661ac41c042f38c920bca283cb3916761d445744177a73a15440bb836f0a0b4dec5f3414585160a1c0a244cda32e4572261c4810a162d7c25944bb84ce00948d08527014912a623a86ed27a90d6e61f9370850750dc993422b815a522a0e4c19f04560722061c5b10c5e088a047c28319ee023c00c80c3050633dc0e8808f003212a48468111020e3a848ca8f3c850713c40fe91c1210e0d7c62b8dd7011e0064254908d181630244a183a70a6e0a0c08384a51e7a0df484a428389760062061c07b1f9d023e0e880c3050633dc0478fce8507030c0158c0b26120e9414184f0818712a4846835b00563a8421380c319ee07f40838dd718ae3cf41e8847b0116126c42e92852c22228c2a5435b89be0d6a061c0c3095242340158ea1084e0f440838f3d08f609e43dd8861093651341adc4f506b512fe1ca82fa84f3022c13c44a98952375c0a4810f1e7a04a425f801900563a840478cf703fa4c2462b9065210e16a41f081d106be130c1d893a70f9258344358f850a95130ea3c960d0a9512fe6eb8119097701d47e744a982323f3a234c07b1b81074623480191c3207f462b84a9237a07dc84581d106d643bc29b93a3267646820e8c46900320d540e891b8895346e4234801906aa34dc6278c4d095240440e884a4895311a49378018894b18d40ee8345039511a62348d371c320e949ad94cf06d209ac8cc803106be01748de8c4f005607dc76990ef211600940b893a30fe21e4c0458f7b2372041c14144699c3211a48de94e3237111a601483e703ee07f48458c5721de05c49d181e7255a221c03690110232041c8da8f7b2a4204d41adc2fb072a152a1aac0711c310d2e0d681e0867f03c41b7432589161c8496c84d685fb0fac24483ca85b73b6c9e383ba84b30964798403b8076159c1c242d78c5e182212ec3cd2406101212cc25d1e46096478f82d7197e539417e42d784b22b8478f425b883610ca12cc2d71e66096c16b8f3329ba096216bc2d705b50c6623a83d127621bb42718317a82e223216bc2d7062e3ca480e8f27071605ec1b4836b0d3e0c641e88f2d2c1a4c2c21484ad02423cbc736827b1e56111420a8f2504ce10ec54384670b0a2a2a18cc2d707160dac29b83171e5258ec79a825d1e464a4444392ad0e3a3c8217ec07d1e510b5e16b82db85b632fa16bc2fd1e6a0b5c18bc25d09850bf66cf85a7128614dc17e8f2706be0974791805d041e01dc79483171e5a0f4494888870f4e20bc42a953129a242dc87688b508e63cbc09284350e2e560218bc9430a9e0e9c1b48f2702f65834985842902423cbc736827b1e5611147538f2485fb097479182db197e407479480771b3d0b6e12e8f2300de367a16bd4e31e51097612e8cbf1e6207740fb8f1f074e0da41b5805b084a07e4790853701a202bc79281711cda099cacd80250fc10aae05f80ea852716a49b4425d84ba096612c8f28851f12b425484b12665097679883a304b90a0ea67864903ba592c447425d9e621924015836904ba105212fc42d094909760fc84ad0245096e0348cbe84b301c46cf424f8d160bb4136421f8d2a350a0c2c18500b1040e08182da819f033c4ac420192ca254c348878a83df106486641ed8df245220f4c06f19cd072e0e5803500664dd20e5c05500ae074c46c40e389d2038a0e3c351261d070603085ab07be21120bec5a707ce2112089c03d0091038e1c895d4808f1c949a2403d81c6199433c9313008e044c0fe802b03ee05f401e84ad086500f60208291052610541d2803c82fb19dc332836f06d20e8c2ac41138ce6199412d8259022607f408b811903ee0444635801918ce1c4c6068bb71836041c37c82671796050e1658a768277099c4924113808e316c1af8b9f03ee07f41f08c0d18d6306c0b881f90b520064089810f0212319c5db813b07a21be401282670a6e5772089cb9f17d60a3c149825b04b22f2c09e81292b8a0b2c6338983023e099c5db4047808e0de402094eb16ca2e7c0368bea808f0de402086770ce6199412c81fd022e04640fb81110bfa) (ReplayFast.packedGroup 6 0x1d470540a38146029c572845315bd029e233845915b9028e56a8ad108aa2b3a001c0a70006028a0dac1b50376007a184d36b1a7e1cca181c35f08ea4e520ccc48103310c069ad80b110c506f601a81bc85ff0fa41cb83832c1e0e0217cd23322da1884905428b85164cf2171d04301a63c0216fd46d19dd0afe15f82ad032e16b216bd2f725cd0b3e03b8c90858f11d413942b59ece0b2c86d41cda126462a0d0c2b503420d5c0e642c599be01d464642bd856638fc0378d5a856701dc03e8c9c82ab0554702820d1be10556107821721b502ee0aa804308a202ec15942bb80f6374215cc3d109510a4e1e88292838f18e40e341c186be070215bc03707710ac61e882ce81fb0e9407e424f8e92093a157c3dd2a910a961f58312854707448a0403b87e200ea140c3d12bc50036aae86c080030004006427d87e255d213ac3e32a3109ce030953e84df4ab4ac9426d8d5a4dba129c1fd2381093e3078af6848b0f44ae7423d87a24da211ac02325ad08ae09a825884030c7419041fb864e0b8a0f1c1b10ae10726351827a835b004c0c14151859605c40a882350462060c0f887da8357122c19d41a9806e00cc22441a5a032482c272920c833312241b5919d06d1065642590aa83272b8c1188a5c8317198cadc418188f6472a0aec5b107da0b5a059c4eb016505660dc92b10c05054e266836a822b15b42b7852f0e5a0fcc304410387a20da41b584250a6e551425040eb87324eb2070d2f729490376057927681930334ad240b1ac7e4de2056c5df26fd024658d8ad9056203845428091116e1fa405880c905ca453458e82e9156202b4981950b0456197c50f817b03924fac52b40c981c22a14058914d163603845428ad9161e1d6c3c482ff05f502c60588a1f161e2b644a28159163611ac0708a85012222ec3cf88b90f3a1d6c158823506820a0496840b181c22a140ca80e1150a0ae45878ad9128a056458d846b012222ec3cf88b90f3a1d6c15880b105ca09cc13a94bd0d462c743c48afd092e102408a904681630cf413e927d061608a406e8a57007e0d2a048cad9161e1d6c1588091128a11ac35f409195b20ac4587875b23a22bf415d85d30162024450f94c51622064c05f80c905621afa048cad905621d6c8e88afd0162066458886810d76115458382c5018a024407540e196362b64587875b188e2b645878b1b0562038445d879f0eb6056ca12833d137a0c240818ab081c31d6c15882e505da0b9c58e8ab101c20b7c52b89bd02a6057445d879f0c7905fe25892be82bb52dc8e89453128a2bf422a80af09621a6c10040c988aa03b45838057006e43ea04ec3d9075902460488ad9013a2c640648b1b02ba2c3c20a875d080605fc58e878b031617b45d585eb03f62c442e1922e82ff027458c8ad90122032458d815d161e17f41808a850bd226f4963817e82bb0b1c0ae87390ea64a7458e415d8292057458e818b04fa20944018181057a2a14314868905f1062e16382e505da181454241818b1a2c442e186870b022c4c442881f298e14f452b817b035a08f40c0827d05ca0bb4a518a848303170c41388230f7a216c31285e32a062ac417486fa82bb0c048d28773150a25142f687c517560aa411e85811622062c52b8b13104a2214a6340c9813a2c640488ad902920ac43ac80c90606062c54288250d0a52ba064cad916321d6415886b502922c743c3867f0bda08f452b94b10c790276048811315b20524124809d161e060458d82b10eb617b43c48303150a062c41288b302ba52dc4a282490192065c1b5418b8c7a062c31340c9858a1d6c158824503c6079452b829b053a0a540d5863d184a388441280c911662c1c22a94528303164ca17409d95b2027415282b1150a060458d409d81222b640a4809d150a0ae40ca8303163a060458d81a515fa0be43a882b711761e7c0c5834115620c3408189bc834b1a8c17f827483031df4452409d81222b640a48249013a2c7417681810e721df458d8b4904f906062f6875129822c6a04ec7770bba0c14257871081232b6411a82310472287c52b8b190546093c39c83350b5e2c3c04882b9058a0b1c542894516361d443428b1d0bba027440088b1034a1c442558180834b2b6411a8a1f0462295c11c8b190546093c04882c716361d441828b1c830355ac57e409d813a2bf4255960881232b6411c8b19046a287c1188a570546093c19a81ad0452024445888010302078c0bd8197032a2c44542868d04d9060639c859316361d4458e85dd060a0464388409195b208e458c8235143e08c452b82a3049e16bc5878331066a1ce411482af0b2616242be8b1b16261d4458e80e1156202441818a848123094c58886810d7a177429286a511e223cc3218afd0956433c36680f10136020c13786510ffe20142f18881101a1e8443888930aba0b54048847f0a7e06a40d2843903021e6c20b46438d0255ac17cc16712890abe56c8239163208d450f823114ae0a8c12785af161e1ce411494c116361d4458e85dd0caa1454b0442a38546190a127c2af104a22cc4018ad90462295c11a8a1f035a08e458c82292c5205740d681e3032a093c542415d8b26162458d815d1621093e6238b1b25be164c58e81e302f6093a157cad90462295c11a8a1f035a08e458c822902920abc16282f90c870a941588a851636)) (q (ReplayFast.packedGroup 6 0x3e02095c47b0ab9049e0fe8f18808b15e40c14005859616a442488470fde01140f881f30256049c0d180050432098c40a465f83fa07dc8604657a2fa080c83d40478356011a323c797078251d2321c1ab06a218e4023463d89f6006a0d6c02504ce06b413393068c531a841b74627840a048a312c0691d8d1816045805f02e20b2c3c987cb118517f6270916e8bd713cc2708e468bd31be4ab2823c83570fcc0d545dd8df20bea14fc29f053204f498e42d985b21b9a2e9c0d31b2103e63e487ef01f1172e2d8870685b30b64103433784ee17b419b80508b8701a473245ad9bf2383438e8e648b2b0bec2c0c0252ba515be44d92fa898316a41ab449b811e01420ddc02503750db6009959a86af1be41b4836b084a14dc9bb824486770fcc83f931a86734e4c192c36f010e4c02140c267084e0354001427786660ce20fac05f280906761d381dd0aa20db40ce81f504ed0626a1b849281ef11944448292816f51c4ad4401b8676114426083db0036338c0fe9029079e07dc0fc8fd11fce403405b8e8f0afa409a05bc11f0212408c32b82588037130402e845106760d7c01881f703fa07e42d680b70036047c0878259031203dc2788171202e0b2cafe8e9881ef130422881f703f20cec0fe85ad016e006c08f810f04b206241e7803106be0f6c02e8b9d03ba223c1d389430af64a4c02d803306d214dc13d90fb0556037421484b1095a0a3414392f705924e4c960828101ee0b2ca34857d061e11f43778e97064a3a7a07bc171079e0d7c74681d1011600941c685cb11be03dc9dc42819f9e3f54165838d014629bc1768aae83133f947448fcb1fd6022c1c691451fde3fc45ec8b9d074e1654a208ff480370f3c0fc81f707b60a0424d8581003613c480b86f903120e2c1b58e99060714dc25741898df2157c2d483cf00620f6c02e8e99095e14dc1b7905d17ea10940c490412abe13cc181846520be128c829860f0e4a0d5c42e401b8b0216a41ed8281093657dc0fc81f700622e740ee888f074e250c2a7854300360074019836900b614dc21285c30ade05c42be8be5055603c406e828705ba21fc09281e72502406c1048635049915be1e78fcf0df217442b7888c8b8716a41e78e8d0df2174444692ab2846128a2c0c3db0502126c1e781f903ee3f947448fcb0df2099c7f881dd074e0da402d842501a2000c3df87bb0bf22184b02449b83f207dc8098fed1fae3a542be904a850307e41af810901520a0482540a983ba0e9c05440b78676130422881f703fa07e42d68c571fe63f7405b811f093502de22881fd03ee3f747f981f918ae0cec26085ad016e126e74d857d20b50d5e956882f275e523c1bb40b788a207f482683571fe607e462b833b098207dc2d6835f07b601740848259016e410c2c0847b0382568c1c684f320c2211c42e840507e6127c24d860f0de21094831836f06d21c941d381590b4a43a22d6c03106be017466d8cdd19de33840b885ad19d2047c0878ca52bfe09622d6c3cf0b522d545ac835f07b6017437c95070abe09640848ca5095e14dc29d853906de0dac212838b19ce13cca0c84a308f211dc432885d10d205d63cc882f110605d41bb456fa556128c2798fd4895f16a4257455fa7464cec8a444c188a20cec6e18c8706be0f540fe8dcf079e07dc0fc8dbb1b7a37042b784c11b92047c08785ac898316a4a8386f904b21744084888b1b061f7cafc445186760fdc2d785c30abe1304090845108e116561d3894306d214dc21284ba88a301dc7ff838d021e09648a29003024200c41af8fe30bba047c745900708a257a401295d32011130603b83f70982174c10281ff023a04342ca45d380ee174c2eec5bd040e2b8480245d380ee401c03490048abf0cec2d785c30bba0fdc6df85d30abe075a2eecdbf0ba6373c31083cf07aa0d7c1fb84c10bba04346de82590ade11ec4a045dd8ba60fdc6df82070abf2b842af45d39b7e0fdc034855e8b873fec03b8dc28b5f321c03b8cde8b5b360c6e08dbd297236ec2d481710ade07cc2c9d4ed2bf116066e79043077e41522bec26703ba0e9c4a1805b06d214dc06884252bf21c54001457b885a153c1b7418984ce00940b8835f1092211c3ee86db031220bc0c1847908ee14ec2bcc89706ed0efe1c69144830f11f4b114017802e0efcae481868adf14dc4a18dcc8abb188429fc6f9020514f629b89428a5f11ec95480131195149637282e0895311d4270849e88d30e2caf34465879a57921c7c0250697099c0a8433b88ca01c403e834b005e0d7c6df81f703f236ec6de802300c205c419d8dc9023e043c6c18259297257ea19dc07100fa36fc0fb8dbb1b7a16a40fc833b079e0f541c7835f2a0e1be412c81091b06099c2348403095214dc257d4fb2bf112a61b784251b8e125e25180d708ff2184235c7bb000511a61aa84f31b8d1196038807d1b7e11560fe8dce838316ac23d82cb01fe0702228d00704063f3221cc7090985105e086825888131ac4ab343b989023b3a1d6d37328650d5e1e683cf20990d5637c83cf0b9e4cb4aa141898b5205c497f87dd0fde1744b018188869701c46e14341821209620d8c1b10af24ac219ed39f06d50cee038846886630d5469b43278d3e4d72190d4f329024d6c43187d525924762189c3d108c90c2e37c857a8377099ca7a959a814f) (q (ReplayFast.packedGroup 6 0xe9c25243278d660c9a025c3910095030e06182ce853b0a7443144418c72553a204c3d50dad025e244809682af0a5c0ab430b87a20c2a04ec61301390d96167860c822b0a5408a404b8042012a0c2c035030909ae1b2826a82fb01740be41e787ce079a14ec1192ca1051e14e81468533059c02d41478532087420440c7818e051a04bc097088113be330866f0e1d101e00d901e859f080c16740918122101c3a39484880f2c3c586873b16150806100834a871308acac78dc4839f14cc277950c831f0fc401b838900b215140c780cf039d093e203824e8133026400f44ed8dc252b4960446194c211845314407880e0ba2228c5070e8e2cdc3a08ae487131acc1c442ed8cd64ef43c342e985d214c455d42e985d20bb41758aa685d329c41748a78869706e410e8608849f00642a5878f00a20bec31184ed0acd02f639e80bd15ea093c3a68af8859f0814167869b08a200640fe834b0d4e324c08886ba88a30814167801903fa1a6c1a586c102221afc01486b700de1aac9548f6686970b3c34d81fd020e1b02167c34b0d3611440fe8751059e3482246c07d0e590d2e32395e90b7a12342d883f127a2120c1a5862b0e8a41bc2a085ca8697191c090864703fa16c462c869b0ea601dc05a811f06951d4e34d875103fa34aa3a8c64703fa01f403d8071023236fa323c7510c8e1a6c644807703fa33d23a8c1fd0c8e01f40388dd48e93006c03a8c908c8f0814323474587e216c431585632c65191e32381fd0d361d2405a82c502221d143a7cd27198a349468486f719551d2632381fd0d36041c162474580ee0d2a2d7cd2719563314646837f1a510b16162807f0b5d1cfe37094ad05b9191e0fe873f0c8d1b2e2f684f909fe45b2323c69b00e201f403d80b51b4a38246df805f02221b2c3a18deb01164b3c95487cf0f96191c000c7e30f7600023a1c05104ce362239fc1fd00e201f403d81071b7d12a61e684a88e6320fc94a41018202002c035472d80e2380a384c07b00351bf6a1886fc8d371a6c1bc870907e20e6c29081528e1316c49cc81fd286200dca6c839b0836151401d87088d3707f434d84510e5a389c8a78073203d1cb6228869b003607f4385807f1c051c2e03a801a8e0f01849fc469b82321a6c1bc87068d37045c0888119020e1144385909900323e1c8f08ee121fa477c133808b004a109c34d470b822e044408c810703fa114438580770e2b38547148e2b1b52363437b8dee8e17454c0288f651d7a436437b91508e134b24223950f23b10dfe045837e8e0f31eca6c839b006e15142a383f10a420c9c99a80f08dfb0e6c9cb930500764a5a37bc08b0ded1b5e1eb83db1c591b0635d86cf1c09189610582f185960bc225ccfe900e6436a228c62508a207f4295434784361c9c1a384b885e30bc4aa388128d5f11d412e462584061892355d0db00c21b5a353c6ab1961189631281fd022e02d4088835f020e1b0435f805d00621abc35b86a70c8e10dc36b46c18c4a07f40838117016a0444360835f00ba00c403880771a12331467a864719551bee1768b168c4b07f431246f7a7860602369c27b0d46154c1b7462588a218947068111022e041c36946d59bbe37d41c78dae8c4b045c083845106be017401886d500a2189436ec4f11ede191c87146258222189236bd0771d7e3d9c32390da8dab044408b810708a201dc36880188da713c46d98df91b2e0e3c70f46bf8d7e0062368c4f11dea44441c78f988d8b443485391611de20e3c7ca42098412554426a4451840607f422846979b5e386c6fa86c31b25114603486c50d2e0dc4368845100fe01ec64646d18d2e381403486c50d2e1b3e6e2807919251b1608881070d891b2e641807d1b111b1603486970d811aae67d80250d551b0e03086468d830d7c08b80b502321afc1a58c8d1baa37ac6c48e091b4a00bc0118bd0869701f41a58c89004a320a35fcddb1b1e009435f434b80fa10dc6448c830696322a35fcddb1c0a37c46d5834b1b1d1a9603f801a8d2f080c0fe86968c8f00940b882cb0c0a022c32346978d4a0dc403a801b020e01dc1b880750036045c028862b022201c4018835f0b6201a46558cf51a12331408c869722ba0094302847d1a511af60128bd08d4b08140fe86a500d21aee35d806f00e6339235dcd2300da3ff235ccebf00e63a42352c1fd00d21abc083835f0c5600c4034811902221a9c00c85b1004a1a9434b915c8d6f436c0378d0e8d6b11348b046afa0ee01bc67d46a58d5601bc8b190db0d4a3d9a355c2671a46343c0a88cca8d4f3afc0378cb08d4b11f430246a1a2163b6c687422b825e08aa34ec073205d069627581a48d2f15341b7841b0d2d1a6e05293cf259d1a5e2a68bf128b20dba34ad28d23b51a4e658806d1d210256395871f0a39024e04a809309251a46303880b04391a3ea0483ca8d1b4f3c991468ba3a60142343c6871ab11a2621d8a228d0f473c8b24685852a4ac440546838a22011a316c6ef26bd172e31685ca8d031bc462b419d88f64e0200ec88f074e00740ce93868b6b16d47bc467f8b5653da33ec41f088919ce04580a48cdb0d1caa544a58c6a08a408981dd0d5a1292335c6ff0f0d199621685430a0915e647d934a84c712249c989428433589c58a41f3871a48fa0f8cd0519aa346404595f9160a4b3a0d1ce1f0cce) (ReplayFast.packedGroup 6 0x47e47748f8f220a1bdc8f8459b81fe093a204ccb91ace0354677438981ae3a6a127c009056602d600485e90bca17a400486a5016a1aac2f480090d4a17a40538009016a4ed435283cf0c420f5c088810703fe01dc1c485eb0a6e155c0cd819708122124202838b06d24d3c02b829900b603c42cc84330d9200d4019822d02ca19ac1708679049e5404150440983fe04441e7862110be4bfc204928f0b3637d4213827d1d5517ae08381ff071204441e7862107ae0dac1b7838b084a1014424885f25fe1c541af85eb077637d4a9d8dae8bd7391413e8e188b374bfc42f90ef04fa44622ccc65d0b35102697f83cf0c424a3c9ac8df487130f3c1eb84e709c216641c491b508123e822f4c0ff0169179608c86a48b33139c27091ec8abb354417d8d1d19b20d7cae2452386d60dbc212838b04b910261af951c816b002419e80b527690e2627384e1223102d600480b5067b01f416240b5823207fc053800907ae01dc03e844d016a041c21b8339abe6322a13ed54118ba17a20d8c5b904f9002600481b1206e01cc71f42f9806e107420c82b7003d06c600481b10d5648a20d8c2bd001300240d8893d1ab10bde346827885b3429c1338ef0836306c400480a71c7a044408381191dea3e6407f9219241e09c48f242c3a4163e4caf9910a84d747847c395f321f908fe1b4963f0679078e331964e81ff536463d930501fe09aa0d8c0090a55042e22c895e81ff065c37e404ba56206c42f24009814e042c004839906d21b04370811907320dac29b91ad009633ec6ae8d550c2a169c1e885cd110e4ab438e8d0e8097012c23a811700321be4081861500de3902025c06f1c71002608580a7009603fc08c9325071615441b7842501fe00240f18111020e08fa0f1d325071615441b7842501fe00240ff801903c63b6c418885f0d6a08be23a83d109be0b620f1c3dd06be07fc00c920b020e3e4cae2910a801307fc00c8d45045e354c23a83d109be1be424c885d105e4f1400481e281ff1544992838b05860bdc090801900f2043c203902f1fd2096476d85a9059611f407f883685ef0b0c17b8079080d0bde1b7842500f240bc81883d105b50b6637c849885870dbca6984251a8a354c672835f07ba10ec16180b32a5d0b0e6a98ce509d6146c6aa8b2508ea0f442ae404ba76a012a11fd1e123be3b847c383d104f24fb4a26422f82323552025c0a7045e01e42038fd3205e3b6c0e28831106e217c3d2804b1d22047c08e81092062006412c8409033908be08580a71a8a08fc08f822e847f146c6aa889107a2354c67284eb01d232c40d2944d11aa078c42e422f9aa633942758d4508760f7465895c12a5d078e41794e90b521a820f0c59903c6168a0efc1e10b41069606a95331aa5042e3158ae1276a0e9c1b4842506d6153c2a1853715c2029c2918615034a12541e884090a3608bc215810b07ca01cc81d8bef17d640e4203902f06724d5c21d871f03be1ba437c87850f16006498f82f70ed21b9a0efc47509322174429810907122f02085c369092a146c20494d31b8a38dc0ef8aff058600640858389047d0b0e37c833316522b7416180af129d08be11780730cc2101a0d2c1a525da17ac81841a5814e148c1d3836929a618541b58ae105b219bc28d82f923c240c4778843b034a04bc06a89c312961a760a292e685b3153c2a18e431b8a38dc5cf8ba11c4e38e46c781df1c8213ac9bd850507ba10a4ae083c7272636ac380871f05b119861f283d108ea0d7c0398fd31fd216a40b8820b119508be1e88ddb1b1e19840128865045e37c2291c3a706d2029ca69866f0a36148c2048b2503be1b5c21d869c83bf38dc21d8e2683a7074c0ef857505551b5e03984068a47146c291920a8cc34a1c6e245eb80e638e22aecb2111ea5122236cb03129a11b45954523a06247840d295b48813069426f902e814f102405391828813198403b8e5d0cc201f403b8c990cc2188403b85230232044408381170a9639446ca8db108f615741c5839b0812391c2f586d6825714a49bc40a78cc2029c0958e0b00e234a4315915522de0e342a0c11922f24614088811715c20e9c762854b20fa02dc1b486f904ce03c495f8a82825704ac08c80a68257029c330812b0d5601f46ba412b814e198409585408dc30e642b183f12c5e03aa095c107074e045c2a580771ca204ac6d846d7884e097235fc0f1064d1aae08b8ae1040d029e3308523014e400a1b6c36d2b6d148e330807f0a4518ae4a194310c55198691086610232458c81993490cdf2b840eb4661a442458c3309223242e1aac33746b7833a501c25046ab87a22b841d38107022242a41b48f972706045c77984250a96009404582670df21a9e052869ba7da1282330c66122c519be6ab806f1c7519ae38992bf2735198671d80732065191e63d862b84d65362306c5530bc11826011856e8be301d403d8c9e8acf08342b345cba70611f47ca456f84ce11f430282cb11861f3c00087ca8acf16ac283871c8a8301dc03e8c98858f375c70d82c71bd914ce2d582170ade4e8a298c1071e9d141e44d85f080d70f9c09a945d0f5e01aa276c4ed22ca1864915422d94ba08b451244ed8c46185c8c6448b95a61bec54043c5aa5613b215fc3c52c65098e2458262832b0e340ca4247848e0afa0d2c4b5034906761e8819c894b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b2405b82671505058637686ef1c3502e6579823114d500360b58119020e044408b800d0bda0bec03b8e591b72367472786f71bfd003608b8111020e04640b581cd001a38246d28d891c0e014437b8dea801b073413a8511022e03fc0888107023205ac25a800d059e080c0348221039e16fc369871501721a8409cc3fd09e608b205cc149166229740c98a910d52069c0b2816104a2255c4e580b905520c5409c422d9b5a386472681c11be500360e6811701fe04640b58275001a186c2698e53001a186c288811701fe04440838119079a4ed438a8243044208b47348dfb1b6a0b1c62b422d879a0a44279838d080a08b4424819710be4bfc291827d08f6369a148cdad1c3257cc6f942438a220cec2978047063a08741a7816504860a4442041cd822e03fc08881070af201440e6820300d2172e763915700ba0d7c01886dc839b15e413a8119001a45ec13a816b001a15e41ed851101fe044408385cb22e645647b88ec9071a06041a5885d0b3607322e5c27502d600342bc851101fe044408386b1039a455c8b88f6f1d8e0e342e581808d63045c2bc80510df209d40b5800d07b6044408386a50d5e03dc7a7834b1d511abe7b495f321b91a96200847b1edd1a866c986d51c35186e3108e628b9721742cdc82f0b3517061e681c08b7f186c732459b86ee43cc876457980ee05aa1a5c4f3084e11ec12e416b823205ac8b0834b059e041c101811722d204447b390770032436c15a95d11d7e1236045937325e10d2e08b811922c2459c7028019020e03fc7b3914f07c257cc86d416b891a05aa04cc383290602620b5c11902d648bc721921f020e03fc08b8f9f23d600641af83e12b8a445a0b5c11904ea003490c8117003204440838511023205ac71f8f9b1dee022c88982cb29264b3c91687cf07e61c9402387990402169445e416b801a045c00c80ff0222041c08c83d10df2166c0b5836f0a6e3e6423d8349084e15e425080ad10ca06ac2fc88752a810d268ef8e3707c20b0a0b5c0190df20f44288842501e24afc7cc847b01161284432885d0bf24a14b059323259e049488a816b114e0fcc392834907920d2a2cdcee11cee363c757858d87c257ca006c1170222144408c83a712860da434f859901e210cc95f867903960a5c14a8349001905aeaac816a8af31be458f8233047208dc52c8adb048628822b4c06922c907d637c835f08f607d43ca883110ba1ada297c57902c2011a13ac0ff04e90b1e2d5820d0a5e524a13ac5690012045c08c8111020e0b3c2de827500a20b1c32b917922fe3b0c7b595af21bd0b1e02880691d8e0b1c8ab83cd21c607047b742c7a2ea3dcc37b90e684eb0024167887d0ad2045c08c81110406041c03482751e0e470c03b86d484eb01a408881190406045c36981070b7e166c13a82c7210e3ddc87591990e3a45ac0c042c78a960f341af8077058d09d630d83cd0b8216348818275255223941338f3e8b83186c1e6835f0b8201842d581c11f4a0e343eb8fb68b83446c1c684270b8213cc12e847b1eb5170627086ae8b373b6430d83cd0b363ab473a858d255209d22cdc3cd06be3acc03085ab038239f42cd8e788b7f01a408b8203020e16fc8ea91350b821bdc7e045c1a1760e3c7d445bf8222041c7758f111e063a0c1df8d9a84eb16ac10682731196427c79f801304e9163623d84751f1515a60048117023204441018107059e00642b4916922c641dc86d8f671d7e0ad42e594768ad30024246c2cf022e006408c81110406041c034848d2432146e77a9111055e3e62246cef907af3e7488a838f215d0abe0459492839f51f42b4963f06dd029e70281351ecd00260538009025b04b4803916700ea383a096c11922ce45f40888107022e3b247b8917300a21bdc87240a78012029c1eb812d039e1234087801b00ea380c6d28e07071a02ca0e7c12d014e0f5c00481cf0a360abc246c0ff02950c4e0868050855f006c03a807b1c06381c162838d087638341d3836929a62bfa0a5c2c500f601c46df412d87ae0024053814b1ffa047c75f810f1ece11f409693a70f9221ac360915f01fe0abc8a7414b87ae00240538ffd22c213941e88e050d8201741f2812f01fe453c1af851b22be10eca8d814b235221ac2e085bf06250f5e00480a70d4212341eb80ff0b2d0f5e1e783d70232041c08b91531ed601441af847d28d2437a246c0a7001217b4350848d0b1a16be03881111c0e041c6c491951b49163607f84951a4a04440838cab084e16ba246c6a109c211d41e7858d022e014437c849f10ba20bc038848d1db6381a2c6c6a1092a045c0888051020e1d3c3508475022e014437c840109c20f3c24f885d105e21942fc8111092a044c35283a71286153c1b485370866166407885d10836072c0bf85a507960d2458683f505321c9c2c687868d4b455c8b891db1c1910061c584010205165e08c85968d431a84691915f023204448b081071d7e0f44a268f6710c21eec13c422fa6ee08ba350c11922c2045c08380ff00a23d9c8a7835f07ba571486d414b964a56cc9fa89570296272a337c0d90cd73ffc69280d31d810e1e35883868cc3082c7f9465d87ba20f476d462b806a09b22f5c26708fd166e1c687d6849f0e2c1aa40c7a8363c5a05ac0c702d500262cd80090d4a002405a824f276a01dc5708e628bd3) (ReplayFast.packedGroup 6 0x213c1da41f198ae07c465c43319ace0cc466695f31a2111ae1ec83cd1092217c2358cad198e060469b446b90924bfc423952319aa521c68c445b98ae3354682819f1a3111562a58d7519a257cc68a4243a7463452007c5a7042e05c4465800f25010006000824287133efc899819f09e1032e37180ca85c70b8c06c838886ab154c1aa40f79f4e44740cf90b8800307e403884550c2600041ec807b1b8236f407b8dc688ab000412e443597122dec5cc819f1709097603d845480030f6408381fd022207dc000861304ba0a441c991950552362a000c00118ad0ffe07885ba86ff3ad47af837f225d0ff627088ef0fad0f5eab68f5684c34f8499d826086ef55b40f642618c26169c1e683f70b9a07b413043759112064a07bc39301ed0b1e0838117058e3cfa1b2c08b09750d562d9868e869f11ac3f84349a552182219dd1032be6467a18bd4372a2906c618b83f1073214840d843178c6a0fcc1cc80eb0ac61484221843f0b72180c405872b24da4e4c2ce42bb8df208c20d8c635073222b40d840f981f23c5a121c113048607f40838111022e07dc15d8c5700e200066da8d991bf6379423d802101164b3c95482670f9e1f2c0008604857707dc08b8111020e01c415d4315a34657cc88342d3a0e657cc84a42c7a10e57cc83342bb84ba0aec6cd8d8b1b0e57cc1ea8d970412363215dd1951c9a465415d8e2907aa0a42161cdd72be6374a15dc2091c9109761e68d811b4e368c6d086f904ce12bc29b836f084a36b42798496848701c415d811300f6006c1048dcc842736dc1678db484130e641b5854306d203ac37081ab064d07ee23f824483e70e640b641cd89ba0d5a0cfc47b0b560184ae88799255220220cac2d30de61bac32d41838df205c40128267095221942fc87e30f32206c149818321120bd430e819f0426228207cc2cb281d032e37283ca801b045c00640b9887656ea006c0ff023202e41048051001a01040658069074e194407c810702222b841b58369016e153c2c285890b3203c402d829903961c4c0b2878903f61ca417483ff0a821384273916c81f301a47029161229e459c8b4805d00620f441f085a7020e3d9c0fa915e819702e41048051001a183c327916504ea041c08882030bb603e48a991510196456a07cc275039a42fc8bd80cb86d60e2c27984650a46212423d87ef1b4a14c49d18f3a817304641678209001a02e41d386310bda1c4406586cb02220dac1b4854f0b0a1624219805b0532106c0b285f508a1032e02883a7001a183c8b0915f22ce13d4083836b1ece14dc18540b9859e0824028800d0c1e02e4083811122ca09d4065917d22b245cc0f98f7106963b22065c2cf22ca06542888275079e090c704916d22a63dac018838d06be437c165946908e6032c4538435024a0dd407c8830848709d437c86a505521aba0cac2431c1e45f48ac9173230a0f340ca4243879e090c704916d22a606548bc42438df21a9415485fd046107be1cd80372ae207bca6c420981fe082403486aa8413046412180771c5e0034104864f0486044403b860f07aa041c10185db0d420dac1b781390716109412e847b1b65090e00c800d0412193c083811104061b42104c1190412003430782cf09a601dc0838111058e0b0c70a8e191c36369c1218d8a858f38c47258e551b6a090c6cc42c3820e0b0c717838d0552394a161c2911c890aa637c84f30461082608c820884fb022c135d1db27fa228a104c2cf24520064006860f059e134c0888209055238e2104c00d0c1e09ac13e80b9020e48641e886f90062017477a8f99084e11ec13881f50206128491085a50716217428887250f4e20bc1bb90ed0ab610d410483648553041c6d595f31be109ae083826a84fb041c1a4427587aa4242128c6ef0de245f2080c47d026a0402121c38d069508f637c8317047908b68288e1a83b3362c6cc8d812b8a361a0b0c7190acd02e632a82cf0ca5003605c82cf0c8e02e41018161017201a400682cf0232041c088811700a20764701915b22a63d9475e90d907b60f3423d808b255246ba0ecc1cd0b9638246d285c11bd507361af90831c223dcc8738ecb02d700c43614161801a15a405c400d8172080c08c81cd02d602e4167800d00d213b40b083d9020e044408b87150d420f34116838d08ca21243f785ad09e105860838111022e05820e6c07702d7073408c816a839b080c05c416b822e02e40b580690032041c088851b0d8905ae16781070222045c77c83d7003105866f38e231b3636dc1c78dfc817303fc0b080b9001a1ce40b581d9231505ae00681610172459c8ac9173071a045c0b583a7231502e608c800d04a2188c0b08739276a2b8408b824318ae1c440e6807701721bc472a425182c20034914873903b24ed20b0c00d0e724ed408c810703fe2b840b080510dde459430e86cb22f61a941184161a76a0464006873903fe1c44570824301fe041c30f84d304a2073405c807702c102e60068739166a14640b480bd0172131c300822084a3187c39c80190dde0cd41618af325de486427a8b3483b30e9c0ec424392ca4ea495a92af271d07660ec855110a2168c9d4821f16b908c61e78355265a0f0471a8404839b13e427f84c8834f04d499194470951064e1ea85e6821711b422d810a82d7420408c917d0e72315c38881110de2)) (q (ReplayFast.packedGroup 6 0x191c000407d81fe000202cc39b006e0fbc1c1843f262e0dac1b4869f0faa10cc0578058800301f415980010c4208a41fb8077058a046408b8c97191e041c24d86f9055210dc23d8400893701f40008077192903ae8fb833b1f1901ee075953900f5125e07884330b76106c1e544438c62002219ec22927690ace00082b3000208a422181190679110e1fb807d000211341fb82cf0002125c0008229040a110a24bc077193d110e19e80770222041c2214227844e333a221cc8f190632141578c8a80fb01f4000431f8c6a230214bc48107e60a7c28583b9105a18e43928443087e04f4382831e844f56bc68940ed844e0a5c076961e863f0c7c3c5447fa24e0b3c894446ba496449c7d890c118ae56bc78440f98b5203e21fcd06b2be63d0a161c2c31b410f1630b8fb522561654786414b998a4cbc68440718b02437a000c0710002165c0a54393a31a085c871407b81d60e64359836926861b82038c071000201ec1c98119003611ac1e283f888db345c3618cd2878b046400d81f90c6a047c074846d00ea07dc0878c8f192a320c6458c8908b632141c680b301aa0b2c1338c99123a0fcc1e2446d82321d22235c1190036047c0fb846a877b01740b893a3004a4f4a1c9cd49192e07e469c81f719fe344c1af8075006233a40838111199e1b0c659407b80e200040898393077a07dc08c81b1023e03a40fc845b08da359403a810f191e32246458c8300f6321413380d505962472236c1b1023233b222acccd01b6358a1dec113000201c41c983bd03ee1154235c1f900ea17c40878c8f1912118e6458c83265e321222ac11919e2336caef8455073233b222ac5a70c260f3c1b58c870a6e173444392ad274633721dec113000201c408f8393872606c46b64393872633a403a8c96872735c4083811703fa333c69c8c971ade344c10b95471ada221c1cc845481f7022c09a80fb2b7e517204fc08b004a099c45187cb0f760294231809e80e30004038839284bb470c201912480e30974000807080f7149403d4071822601c41de407baa564e62038c119036201c403d8dcc88d336cc6cb8e1f1bf211941658267283a54ac48e44659c3e37e406d8e5a877b06c41de4235846a4f04ae8445b84f610b4314445582da4682201c26702e2022c165943f0fe21eec3ef95d9013d0976000825d07270e4c08c8708872701c4715835f005e01ec0fb801b1bbe07e408381110d2d0e1e336813c8673099c8d083318a4e000a12ec00106620ce408c807104b90dde06c85d286cb008c0108ea4867301c40fe8e5486630cc419c807b02320dda19cc1f902320e64992857b0ac209ec074807b03f204640388dc71b7637046c183932be90cc61de807b06620ce41cc8369084a0dac29b932500e237246ef8d93020e045c6d783651c350cc6088833086ef01c46e6433980e2395a198c0711b910bd614386c885bf4fc444340bb8d660e1a000c00101760b7c1fb82cf1a5a323417a814b022e041c0288cc50df211ec20083311a420ce430784030c3a06742f6885d0a22166a19cc3f7059e34b40a58107198a045c028847b0df210041548d248663044c1048d2a85eb32341fb82cf1a5a0bd469442df800202ec69783d9079a052c08b810700a2331423d83311a5a1be420082df1a490cc61018cf5033e342217ac14b022e044408380511956331437c81a685bf184c15440f988f603e2130c66f0cd6035c74541f187ee183c30e8008817700040a585af000300040f880ba813b169c309847b126211a404e40bb87ee0984167833107aa07e416f80bb190a327419c8c8e81770fdc13082cf06620b7c0fc81f707aa0d7c24a803100ea006c088837705ea02ec26e84f909c21574321845485eb32b46638d0b0cce126a05dc3f704c20b3c198835f03ee07e416f803100ea006c088837707aa0f3424a86f9017657cc6518cc1095e14dc1b5836f03060e2c07892bf08aa0aec0e3861d0ab902ee37c803100ba0d7c6618cf3195211ec0ce802504ce022c200886510ba21843c987e3103620bc3dd816f05ea43b404f9307017602921bbccd51a0a346462b86bd19710b7e0fc81f7020e042400d863d05be01d46478c891906099c64a80d5084e07ea198cc9108b633241988d33022e1c2a198c3db07ee0b3c6a695f31a1909861e6846b08da0d7c0fc8261193e321464781c1191509860fb81fd03f20cc4a25847f08ca098466183771a15098610b8261011e571466044899a2e334caf98d3c88db353c64881fd03ee353467c81f91a1a085c130446b879a041c086801b0c7a17c403a81fd193a323c30985a705760e2c1ab445b820e1d220f8c00103e10cc61e68d7b07b2116a0f8c11303e211ac0d8833108d911fe1ed807519c23374af9825888db33b41fcc07519350cc60fc81b107ee0b3c083811108da0cc41ed83f907f64cb46474331866234f46698cb70dee345a236c3f7059e041c08b811119aa315c65c8d190dee359a235cc9f07b617c40fe8cf11af6119608b8d41020e335caf98d1a83e30f340fe81f703f207c416f85a70c2611946478c870df213ec1ab838b0461119603a8ce119b633741dac6f90abd07c61ec85e3079a1254083811108b6184c0f883ef08d60cc4232838b06d60da434f963f086603c424493b683e30f6422a84e128aa0f34291853703e2468444685f92556) (q (ReplayFast.packedGroup 6 0x2c044d4310cd1002e0fc8001007a007400583a703ba18d435689430a9e0da42a192ed094a223c94d805b00660aac282828705920b042d085ff063d002e08c801b001601d4717400b8232006c03a811f021e392422d801b00ea002c2788d9707ee007416780d51cc6007430e8db308d2399c23282d71059002e00d8075003a022470f8d970036140403a813707ee007416785e3011e002c0c983cf042602cc72e400b81aa212442387b9105e56dc005808b278a36c2047c01b0a0201d41fb803d003a0b3c1f98481283a0a7c14785a506de14dc73183cf06ea1732044c50100ea08a41fb82cf0bc62e0c5bf8dd71bca36146e98da1079e00160028192803b0fdc00e8001001a022403e801b00ea01fc708401d83f20004044808f003a191c00d80751c6504e69fb94d918f647642a48080803b023c0008089003a0dc400d807503ee047c6cd8e231bce37f42be8e64811304e410281390406007408f808906e20fdc0008211001a006c03f8051042a0072127d0dd20f23b048b795af1ed1085603f80751baa36240878deb265e3692108c1fd027304e4000821115c20fdc0448371001a006c03f80751c19084609c81d7003907be1b883f70002003400d807f00ea15fc6c48da51baa0e3428080d50116095a09cc01d023e02241b8801d03f204640fb810f003601d409c838d0a02084430981ee8423315c6f28d991bf64cbc6da41ef81120dc400e8119003601d4000810f03ee07e41ec83cf080a212497f87ef234214dc4a18e1f09e237e4ae88db2827308a41518ddd1be636449978dac826f0e3472440c581160ef2040c39b010204dca6680c5051215ac0f74137aae20b149d940898112007415983f70002003400d85e500ea380a044c2b30112006c047c11900390226159801d03ee07e4087811f00ea37646c68e151bde4cbc6d44081a9064eac15b40778b264e8a00ec2b3003a020404491fb1cae471c1af803100ea01dc00d917f020e04440fb8fb31e1644a436190c281130204159801d0112386c0478136824f049c72a408f9c3600041fb808f001904de000801b00fe3824047ce5303ee377c6fa80a90afa364a044c00107ee022400681fd003a0204044800107ee003409b810703ee197c047906d1e8a085caa38887234214dc4a184f0826f0acc00e8081011204dc018835f020e044409c81eda38644947d786c31e0d04e604483f700020034088810700620d7c01e8081056600749c8888f074e07749c3894306d20a6406880e702be14dc2a78543084a166487d938d092e0fd426a87170e520f1409c85ab042e141c9d14139a24e43c419c8eb0826f00041fb800d233604440fb8ee5220242742be91f68103045c040412780d2394a040c01d0566006c03a801b00fe07e4704401d803a02041fb800103fa003207bc0691c5d0206000801d00d20fdc040852a81130acc385408183fa0076159800107ee022400d800d010200749028e6906be00c40838111022e07dc7e2812718ae434c3619138803b020412a82b30112006c08b80f71c660f54159801d003503de159801b07b6007600e8107015b47547e095f32269007600082b300360fdc00680f7003a02b408382d31e9502b600082b300360fdc00683a72ac202b48de8f030afa447a056c00107ee0acc00d800d074e55844478035270e0774114838d09e60dac1b4829902be05942a190fb01e2287456889b90ae22bfc056830d161210f458686ed068503de083824e81030acc044801b01020f6400083f7001a0f34083811703ee315c1c48001022e315c1fb800d03ee044408383d9079a0e9c0ee9387128603dc1b480b70532059427980f105c202b4174409d842a3e3a040c3d90566022400d800107ee003411483cd007e169c309809d020e044408b81f7010210d416187b10fa607b41af81d9026e0acc044801b00020fdc0068107022e04441af81d903ee08fc148813907160d2c15d8da6826f000401e83a703ba4e1c0e5829102720a640af8307071a0d2c47683fd026e26e20f6ce150422067c6d4409d87b20acc044801b00020fdc006822904ca0d7c083811703ee0b1c04e84f305460fe415186f903da157c1eb409d86be017404e84f11f020ed47ae42c78566022400d83f7000200340fb81170222041c132835f0c260f641d381dd270e250c1b4829901a2057c29b854f0a86109487d837d2342125c44383f510aa135438b938b042e3d4479c83391cdd09961ec82b30112006c00083f7001a0f340838111022e07dc16382112746157c95686f9110e3ddc19d853d2341093e18a8f90842b428c0cf9104842343ac7a98ead0df2099c23d802501161a9c21390fe81130acc1fb8149011201fc03a8e0f1c22380c1af852b0b4e0fdc0a4807500fe13ec1e68001074e250c1ab853708e20df40868da4811313ec1e68001011201d47348dfd03f2388c73283a70981022615982110c2601d40448e6284230acc0fc80750112398c2d38df91c3e13ec1e6824f0981022600081f903ee13ec0a483cd074e0774054888f1286016cafb80270a6e0344079840106be02246f28c571bf615f46cc408986d210941ec84fb079a169c8d08357110e222c6eb8ded17262e5c6c592ad0f7605c484480611c2e31d401280030f260854108847905aa09940449472880338c470a85a706ad0b1614482aa8567) (ReplayFast.packedGroup 6 0xfee0008f6687f300048b243f7800235621f8c001241d0fbe000922087b7000481a43d98002442a1ebc0011a1d0f5600090da879f000488643cd800243f21e2c001221d0efe0009110877b000488b43b580023fa21d6c0011be10e6e0009114871b00048f4437f80023b821bec0011a890dd6000909886e300048f2436d800247821aec00123bd0d2e000914e868700048f5433b8002429219cc0011aa90c7e0008d5e862b0004672430d8002354a183c0011a450be600090a885af000483b42d5800242c2169c00119f50b360008fd2858f000483442c58002429a161c0011d450b0600090ae857700046c742b780023902159c0011b890ac60008e3a8553000471e42898002376a13ac0011c6d09960008e3884c700045cf425d8002389a12bc001192509560008e3e84a300047214249800238120c9c3e90ce20bfc1cb945b0d3e1acca418429019e111c284824928ce17542e280410c9a048499487210e02043c01692f70b3e1b243c44081a9024cc4a6c8c7b0faa14a404091d8827331ec0cb813880e3178c038819304a209540888dc9005640040378ce9006f00dca40839f06ba49e402a425580e20944217819284a300040c9811f022240c2124c3ef09020f2a0c9c0710bc6064c18d8231a9d601040f6421bac220c820c9c193045201c40d182158002046407f86c0832701c42f18113032607b40d3409987d200dc1cf81070131084e325933683f7304c124948883db19c417f945b03b358fc35f41938636064a038c07103b2047c82541d9822201c20d1c0010452113400690308303218c1d284ad2c8d01c603881810002068c8f090231c563b9408b806f020e466c6a48f892c22022c8fa9101075a228a0d1c0012432394c783904b00de083c0838d6d1f5e58440459283249106060388181034604646e18e8f00de043c0908ce304b24034b06808b204a228c3e7879928663f9a0c0c0710232064c74c8dcd00de083c0878ced04b25834045928320a501c60c081d900e207f48a940718b7a0d7c0fe8e0920023b0c32b8031022e041c02880711ed507660c081d903fa04647fd41d98302080c090835f03fa014408c8e8b1b7e3f34018810f04b216047f14181830207640d381fb22f607dc0fc81ed020e412a0f6c46b03da35b20fdd17b03e307dc18041d983b20464676905b200a3a640fb81210042043c7f884f1202e100c12c41efa57249ca0ecc1810326043c08c8863074a12b420a860f03b2370c7fd902503ee192c7e88fe70a6640b20ecc11904b20d7c8028e991b9a07dc045803109e20ef47f84181830207648258117020e07bc0fb917a83df35b492881ed9e0e13c47d7836504b907662f181a707d6218c9ad963f0d3e125a0d3c001243106060c081931dbe178c0d387390c9a04640fb8121021e096482d8ced1d323fc4278901703ab008420141a787d6046480291d720bd068e08c8406830300040d194630301068e1d281938002060608c9034822b56849d140bb80a209442f6407f85620bea03ec0d506d901d621395ce803b099c00dc47b0017022c35340058436045422040018346000403a83f700160074167807f1c1d0006005807d07ee0004005800d003601fc00280750016381a002c3f70002002c006801b00fe00141fb801d059e002c0f8861d0bda1c941fd801d00160fdc000800d03560fcc03a8b9d059e2e447018e0d06be0e9c570826312864e4c1b494411baa150c20c8c4903aa37ac10384db1b12043499580bb1b4900160c0800b032607fc028811f021e0fdc000800b001a006c28083cf00ea00742f18b8b171e380c6f58d89000a36920c9c3cf034e06060ea83f70002002c006801b0a020f3c03a8e03071a064c154884900a2217c08e810d1b1206046d241d5801601d470441a780ea0fdc000800b001a043c08f812104ea380c0f78470831f0fc498b8565006e0e6c2a2943106d60da419382f903564b24a4a818e80eb01d40d1c3f70002002c006807d003502ee01382cc811f00dc1cd83f1262e159405d939d0a0a5362005c1f903ee023c0058001007a0074129801b034e068c03a83f7003a0b3c73141a7874e077405486351286223c94d836900b657dc35693e900660aac16480dd0b4209342ff85fa83470004129801b034618f40d380751c3d069e27880751bf2392407c8db30212060c6cb41a3803601d47294183884e099c06a81fa811f0fdc00e82cf0002129404781d507e24c5c2b293dc811f041c088808f00160fdc00e82cf030617a462b4183811e0004005810702221c541ed801d094a03aa047c00b000207dc083811106be0074252814907ee0b3c11f838b034618e41a88683011e315c0f68183223a42e47d38e4b02d63c020c1c1831f7e315c1ea835f0dee076437b83bf1e1d060e75a8dfb084e0dfa047c3d50452023c0d382a303060fe20d3c3d509e2060c2a58f812c4a387a0c1c001045200fc37c81a72be63edc6d981831cfd069e7ae912d1bf2069c75941a387ee0b3c0d18c5703da48fc78a91330dee3efa108c35f227643547358f1b02d63f1a0f6c35f059e178c23f8e551e1243040b58fb083470f54114808f03460a8c37c81ed0c3a13e411841ed9f5657cc89041a387aa13c409b861d055243d40d18ed8826f0bec89b95f31f85023e1af8e5309e200c40f6400b83ee0fdc00e82cf0002)))) (q (q (ReplayFast.packedGroup 6 0x534c20a864b04963044051815b029e05bc4dc431d8bc6006432383bf063a0ff41bf932f06e90c761af803109e2166c2c0847e85ff0e8ca35429b87d258c4a2d42278a6e020a0d1c3e9072e0dac17f945b0a921064223829b0ad63f6a0b7c0a302b6053c4e684591385034631f83a328d610542a680c50956562a062c3a30a9a0d9a053c6450a262c92048c267069e4e8a038c07100ca05bc0488dc9014e40041d193cd29ca41347eb806f0c2a33a480e902306be00c40688e95034604347f680c504b1068ea72820681a3407481183a306d2020c81e929f08562c8c02d81a90b124b1c208810b07d62c0c21d9048814f00ac74a81f71fae020c29b8fed03f201dc809409180e201940b781a329ca02447048ddf1c8a04446c98ba307464f340418369022e477472a8543279203c40bf8e1b1ca21854193826706ca38ac21d8a89151a19141164091a9ca04441d1808306d2045c8ee81070a9e4f242198419044e0d94048916d1dfa47b491885911f4102461d1808306d204442a7843308320d94212810723ba045c04880a701a23b0c0378cb281a30c74068436587d2536c2b98380863b01bc8a9805104ce29fa068c0251a72333c133808b0bf9029e8bc806f1ad502461d183690222020c2a78433083219e408b93cd01e205fc2cc810723ba178cb16829d03961cbc01380911d863c1473d8f0d041e13a40354091850e284c0198025063a0244026858908ae05a405e8fb50bda0bec04f848b0c2a4962048c4250532016c06880dd0122029c7da431da2f2492c2a5924f041e099c19a86ef14720c7453e4227a0f63a9485e8f45041e022c941806f213a407467f41a380e201940b78111038607dc3248f7f044a068c7158d93192e377c728835f0042045c0838e1b1b5e15bc6fa41a38c923dfc0fb811103463bf48599231022e041c8da8fa12b5e44620d1c3a3279a068a112c6490752077414c8414834719247bf81f7038604442f183a3022e0da4083955b082a109407894d308d6059c0b1872f270e068c10a82251e1a3c1475886110a65089606b8225072247d48cd8f892b5e4402112c93f1276240c4a28611097a493a10ac3651d4a42f47a280d7014d068e6598d6b19fe089c69c416f84ca11c40b781a3022213ec0fb82c50732045c1b58019079e14dc03b416f88e20994088816e8347068c2a2416f82de1514006806f067105be27d836d00620d7c08b81f7020e006416283cf0b021012032c0710232019418d8215038605bc15941c387d20e74ae5416f88d2047c09081f709da0064166826707420c54074802901ae186c22d88d080cb05bc0e18dc31b8e01941d194631b9610ec08f8d830242370411294e506d20dac22d96351b76534c20a82670c8a304454384671515089603283a3024237046e18dc728c6372c21d811f1b0653941b4845b1b76534c6f141c380ca047c0e180e90746518c08f836906d658d408794d3082a09643228c1108ae3ffc8108e930b2240fa0e1c0650746518c087813f04b2048408f85e329ca0da41b59635084a534c25884150c8a30442e3858906b2016c02b80d1055600d41438735044a070c0488fff207e021410787191301024604884510146114c3aa874b1659070e7f090591d3e0094053417399ce01bc7ff416f80ca04ce32483a32c6a1052098c649005607743029298814b00c41af808b04d6152c3618fee80cb0acc203835f0062188430e86230c2e126c2b482b317d6165c314930b15c20da41b584ed059a1094214853727261b3401286150b4e083c018835f07ce01742d1859d021e0964090808b0032099c05287bf0f6e17e43f188990f4e1e441d9929100ca17bc85b817302de1bd41d881c306e604cc09887308c53126c159820f0bc6047c090801909da2b8422d82cd04ce088451a4621856618841d386228c2f081400c810f023e080c30b462389360acc03783148c43101c30ec03106be186e0fc8019023e043c0fb861789da0ed412c86c30599184e1d181dd0c92223c302c05b006a00ccac1826c8c0332bc6648d0d2b5e34ca2ffc3a328c5029e04580a727b117f633980a7a79e228a000c001014d0b6600082d8834b00040d242b580020ad22fdc0010d8117c600086868bd3000435d45e780024e0a25cc0010971179600086b88bab000434945d380021b3a0aac00102a9172e00095328b8b0004a1045c180022f322dfc001179116e60008b648b67000491645af800248aa00cc001003116b60008f928b57000481c45a380022fa22d0c00118c916760008bec8b37000477a459780022fba2cac0011741164e00092288aff00046ad457b800242b22bcc00123cd15c600091128ad3000481b456180023bda2afc0012421157600091688aa300048af4545800245822a0c001185914c6000921a8a5f000490545298002487a293c001242d148e00092268a37000481945198002355a283c0011d5d14060008ef289ff000477c44fb80023bc227cc001196113ce0008efa89db000474844e780023afa270c0011ddd134e00092128993000491244c78002357225dc001243912a60009162893700047fe447f80023e62238c001206111a6000902e88cb000473b444d80023d52220c0011b5510fe0008f9a887b00047ce443780023d0221ac0011f2d10160008f94880700047cf44018002332a1fec0011f0d) (ReplayFast.packedGroup 6 0x12821d7c063075e114e08b8018875f01bc0a4807101ce15fc1e8960b0df22234955811109f2109c250847b0427041c200406380c6128c08b83e701ce0524038861d0052018c02e8213025a169c22991ad0696006409681f5075d114e096801905ae114c08884e688a7008c21380d70b0a11ec1d7c10707f5084e0fb8137803200a40a48071020e044409b857b0ae21584383843e826f04dc01483e700ba169c1e886f90ba214dc1b5836f0732109410984370b7e170423283fd089a035c120c26706be02340014213abe607d41e64137910e222c95687bb0c464e8c22682790a0d018e310862907d6143c7bf8107022e183c088814900e212542f1806303ee04dc02840638c1e04440a4807100c6014424a85e3026f08c48c5802907ce01742d383d10df2173c44587bb026e07d47b741379d7a09e47b240638426052403884950e22044401483e70bc608c4083824100c6315c04e821109ea1bc4ac68a60813b428c04e83af08a5018e083814900e2125438883e70b4e0f4409b86ed09ea54845308887042e018c7738f5c8c53045c00c8593029201c41f38107077e57cc23f4623858609e421b4621822e039c6bc814900e2039c1f3810709111876183857f020e045c1e881f708020064169819f07ad10262d38bfe880719142f640e781ce08a4b08800c854300c40fa40e781ce58440e0c1f70019039e08996110292003408b801903fa01c408c85e30c8e044408384090712077444783a7053200d4019938706d202dc0af816501ce43ec2cc80f1054213540bf82e10e520ba427a8343077a07042014389829201c400681fd022e00642f186470222041c204811907ce166c278838901d60efc333847e88130ebc1e8857b087e15842b8816b0af107d61e881f4847b0f4411e400f87ce003a1e4c35f0cb90e76010941286cb0e741b2407587a201d21bcc2e30811098601f826082030f94080410b8716042a003c3af000d0a6e1cb829a831f0de40c742bf87920afa30bd44f059d182e18e938882bb05741674605a39a0b3a2fed28b059d141631782ce885b10b428245ef87a254b22eac3d129dd172e2c281948b8f109c65740edab2a03b22c8c42701ae16120bec3d102f91606a26885d10c216049df42f7826a0bda2c2c3d10df2128442e88610f2a16063dd8015014115ce03790068adf01bc8004553a00a01bc67643298652103a230c6411efd11463209552802f1144a308460800f001c00b44a38746477224ec47b04f24fb424c42b99a9a354415c8d4a88df4c548d340878aa6021a095c3e9072e516c1b5812b2c610ec66b6839123ed045608a8eda85730ae48d340e388ea038a10fc21b074a218c180955b270e4a6432481dd043e18aa1b1c43b106a216423742b9a62a0ae21b0c06907b50c4625183b1093906562d383d1084e0f9c13c847b0f6e1eec3e0817d24d63b9c430836306c20c440ca84a089170144763807721c50c761f682ce859304841d49463203a05244a188632c6a0b22127c071005e111c12783730266119a127c02f0292178c18e901d0752043c0989463024201cc08f824f05450c76087811f063a07e41b3431d863a0062223c071005e122c25540cf819e111a0d2c5cb034a13e2255c149095658e407485328ad7036406a8ca68a670e8c1b480830636518cb1a94d3082a161422b44ab829212ac2f4452b80da0c1a255c10f03f2006408f816f069e052403685d5265e1002245c02f02b705242f183a712860da40ad901d2c1a04c4b1a81210593534c20a86450b0a0cdca4880a282b702040ad4193825e10d20adc06903ad037608783fa81030e9c1b4842925da05240ee81f9111e4a6c08780b72c6a12c402d8019006606a406e82ab050e0b24040402f805e04e60fb81390552056c703848b02423864087960d1b5a391ca548df282b707dc09c84ab0bc607dc0a481390552064c090960d074a218c9ad963529a6065c02b805b0066525c06e80a31c1a0ccc70f4139827201cc0fb846a829707dc2fd41398bc601cc08f8149027207dc1fc91571d8e043cb068f6f23060e4c305408181464b040ad82e8805f00bc0a58080897b036406a8c8281030204255ce0d00f2326a245c079192902e62e98248810305242f184f10552392404093312c1a0e9443181211c5e116c6cb94d31cb658d470f84eb0171119e039806d1a49052e017814a8303047c273414b8302075c2338073040a0144036811f021e052c655446b80da34aa233c06d00e633d2231c1490bf506060eb8181029214aa1b3c0730aa100be0fe802e810b035413388fc805f02140fc84f106ce0aa4015831b021e118c233835f005e37e470f8db30b02365a233ce151b1a37bc11a8da888c7118c647436785520d9c08781f92c1a053c7258e191c8e37cc06d8dac86cf0aa40a78ddc810b02141b343a180da359a1b3c367024200ac08783a088b301b467e43a1874213c2229d1051dd216047c743a1874201b469e43a180da32dc669932f1a2d0dce036830c86cf01b41fb434f80da0f5a0f5c06d0afd05be03682d2810b07e4087811f02de074418e81f903a2047c08781492c1a0e94431935b08b6021409f96350962030420a82e104960904174815b03d626641758984863b0f642d684e1265e0cea0b7c11f021e07e418e814f83f6043c0a4960d074a218c9ad813f2c6a)) (q (ReplayFast.packedGroup 6 0x111c015833901db02a40d3406383ee018a06fc075262a0a4a031c06301da037c000805d03fa07e40aa83a30386192404183690822105429b842507d613740b18165033632e46568caf0e6e32d20cdc0d50396060c0cd835f1a65072e68c809118ad066e1f3805d0b4e0f440c193a10a9505966828cf919ee1cdc680416399ba338466d8077194905560008ced01f713c465b84f71af2060c69e409983f6026206fc4950002037a076c063000203b4169831509f2069421381f9003202441eb40ed83fa00040fc801901da13dc0aa80fb0ac2169c1e88357074e166a0aac57b09e204c62d383d1022b0e9c1ab40fb81aa109c27b8183012215c2076c1f9003213b416683b50afa0f6a073c2a710ca17e4a904063800201c4223806301be32cc67f80d51a2607e469c807718ba024206fc5e300d502661d4813080d707ec0fe86130601018e162833909f607e400c83cf002f15f40d34001802e080c2f180e7002e000408b811100d600a404c849500c65374118810700de014406f847509be03b47388ebd026a4b82076c2f71edd037e870907d1d8a1c1c7b6406b802e080c06f806b0bc6005c00081170222026424a94dd0462041c278860106be00c465b846d1a7901ae2f180e70002088400b81070bc60444035811701321254031806926b6218c1d281cf0a6e176c2eb85df01e2591c22882230e5e05a40b180bd05f603b436c81351d0a01dc7a640ed9d723d84138910881bf045c088809900c6152c06f8d01196a090c213802504ce1fc43dd8673020e334206fc0170002018c04c84950bc60444034935b10c60e942ed85d70bbe03c4b238451044605a439780bd24bd000600b820301da039c00b809900c6027426f800101be01bc16b83d5022a0d2a000c1550bc6088400685f103ca279400681e50be201bc0838163000225a2076c0e7002e080c031800d0a32044400682d3022e006427c83d72b5e084a073c1fd002d027603784a881330524038406ba03a026200bc06b029201c424a80e70222005c0318107013a03b41d1808306d2153c219841906ca02d2076c4950bc608c405ac0ed016a01bc071c19b22b102d60379184813b01ac073811718ae041c0a48071092a044400b806307ce07dc05a83a30106070c1b494d52ab64f2407680f102d21c4401482e1013a0e4410886f115062abc1738ad6816b039c0fb806b022e315c083814900e21254088801700c60f9c2f18231016a03b4014809d0422038c92e40ed9a9a33546ba8271197101ae0a48071092a039c088801700c6045c083806b0746020c1b485370a9e1094219841906ca58ac1e885a707ce017411793a107760d7c00a886510ba218415c85f9250a1eeca9088a3073a3a12035c0e7020e045c0a4807107a2169c24a8111002e018c02e85e3046201ac07680fb03b601bc8ab40fb80de460a076c5c11a5501ae2f180e70222052403884950462041c08b83d10b4e005c03183e700ba07dc03580b501da076c07540ed8a96497c27a9521111a4aac0ce80751cf902d628b83510c9607bc12680ed052a06cc5b380b480d70f9c244401783e2059408c80e7022e58b438882250752407462b8107029201c408880630bc64d6c431829d264a153c9e4859929a603c4013803508661cbc33c81cb050e1b1c00b847509be01ac7748f8f01f6481a035c4df0336083c11e8e8100d63c6a11ec43b04e23d247e382670de22a320cdcec904e23dc200bc0630bc63c3c8c290c924c6083c13384f5066a1bc400b816914f905960f880e70222045c62b8107029201c408c806326b6218c1d283010aae065c0cd80f10e26016c14c82e102ca0ba426f925c83e3039c08b8107029201c403181f12c5a08941e885a726b6218c29b8425045e0eec43285f92a424a442f6422f87a2152c37c85d1111a4aac18884a109ea11ec7de41f1829201c40738117023204440f883d10b4e039c03185e326b6218c1d283010a6e155c0cb842501e24d3c14c86c90e26016c20a81650c1e19342e68789110e223438b8855255622d41dd9182826f0af409640e781ce04dc037814900e2018c28c857f08ea137c1fb84530c2a169c1f3805d047a17bc212835f06d20e641be4137826e052403880630952017409683d107ce039c30e85a703b60d2c08b812d07a2169c00c83f90df20e641b4836b084a14dc117413781ce052403883e7045218740a4807100c607dc0838117022204dc1f7859b05ee11fa073c063001a052403884950bc6191c08881f707ea0e241d3894306d2153c2a1849680c705242f180e700e2018c15a850f022247747bf81071846080c230811726a218fc1d7820f0442171c037863f1a2e0bc466945c785f61a2c27a89e485e3524c178808b19790ebe0a4807100c60ad4611811700a211842f686f109ea3dfc31f80e7020e34ac2e383af1edd171e03182b518463dfc31f81111d8d0ebe213827927da0c4215ac117056a01bc15a80e702220524038821309f20064045949307ad0ad6088811701ce018c0a48071075e0ad408381fd07f50ebe0fe84e6856b03cc1d782790f6e4a14463801903fa0ad21d7c1fd060d018e0738063075e47742e383a300de35e2077c3d12c161be407745c7829201c48ee80e7020e04441d18117072e01bc2e0cd3d00ba582c37c8887111a4aac2e0847b19a517061e88d3b0b8e) (q (ReplayFast.packedGroup 6 0x3a6c814827120a906161af88d7026a40920adce8b200e3f8c7fd86671f990556057803d01a200040aa80d100022b841ed415589360ed42b483d10c2a0b3438e92ad110e0f6c29e928e820349fc0ec40af800203440488cef07a200f466f820f062a2d5c055849507ce01740578ce306be33b41d1808306d214dc2a180f12522403c193888708e611d43d3885519d642dc45a83eb27cd02be33883e9072e010c29b83812522156c4438855081102ae24a810102aa056c0ee80d10002042412c82030bc6047401e8221041e0f9ca6e935b10c60e942a385db085602bc0558b232c8e10440c2805b004e0fac963858327961474278828d050a0a1c17692c10e2e07840b8856703ce532c16582391475078606880011fe107760ad8155000202440688163a9ba33b20adc155007a07c40688091000233bc66e834107ce57cc08e8ce0806f407401b415581a20244000831506c215a41da83e702120964af98139823a0062080c0d1012200f4000804909362f8466f8109023a09640288139200e080c7e68fe32746085c16587f30f321f343d690850202400a09cc0d10002024401e8cdf0936042412c811d00a20f9c02e85a7074a03fc5918ffb004e07d2071c3a923c5034609c80d101c653740aa935b0aaa081429b8073007a122c2784155a9ba01cc0fd413190c64d6c34f81310cf210ca071c13901a201cc07141458cee4de2071c03d0002178c024815b01c600bc098c86326b61a7c1d283012c7e1664078843303fe06440cb841d092e048c02d83eb05560a1c0a282dd10fd038e0ad8863084a4d6c34f8001261200f402485e329ca0b242a180f1064e0784071915302aa00f483d80d500020f9c8bc84eb025e10ecae08f6b021a01449e4826713121a7449040e382b6218c212803d0592078406a935b0a86539434f853700024c242f184f703ba04c484080e3230a05561f5849681c7038c0f7810d10d6315c3dc8280826300f4000815b26124d6c29b8863084a539416481e101aa13dc0ee85430d3e0f9c2f185a707a204c40b1815500a2043424b83eb1ed907761f3915920ea169c1e881dd02c604347b241e1807a0f9c7648ec30b4e13dc1e8813102c601440868e7082b700f40488d2d195634ac06a85a7012200f41f394e50746020c2558cf506d214dc693842509ee0f440ee8163021a3312068c0d1027201cc01e84e7025a0fe42d380d5012200f418383e715c20e9c4a182d702b60da429b8545084a13dc0ee83d102c6059608683fa81a301cc0b240c58c7e0e8c17f80c50a9a0fa4ac580d1082a58fc28e877303c104e6039813883df04bca8d41938252064a09cc139042607ba111d3a305961fcc3e6947a842700f4a6e821326b6218c1d2810901fe176c2158b23082206a41f58001027e178c01e82210726460c38d9157087625e2109d4dd03f700f40488d2a83df04e40b2c03d01220c1c03483f8827305940f7803d012204e40f88d268273111cb1c813883df059401e81ef03e34d6c43183a5015e016c0cb889083df00f408e8051021213dc0488d2d198a03e468441cfa6b6218c1d28197015e016a0b2c091007a0f9c02e8307025a169c0e780ff021204741a5816507f5073e01e81ce83b30fac95241cf823e1512048c06f012106561c8902681230244036803d00020654a6e9004832b01b4048803d0002401c0ca8fcd29ca40120cac5a7000201b401e8bdb17be01c404881cf03b23a2c1308195084e096408681dd87a2014437c8267066217420ecc5a7012201b40388029007a00041f3805d0212047412c805103ea11ec37c8ffb072e53ac3078102839f14dc041900481cb0f449484091807e00f400085e8811b0fac194841080c70774114811301ca4c143094043872e516c0ec836a807b07f40318001011a07dc01581f9007a0b8c62b806d000201c474d8fdd1fe6109c048403d80c601b40fc802b03ee00f4031800100e20f440218fcf1d1a3f9401180d7084e4e8c2c092ad0a96221ca9084be80870f442d3802b03ee1be402186490746020c1b484150a6e109426e84b683974c54188404387a21be40218495005200042f181ed09e23a648138ff117ea2fe421382408087000406b8e871d12008c02194fd0a6e020c74c408d80c60004046806d0ad10236031806d0119067e9e4827b0d460dba046c063000201c404681cb03f200641e8800107ce042412c819f076904ee00c81f504b1023600084ed011a101c0fb800109da035c01f80e9092a168c2ce82cd07b60e641b4836b01e2065412c810d00324afc9e486f90275065606b8021084e169c1f3805d08f609e42c287bf032a1e649d1408d800202340e5c1f7059902361af80d7084e00042d1859d0052072c12c810d0032099c001808d0769072e06b8021084e169c1f3805d08f6199c2e541a79dae0bea0cdcff100ee405a0b2c2a10031018e0fb806282ab0d7c02e812f2b5503961d183690856020c2a1854f0c92590c0ee92991826558c20a83eb00b658843568035006606a4211851d01ca09b439187f9234a059496c406380c600ac0aa4163825256f4a7f415582aa018c0b183e707ae07e400c810903fa1004af9857e82c702a40b14165864609320b1c00107ce01742f181fd03f2191c084801907b613dc0b280310b26058c23f41658af20f3407c83fc82c7169c0fa415580c6) (ReplayFast.packedGroup 6 0x16039800481a306aca728147050a3d1c01d856303bd0336b1e8a13050a051a023c6370a1a011a064c3ed06b20a2c2cf86370e4a143468184d509ae107c0d78534817f069c34040b3a37e5204a798c13098a02be2f98a728157516c33886e1028a10bc10481b0812f0fb420780af251101f61f684810cb2142498d807c810b0fb432c81ee81030fb4a75839701a101f6087804926865104999836f07461a640d58509024222ac040870c809301047a3839728cd00b6a7585f30535005e284848126ca00b2002c001002e001402480fb009f00042ae82c92319012600b80050092013c03e848107e60214087829f0a560e8ca204085802e0014027807d283a16dc0d583f309020124087829f0a5610b4284836f102204849c286991156020631b859f25ee1b24a8b407d802e047c002804f002e01f4090813f01d202ac2958085025e0204289833706b22402042c06d1a510206275812f121101f60878016809f005c02783ed0cb1013e00b8005009215040279441074e0fe2027c005002e12a40b2834b030210ec1f284eb2b820372002c01700020014027848100fa02040fb802b0242043c1f585091dbe475c1e5864908b654acae1824b06de0a0c0368d411afe140c174408182aa01f600081f7023e0484087960d0b660b041cd84ff003210f4165817101aa022cae3404f800a005c000804f02aa07dc015812101d2043c09f845b00da00046bb8d071a8232ec0978084809f07dc090810f029e16cc26482c10736006406d843c800b005c08f8017019a044c03e81210032043c0fb82530102116c002813f0326032406a80972b3e56cc070812d01660dbc1b481e30aea013c05f40b38c7212b42589497068e1e3c156834d05564a4c1c5837101660fba096c435086e0ff4133843b131103860c9813f0a3e03840b185031316099c27840e1886a10dc27582671315032628385610586119406d8500812f048400c812d11fa03241b780c103c60b8422288ff012e023c17387751201032631c84ad09620d1c9608096800b07dc090845b0102094c087848107e606aca0e8005053e0a3c17085b72c3258f41b7938503c612cc2cd80d50192567c0278179017f02fc47440c9803211fc094809701c20324267832b1292058c3a0873b1269058e279834305aa0ef409ec35f02d5025e47e890d05d623fa03ec0cd034a03a400b81f90032025c087813f0326058c275806d1212171427c84ad0f9e1f2c1b787e30f7607dc29b807d02dd04b628f890909d6140c2914097802e07e400c81a501d2044c24083f30356043c14f82e1069e51049a1836f012e0eac14b963d270a12cc23f8129059624b447f8927089e132c4944097802e044c24083f3021e0a7c9a1836f28820d3c0d581f905c207ac074863502ee4e4c2bb858b0b1e116c0b78097025a142c1c3882c825b00640d29385025a0b2c496891d125e244449582690dde01b40d0412d80da1002066d4cf002e03a431d83ed08263b7c8eb812103ee04ccad3963d021e12b409f836f03c6111438d808f01aa0de406c856b195232b465a80db1945023e4858905089e241a044c08f0111001631c83b9087220b426180cd027a1124002818a81db18ec76f40178002005c076854522fe04b4b1d917a825b005c076806d1a4d03b600b80ed025905960c78088825b04b427b85e902ca042408e83fb003203e41ea41d9874e07644a14165825a139c1fc80010aba13dc570943105ae0d2c0c183d50032199c0b240ed802e03b40f880ff09ee00040f381ef1d9606148c3915b210609c48c8818306263dca0f7c3a507da4a2405792e883cf218c9ad869f0866109429b83a507d60bf497484110b4a143430785ed03ce4644b1d918a83cf0f442e69315054d03b600b80ec83630fb433883970a42516c0f1869f26f246c408484d8828f18cc0a381dc81db000407680fb80da34ba076d4e308d502c633880b128b5005e07d81b1033607dc07681f900320f3c162801709f506c607d81b10336079c2b080a90b25079e2b881f70af607e400c857d0b2506c607d819b036213dc02e81f703f2094c00c81ef021202a40f341ef89ee07bc0fa85a90baa0be40c18500836307e40d881090152006427b81e7877e03e423f41b183f200640fb84f7000257dc0d881e7003107d627b837f03060dd20f7c4f70a0e060c16341e789ee166c0f0c18309e106c61e883a7022a13042d2887b0735066e01581f7299e01aa07dc0fb03d603ec000806d1af6538c6bc40fb833606c407d94e300da35b207dc1b103ee00aca7181f900da03ea0eec3a30106076687b8368834f1be437681a6812307dc01581f902460764048836f06d20e8cae141b1800206c40368d708363000427b81f7005607e40368d071976060c6a0419b80da0ce427b819b09f207e400c818303ee0b4a0cdc1f90032042420080f907ad058e036851882ab000403684c681a3103c057c6370a3902ae06a826119550246b1f83fe807b044c0d8400181a201c40558091015e000401e8205040603449ad94dd0a6e13c40cd8e98815f0004068809106c200f2048c00101a2024418a8163007b02ac24a80010bc602bc0aa803d030b2b84098403d800200f406880ab015e05549848207021a09640ad820f08f6178c110849507ce0174180935b10c614dc2a1854f092e0fac09f81852ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x13d4443831f015e46ac20040bf822e0012057c20b2a8d00f600280af0232041c08881f7017e033c01e82d3067213e41eb84010cce0df205fc005015e045c083809d03560b840fb8111033e006408c83f3062e071c07680bf07a203ec23f847b00ce141c012800b884e099c00540fb85a610dc16381652b0e57ca05fc2d9080a050c1e7401d884e0072033c0672be50276002811101f602fc092809c8013183c30f8008824b02fc07d80cd000a041c037854507f60bdc27341058e72110a07dc0bf000a04640838117022207dc00c80fb078a0be421a81d50a0103ee02e83e501f6008c082840508ca11342f385a90b2104161f28105079e0bdc283410583aa57cc27d40fb85860b1417b843681db1bbc37c8528817f001405f80cf0a3216e4104837d019a0ce4068840104e2037608884f881a3041c00240cf894a003205fc0bf07ed033608c8004817f001408c800d020e044408b816503ee08fc00c838b017e0fbc1e883e50b361a541e695f307f902fe293836d080a09f427d40b38c763dfa058c6632add02be0068306811f2dc404740a58ac60a6a047cc13008201f6acb804329e501ee95c834480631bb49aa4005800200c4002807b0b56537482e407b800a00c4000808f19e2417403d807d0b560e8c1b48425209e41841e880910386415c16d902a811f00c4002800120ba16aca72807b00c622440028001006216ac82e901d205601ec03194e5209e3a747ef90611fea081c333841680630014018808f014a07f4a6e8552815716c41f683cb0a0a41bc1cb867128b610340a9868f003e058a052c08f0062001407d80a520b60e8ca708572814b0014018808f014a03ec03d80af016202ac2b740b187da18ec01594e308263a640fc904b09e2137421380d7202e17ac03a40af800a00c404780fb03ee539408240ab80de2244103815b082d029601886710a6e0e5ca708369011e01ec00280a5015202ac68181ab019a02bc31980d0815f33b47f884f120b6412c802942700460f448e794fc815319c41cb83690d3e02c4219867904110296018839729c2023c00294e50aa5025e0208671072e0da434f83ed0866010c20d80af0701023e01883a50bfa00c4a6783a500f658ec0478891047d023e01883a507da1044020860f2c7601ec0f78d0325d213740d58863096a023c9ad84250a6e533c00281cf03fe15240cc83270bea136c0928097200a0294188886510ba17e43d380a90766198485b40a9a0524ec481640a5817e069c831409780f60014825409390ca17e446d408f81660e7c04b40318126001403d8471059e2fac1048407011e17ec0028beb01260ed41048407059e15a403d8471011e0c540fb82cd00460e4401883e10b52001403d847107a2168c2ce800100ba07e400c813b0df20424276842701ae12bc13385910a7214ec001847908ee21a43df81750f6d023e1f0835f0ad20ed42d483d115c20b340b8808f0936082c465847b2a260962047cae1059a02a40fc84ed0afa006203dc005000201ec2d5808f07d6196467880a500f9023e08f807b000a000482b808f19e201f4002807b000202962d5813320b9023e03d800500023a742d5810f26120964090902b0116406c135809f20ba2b847ef407d80de402203dc11f00f60fccaf4800500fa2fac2cb84ed076a023c01483db041205dc20382cd06be01bc24d810f03f20964361801880fb03b403e408f862a2fac2cb9441074e0f6a00bc5f5002e13440c58419102101ee0aa811f00f600fc074812d0a66001403d803f01d204b4047810f014a065406e800504b20014067826b00de022c74540cf80de3fea052c3ed072e14845fb80ce811f04b41f6807b000a07e409981f7021e538431d831b23ae096409f838b082658f426e84ad06de078c22280a5000a096401f80e9045611f4970808f01ae3a3a096c07b007e17ec03d800509da035c01f80e9021e146c014813f0456233c30d407b823e0014096807b07da02141d1808316ae2d6c332836880f704b403d8005062a146c276840715c20e9c166836929a605140878259013e048400c41458876043c09f822b136d04b6002812c819f0fb41cb867128b655349578429085a097c22b852d019d04b61ed808519d904160379004814b3f6474b80a5204903eea718cec81bb01bc8014093800a0f6a027c487079500160008005009e03ec0028145009f00143028093000a16c416783ed0a0a41bc02785090a1a021c08e802b03561084387860b0372178408293de81270374002804f025a00ee302801f859e0fb42d883cb0a0a41bc08f84d929ba00ac01d8f471eea02540498c49064a0da400f81b51a6900ee2d882cf07da141408f851d010e53741e5802b072e516c01d842b0926025437f860b043a0bd41008786803f180c3038691012a06dc0d98093003d05be28285b1060a1782027c16f009e001400080fa809f04b40028627000a07f4027816f825a00140aa862682d7185c2d882cf07da0f2c282906f0902058c1b7945b1e8e13320b1c41b01c105562d882cf07da0f2c2538604829f06241e5414782b21a14a0f412d800a04b4000814701f707f407d4147800a04b40a2c1fd00d201cc000918c81f701cc07d404f80e6013a096c0050b620b3c28283ed20de0f2c24784870c2e0424070836f28b63d1c1aa40e1a8b2183421940dd8c2e) (ReplayFast.packedGroup 6 0xd7c1f094691a35006e0018001003613fc08880048037000c00080cd0976109c1e8801b000a034421e847b04f21eec43084a10df2114a00dc00b000600140008119098e016425d8111020e07041c684ff087a0b04333839a8017000c0028001003603340218111020e030c0058f111dd63a0c1bd8f0a8017000c0668043000a04440618107022e006c0008021015a0e8ca728369033e1094a69809f07a2037c23d82f72196152c37c800a81bf3eec16d8f90815b000c0668043000a04440618107022e02b2061c67128b603042a790d706c9010e0018001000a010c08884fe8087033400180010976132400d800505ee041c21e401b8006001400081190186044408b810701f6020c29b801b19763c447418f0b1dba58b411284df1e3a3b2c30f830a8037000400280030086030c07d83a306d2534c21280830a6e045c08894e5033e041c08c80df01d6027c1e880ff2196152c7dd802504ce1be400d40ff80060014000831901fe09c466b962d1f9103fe6a7962d2411027e0018001249a47ec7d991c7218610ec04f8de281f7001408381170002000c0218119015b03b40018001015a48042a58fbb0b1a44c2056c00300020f9405640ed8006000492940eb800600048c3917f22b609c47b940df800a041c0888001000604640fb821f1a0e346c6b88d4f0cce335a061c001000a000c0218119099212ec1c68111020e13fc138843c808704643238b73098e044433880c100860d92060c1a3025502fe785827f1dba3a0caf98eb6815301bc2ae4003800a000c2d882cf0a0a0fb47bf9337008a02a205dc0bb0bc102d605a85fc81770b3c1f685050b62153404b40b5859e145c282850f0b620fb41e582bf0a2a0e5c1d1814702de13bc7ba856d052a507a054c5e117e20fb4a75809782b21a141844045859e045c28283ed28524cdc7bf85b125ba041c0a7401381861c0c16783ed0a0a16c43af86c902ba06e4b144003800a000c00983ed11520464a718117020e027404b850f0166011462b803d015201bc3888c570bda439405d8f7109ea54f2054cd2d1a3235f43128cd4812f001400983ed29c60274454963d022204640298003020e494404b80b4813b0464088830126b60e9497481970531025e08c88a9022e1c4462b810729c60fb408881f70c76533c04b841300f605a418480bc812f08449034053812e53aa022d17d00de35ba009c0050222000c0668531000a1584009857f005201142bd80d1087e045c00c87070ae10116009800303ee04da009c003000a003408b8165020e07dc00c8579087e15c409e857a800700140018013008a02cc9da4045808a004c00280030222045c0cf811901520fb4a7183170602041c029836f06d60cfc9da82290c76104c1c580051152539ca69842507a204440b38169081613c404e80bf017a3b1c03d8732817f32f478982db1dd9027604e86f904ce2a84492845d151902761e8854b2b0a1a54075405387a20fb408c811729c60c5c0888301020e22a429b81e301824abc24983cb276a169431d807b08260c2426e8169017a0bec37c85d1111a4aac03a819d1d09011600280030222004c08c94e3060201140378d6c808b004c00280030222045c0cf83ed0232538c18b8301115201148ee8f7f01664d4405d805100a6037c83d4045802600140018111022e067c08c80a907da538c18b8301020e22a404e836f06d60cfc21294e7017e0114209863b26a202ec028805301bf117c76140458762001426e81690816011405e873300f645ea05fc21519fd0276002800329c604640098111060202a41d883ed022e0c5c08388a9255e4ed431d807b08260c2426e8169017a01169278fb5030e47f2009c003000a22a408881f703fe041c08c94e3013a02fc076801300ce0114b08809300de32a2049c47b0df20f44213808b094221843dd839d1a2d0116759847b0df20f44213808b0942217494288a32259004e7ae8005022201147bf96110c1e0a4c44392ad227e004c049806f1945024e149888b0f76109c06f839d09ea3362022c5a907a2011473e8e8501265642022cfc30c3e0112076c3d105f61bb430f84f501da11ec24f810310ca21841d285f90f76549468582791d5503b61e88f511ce6549421381ca817f01447b7806721c50276002811122f6027405f961101da03ec0378d1281f702bc0378d7281db01bc66740bf9f5e02fc89280af859602bc409862c817f493c786912b026a022c16593e326e622fa04ec005022243c476a8f7d0416022c04e854b2c2201bc69c409da50601bc8cd80ff1a71011627a80de807b54ac29283ca800700f403780050222001405f81130232027401e80ed017e006437c83d1013a00f400281070006141c163844d00420072001c0bf000a00f404e8107003200a407d8209000657cc95483e106ea1b0c1bf40038b521be41e8800100ba16fc232843707fa008406b8267084e12bc0b883e10722000c29d85910f7e1edc23b84790fc620bc02240fb8032019c23f40ed80320b1427d8107080a07541e7409d807a01bc04e40dd884e1a6c13c409d800a046404e800503fe07dc1ea8019020e019c1fd409d83ee151201ec005007a027419e80050452003406e80050452003405f83d70b52006408c833900ba03b430f83f7063e46b48d5837d08020f8415040ed800a08a400680df0526)) (q (ReplayFast.packedGroup 6 0x6c24a80012c5a0ea408b92470082187c081408f817e045c05f80cd025603ac03783e707a2000c24a800100ba34dc8dc808f2c5a4664020814081d7033400180bf000211ec23a806f01d504ae0668003017e0004037812b08f611d4075c10701d504aeb05888700de000c1e8800100ba34ec095842501dd04ae431945b1a8d03ae7d28ccd1f460ea48ee40cd8b4e0f9c00180bf07a2000402e80cd022e0a8c37c80eb03ee13c40e1864921363dfc1af90b508ea0f0c21280de81d7045c15181070d5d033605f8001019a02fc0bd85a707ce000c08883d10b7a1254000805d05ca1be408380eb084a03c40cf817f02560f0c23d84751f4a128c7d1412b86be239c1338eff1d82070c77140eb87ce000c00080eb2be60da41d1911a81d73e9406fc3a306d102fe0009041000602fc81081c3203a05ca05fc001017e40fc23a904100060e8c9928fd50b7a03fc1af817d0fee4e8c7f540bf8002410400183a306d2109404185370b7a03fc00d849507d60a9404890471ffe1bb48d3806f111a339c95580bf25d1033608b82a28173014c04b40ad8c2e03b204bc111008a0fb428285b102d622a404b85e0806f00dc00240a9826a1a343394003800607f400580a908a602a4083812507ce000407585ac815302a40668003092a57da054c10d0032037c0668003015a02e400083d9015207dc2be833a815301b405440cd80060334092812b021204b41f38001001657cc2d6412d83fa000a06fc00108d1000e001800101bd04ae00083d8824b000406184d281ff0004821801b208903ee000801b289e45ca060c1c30181030e000801b01fd01fe03f854a817300041f8401d80b207e402c826504ea006405c82bb01f600740fb8289075a15f4154401d8032095437c83d10576095c010801d056613dc0c180c2803b041c0fb8441003a0a2207dc1fd00b102e613a82b700b209940fe825501720062061c1f7051102e62d383d102220acc27b835701ea0f4402f847b033a21741548d3b0732097202cc265056e09d412480b90576109c07d82b309ee01640618255017a043400c40c3857603ec1598249056e043400c80c304060a2202cc27501720aec13280fb0566035427b8427056e110402f847b0116049412a83d127de53fc9f9802110ba0ac412b8d3b00b20972092c2750172099431380fb856e03ec083844081f7092415d808b022e0064a4983ac817302e407ac109088102e61328111056613dc12482b708f602e412a81392c164c5478b40b9822202e403482a881870a043df87990e3a0eb205ec245262a582a059c47d079102be27b93ee8113035c1c883631db501ee23d835f07be09ca033c001003603fca4f94cf018607f46b340418b7a4c342ee92368053010407a401b8b7a000400d808900520fb408b8107115204649da94e303a20c5cb1e80b3299e18ec03d8413061205a405e92372242019c7d540298112006c00083d90676037c00081190a5e041c0888117015e16b42708019061a4aa401486c28113006c2de8001011203ec7f5812d024a04ac23341258002533c092412d800203ec7f5800107da1964092c06d1a2103ee2de80fb024a03b4095d63b11220c02092c001299e53841d18d6500da410207dc5bd03ae0fb432c80010c7600ac08781f91dbe074407d806d1faa3a4c0ea825881f7339c22a8cfc8113006c000846907b20cec044852f01f602bc1b340fb80020dcc23440af8b7a00040fc816500320d741f095f30b5a0424270857d07e102262de81d700020cec1ec84690b7a0dcc0fc801900021684044810f023e0d742d6813d09c1006e2de8001003602bc07d83ed29ca027408b810703ee0494095806f1a2104ae2de83ed013a00040378d3700ce3332092c00121ba0a8c0338f6881f702bc00081f701bd02be00d8001022653940578073208102be0fb83ed07a200047ff90dd08ce07fc1d292e905461374260401b803603ec0008117020e07dc08c88a91f4244648b691b5015e48da07dc01b00020464297401b8002044c1f681f701da196400d903c81db000407d80ec82270004234807303ee154207fc2cf0abd03ee000807303d103b62338ffe81d757cc1ec40df8aa20034037830c81a30b2c18740cd83f20062061c06d208502fe26e8310815b000427040a980020c3204fc0012465010e000801b80e645b2005c0010abd00160479308800700042a8807308d10006002800b0036000c00081fd29ba01bc8c64005800a0444021849500020014001801b0016080c04f8b731976341ca6e811703da041c6a08d4f1a3604f466b409f8086125400080050006006c005821b26b60e94431961100d21144a7380f10e5e045c0839647031a05a42ed80bd24ca3c7490482711f91010e00080050006002c08c8d7100d203b200dc0010006006c263800b03fa02a200dc0010006002c03485ae8017000c00280010016044408b810702323c6462b8fc524ae022c00d8d7b04f21edc94292cf2271006e001800b000200142d9811924ae041c7e281111e32191cb08920504e24982005c003000a00040888117020e046405f80430016001400d8f7f23ba0e8c08c8107022e000c00080ed00de027c325918c813f109c1e88fc108f609e43dd88610062177425040438036001400591dd072e046408381172c22000c0008d4119ae35c46a7847b07a2) (q (ReplayFast.packedGroup 6 0x43422040778002125400e82cf00d62242039c4f701aa0094a01400980020aa4000806b001a0acc13a8495003a0b3c12a824909ee060c15d83d10b2a098c1d381d9022a05b40d583c10012031a037c71106b2285a036c001092a178c00e406b800201ac00081f7051207f412a81f9003201b415d816d075a000408f82650df20f4406880f480db00040fb828903fa09540fc801900da099c0378265021e11041d6808b059605c40a6943e80df00041e886f906d60c0c1d6406d80020acc08c80010552033c00e406b874e0aa2033c0010039018e000825680830084020405d821608645814059800201a46e64055800201a472d404d800203da00dc0010016178c00d860f28ce2f4c99884150a2617b43088e0f018a383200dd4630002382c00d85ed1c0e3834071962d07d236fc70184eb0876029ca6988628037000470385e30642000470584e907c6380c0878da51c1a01940008e0b087657049768d888017000400d800b1c1100d60008e088017009c2f1800104ca0e940058e530b7a018ca729561043d009e0008c968037000464b800b0002178c30a801b004e010c5d18dc92c5a3964a72807d2c22377c7158e5107be05846fa40278002178c00d80351ca6000430a85e30752191401b935b29ca14dc2c4805700b6009c94f8e591c56377c6c9835f103a009470d810d1bea36bc030820d211205c49dd40358bc6006c02186150bc6000401b96451c560fac7288e4508760ea40a4886326b65394a698b0300aa00d4019804d00b609b494f9582809b0134963810a80ab052402a80571646074a021c0011ca5006e000822900b1002e00081268007184440e40018086002c00d85bd0006000402e852f00ce48c40a4806b012245b2035c05d00e6019a02ec05d000601c4039800300ba01c40a480a900860004035916f0aa20fac28480ed0752103a035c00300ba07dc127405d8086002c00d800109a648ec284805d22ea535c324924080bb002c2de8073023203fa021c06b0016006c2de8001011e01dc021800b003601b4037805d29ca02a2047c06d0016006c0fb806e80db05ec03580430016006c2de8003000201b41278077817e03fa036c06b008604840bd800b003616f40018001021e093c07f8fa903a2036c88f406b8232010e02180678016006c001800100e248d2021c05d000600040a4804300da066c6b040438006010a02ec003000214bc02e8003024a044c127405d8292000c03881248017023c033809f001601ac0bd8003049e01dc0fe805c80ef01ac056808f0002000c0bd824f00ee027a056c08f02aa019a04fc08f00ce01ac0aa81fd0232043c102811f04b2027c80d8ff520120e3c74e409f811e02b4035408f811e019c0058003000235840fe944f22da48d40398070811f01b40018001011e027c91a800b0222019c02994e3012d027e00180012079023e001807080cf023c035817b000600049198067049e490a005c06b0016000c04f80010a5d02b60bd8003049d027e0fe80c30232048408f810f0032027c2f280730aba0fec99784b8813f048400c810f023e04640fe84ed04b20094133849b02a20ed2035c06b0406027a054c003014300bc038409f83ee023e000808f023245cc0399042811f000c04f406b80d60004047811920f201cc7ea408f80060004859406f80060004859824f217501ae00081fd2171010606980a0801f11bc15340038082000c000800f00d600ac05f806f000601040a4806b005602b2037c01b000601ac0158041000202a2035c04100de023c00d806b011e000c1f6806f0082052424a85b10a0a41bc1e5816328b60dbc7a394090c4d023e020806f001e000403bc06d1ad101be0208149000612540cd800f0006010402ec073000203ec8ba400f892a017407980410292003c066800280d700041d0400f80ba023c020800100e641e4007811d0546088c86e400f8002023c020807320f20174094847b01e6052424a862722e60f44007405d811e0104001800100de017403590791ed2119c102810905463b0486e855900ed01ae0fe805d80de010400080eb00ba45cc1d080410292000c24a819a80bb023c020814900061254000805d20f2066c000808f08b2010202ec00100ba0434151405d80ba01ac00183eb0b4e01040a480ed07a20e940e692e880d70f44020800122de11d4097800f801e437202ec5a707a20104001800100ba07e4151812b00d613942ea806d01fa0d5a035c0030056178c047804102921254000806b00da358a095c0410006178c0a48495012103ae03780410292000c24a80011ed2033601595f6817f01cc8ba408f83ee01040008203011e006c054c07322e5023e24a800300820524054820303ee023a05cc6750b760bf2054c00303ee01040a481cf01d9023e0c280ec80df01cc020c00100de4104001804129ba410a037c04100060004088806f29ba045ca7283a3020e3c0462b90b923ba0da47d38267004a48e421280a880df00040018041247e045c8dc820309e2044477f806f0bc61254118810723de3e9409e911a80df000c0888041092a0004037923f01724902037c00329c6000c020800129ba490a020c001003602fc0479241008211ec0838fa88083000c1e8801b000201048ba8117038646f48f9835f07c2041c7d49469223d010600d8001008201bc6b440418006) (ReplayFast.packedGroup 6 0xc01780070df2002c00a847b0065005612c81110431002e00094e50006185401780072c16222c3ef87bb0036002c0f781c50359001e30a8001003606e40e283a3010614dc00380148017000423d8615001500ce1d18102805f07ac0da847b00170e8c29f4003a9ca1854000801b07a2045c0d180f702ba020c0e280230a6e1f92000c001003601c4005802f000653940d9400380e2002c01780010066539403c81c0800300cc00d807104c60524005804b019e08bc04196390c2a14dc074812d00020344001812103710006b1c80010a261914152895709d604fa025c149003601e411583a32c7203641b480e9042a1094025860f28ce05343e3810f03e1012e04183a306d214dcb1c8121042a05ec1288051039220742018922801701c4019800b007f01e401a403780f2059a019c1f900e200cc099802e8067006c0158071029203a40fb819f0b7a178c00580ed031e077c10f809104aa099c06081c70722098c1d1891e8037178c004801b03ee01cc02e8071001200ac0fb85bd092a0c0200dc07b00120e941b5853706d2109401f85a70066006c02883d10df2174444692ab09420c4423d847509ba07c4080814c806700241d285e30b7a01fc5708221011a00241d2836b0a6e00fc03f8ae10132039444692ab110e21541e88495032e015c01985e3006e012c0c881bd00b615240e7861500f60da434f84250b7a03c421981310b3249dc24b8679020e23640af83d305c20cb41298717077619fc0a2409984d601c203fc05d00e2017430a807b00120e941b5853706d210941e880e5111a4aac03f81e702d101ee00485e3006e00fc0ff810d022e04840fc805d02ba002c09a81a104b203dc1e8807a80e7089404c405d829200242f18037007e0e941b4836b0a6e0174005826b2c7212b4214960d024204cc20a844500361914608949104ee028c0d88187017e000c0b9405d80120e941b5853706d210940a485e30b4e16f424a83d101ce066c039861501ca22349559287017203d494f8b230856016c0d481bf258e06ec06381510272152c02e8645017906ee1d2836b07d602342c4841081eb02e400483a506d614dc2d3807301ca222c3ef87bb06d2109407384950b7a0c0413682a501ea0bec0dd82288173169c00483a500e612541b4836b0d3e14dc21285bd0bc604740788433017209b2039c149001212540cd83d1074a08ac0e084f706ae0144086811d03e201cc10a426d87a20394443888d255a4aac94380c70e3a05120f3c071032a1be418883bb09ba50f40a3407f801216f408b811123ba0464083830100e258b403f86f9020611ec23a81e684d700bc005426980f206ca132c07904c906be0d780f684cb0e941d18114835f04440d742638142010a05ed60b11161eec3ef81ad031a044408984f7017900561e885a702d2041c8ee80e504160b7c2a5401187a20054008953484c30f449bb849884bf0684943814c84bb0024031414b8012052a12bc5a9052611ec4144001800212f2116c00104590956000837684a70004148425180021d0a127c0010ba5093600085c284970004a5c424980023272122c001193d090e0008e54848300046d7423f8002165211ec0011c6108e60008e0e846300046e7422f80023232115c0011c0d08a60008d9c844700046cc421f8002364a10ec0011b2908660008d80842f00046c1421580023622109c0011b1508460008e32841f0004711420b8002369a0fdc0011b4507d60008db683e300046d241ef800232120f6c001088107ae0008da083d300046d941e7800236c20f1c0011c19077e0008e1a83b300046f641d7800237d20e9c001075907460008d8c839b000464841cb800238a20e3c0011c5507060008dd48373000464741b780022e020dac0011bad06ce0008c88836300046ee41af800236120d2c0011709068e0008c86834300046df41958002371a0c9c0011b69063e0008e44831b00046cb418b8002366a0c4c0010575061e0008d90830b000472f4181800238420bfc0011bf905f60008dd082f3000472641778002395a0bac001056d05ce0008e1882e3000470a416f8002387a0b4c0011b81059e0008dc882cb00041594163800237aa0b0c0011bf105760008dbc82b700046f741538002361a0a8c0011c8d053e0008e2c829b000470541478002372a0a2c0011bed050e00082b08283000472d413f8002326209ec0011ca104ee0008e5c827300047304137800238ba09ac0011b8504be0008e68825b0004641412b8002322a094c0011be5049e0008e48824b000473241158002326a089c0011b99042e000828881ff00046f340fb8002379207bc0011b7503d60008de881e700046ec40ed8002377a075c0011c95038e0008e6a81b700046fd40d58002398a068c0011941033e0008c94818f00046f040c5800209d2061c00104c902fe0008e4e815b00045d740a98002098a053c00104b9027e0008254811f00045d3407d8002094203bc001175901ae0008b7c804b0004124400d87c618640b0400980020024132800d021e1102006c00d00320004004812104c90036000806b001a0acc13a800904ca01dc1d6800104920a2419982cb023e0aec06a802504ce022ca7c82ee80ef2b8400ec0010551002600082a915c2000424a801d059e09541e8827500d6003415982890012006403b82bb00e6)))) (q (q (ReplayFast.packedGroup 6 0x92201fc5b10a0a181445494eb016a02ea019c11d0056081a014c3a3024d009e08b8107003257cc0f6401f8026001c09d401b8596095a009c029063a16c41e5801f091e013c282801301360384014831d0b620f2c00f848f092214148378027003600cc1b7945b1e8e4ffa00fc205005216c428280130136006c019801f283a3dfc091401f803e052410280290026026c0aa8122803f0814014831d0b620f2c28280270026026c01f82030bc2007c292804500a100fe025803e80a3068c12c8169028e03dc0ae824b0c12099c471404b80520c742d883cb09061214282906f27fe0464035403f80520c742d883cb0a0a006c019803f0dbe5374a758158807f0814014831d0b620f2c282937d04061cfc1028029004e004c04d801b00665374a2d8097032a03a40d1825902d2051c07b815d0496035c4698608807701e40be4029803600a4102820e8053006c01481fd030100a600d820301fe004c013824502fe01e41c7817d020e07d2013c6170036093200fc5050b62081410195cd27921782009c03b0c2e004c01d85b10a0a006c019801f283a3dfc10f8167004e00ac01f401f8026007c10e811f0279004e01d801f003600cc009821d005604440a681470c2e01e409f40138076141400d80331efe4f5c24a81fd0c2e53740b5811d010e032401485050b620bf418e85b520de133433d85e109de004c28682d08077007c00d81850316006c019811102fa00ac0c08077015a421403c8244803f006c019801f29ba049200fc01f009612d40a481090c2e00ea025c01f03fa185c10a80790259007e282801b0066007c10b94dd29d6025a00fc5b1063a0f2c25a801b006600ac0888109034201ac101811f29ba185c0d781950156007c0b381e50346071426f81350cfa1a22019c2cf02e900be03c8180803707f410282030036044401781c100a2058c10a8107023200d40f882cb091a5742017c01b029201c400a801b02220814a6e816f020e058402594930116063200dc015003601641d2801b002a00bc2ed935a805f005400d802f021210441f58055002a00cc02b94dd02c1015e1028015009652a4a6e816e80970054a6e81e8805f0054101802f29ba13c2017c0150036080c10280b7006600bc3208411082a0f1ca6e85e3044205bc199804b05161dec93b85e1048e016a025c05d0096015a017c0330bc608841028359066e00bc0b7816100bb083451982670319015e53d82331465012e133815280831254050401b8406006c07b82690381006e102801b02d2014403c81b88037006c019c1e3005f537400a401b8bc6088410280150036071408a81a3025618fc61c8333041a073411b8a4d06b20a2c698813f0896033c21d8a5a8037006c106815d00f204aa00dc5e30442080c10280150036068c09583330e3a4ab43fd823b0c1e18640ab80d1022a34c461c813f039a112c067843b13c60d6c523401b802a01e4a6e8112802b002400a8025049e001c04f801b0406042a00dc015004a00240318007013e008c0e282050032074c38e87f10fbe528413381110311005600381fd013d003e0618007013e080c085800900c6043c08c8121023e07b40b28019031208d40e940078bc6000c0338003000e042c08c814a800f000c00380250036003c061811f0023018c0c481f90032043c0f681d503a5003e001806c800f000c2f18007092a019a003c0710036000c03c80628007000c00780790006003c132816d0036001c007800107a24a4444392ad0e3a04aa007c01503c6006c00a822f0006003c000814907a20e8c1b4842501ce17b4152814d04be217443080110f760102007c01503c6005410a802f029a000c00083a301060a941b485370bda1094007402f823a000400184e5002a0f442d3805106ae0e8c0f140158006052400083d1092a169c2de85e300560054048800b02a60874109806109ca17541ab839703a10056001814900021254005802f0bc6169c00d80010006001c00a814907a212542de809103b2152c030847500661bb417d864b29d605c40ed82a2805f000c2f185a700360004003801501a605241e884950b7a1be40178091028a12bc29b8083028100bea2f885d10c200443dd95b6802b05241e884950b7a0244005812b027e06e403084e50baa0d5c0c180fc800f000c000801b000e00540ff8268802b12540a4800b03fe0702005c02b021a57da003c0030292000424a85a70b7a178c0038015036a070437c8091018e11d400584f0802b07dca7281e2800f006c00381b329ca0452003c0790007000c083800701ee5394089400780060434001810700020f440b486f9000e0684015821702ba12bc29b80830225001e001810702d20004b058887255a1c740ae4003803600040018007092a169c0178015022e11ec02f83d100a206e401986ed05f6192c1ca94eb0a9605cc05981708067002c0b7402f819a068200ac0010df211ec1e8801b0b4e044400580150b9e174430785371efe04540c6836f024e050421284df0939005600086f908f6017c1e88887111a09bc69d92ab09421094a2d815a80170e8c041803306d214dc30784252afa0982003c3d103e2096400a81f7022e07ac10586f903f612bc11381e88007000c0f480030226000423d805f000e045c0b7400780020f44b0580ef110e109469d945b026d000e30a800129ca) (ReplayFast.packedGroup 6 0x44c27b8007004e002c0898009074a001c0cc83eb004e218c005800526b603c420783cb0b4a1764180800d07a212d4098819b03fe065ca4885f7034e0cdc1ab8a5106a601ba006c0d50017002c00483a9000e0fac208800506d2012c1b5400b8012001ca71800e800f001400380010012001400394e30085001e003801300160114008800d043a088c23a83d1003207441af83dd1db620c436d8152801b0014004800d002a19c4a2d869f04b50056008800b002a0024a718045011204da006c00907da0f2c008800b008a003400494e3005a04da00ac011001601140068009029e02940a0400d80120224a7181408017003400483a50bfa00241f6809d0109001e003801f0309001e0058007002a088c034818c802b00541f180070022137c004800b0642004c11e843b01aa539403993b5040e08c4086801c802b001c009812e800f11d4004800b10c60044190842507a2001c108835f07ba0eec42e8e1702fd00460a88005031e0044004801500160c840e540158012005400280810022072a00ac0110396004400a8017003300240028052802f0024005821b03950056002818e80230f74002818f002a0114008822b00f20654009802280230f740088015008a005c002818f00120fb431d8019001200fc011c117020e094c075401980ae002200bc009002e08ac01494e0802f002403c88a90329005600880092c76049a008c179000e004c0754001802600240bb800104850036a718008800b002400694e3002200140c68119024e04dc0a0843b07ba044c27595c1021e07a2008c009072e00342fe801100120e5c1b5854928b600341f68521011e10b2008c009072e001400683ed06d2004401c836b274a4de42b28380802314841c183852a721594216400d801200441cb83e9002e001424a8013003e010400094e50386478c11c80fb01c6003406d4011802e006400b849504c600540228017092a002400981330021005600b8009002a0134001823c802b005c24a802500460052012c00926b6005c0c6854d0006088a011c01707be001424a800900ca004c00f8001021e13ac21d801dab82064a00bc017000a0024017817d03160614190821102f20f7421d84eb2b82043c0fa4017802e052400cc49500c9005e0a4805a802b0024009800101d50046000803a800b00241f580050cb2003a002c01300120014240800907d61424009931b009251041cb8010800b0014008c1211dbe142424083eb0236005a004c009002a05d2004c009003a17ec00e814b0216006406182cf023e0064061809f0012004200ec0190232030a00cc019022e006424a810d023a002402a401b89ee500a00cc01903ee006a00cc10b0036006401881648033002400582cf013e00640e980c509ee060c07c80510311006e00d807d0012002c167801d020a009c2fd401b8012002c167809f04ba01840f680370046042c0ff81f70032009430f801b03a500de0e9800900160b3c04f805d004a187c03081ed00be00dc0b280270286138c37683d104ba16a4a928887111a53a495580a7033a00640ff810b038a53f40f9801c80bb01740e9806103da00dc0b280270286097408b811100320d240c44061806e041c0b24037806e047401b8149001212540868055abee17ea01bc0370012118a01bc0190012002c167809f006e062402a951f04ce01760fb810a80ab062427e800900160b3c04f881b10ca01d40624037803213f401b8051821207b201bc00900160b3c04f80f903a5003e005802f001e009c005804500a2015401b803480ab17fc0058263005d0146005802f00a2015428482f304c501561f5824305fe010a028c003005d002e009802f000e01440838193002a04441118027003e01140058c5700ba015411c405d800e004c0fb80fb2b5e036a028c013005e001c022801504620144111802b007501460178045001600bc00380130462315c00a8495008a03ac03c823903ee024406080fb003e08f414095db1db5002e08b8007002608c400a8495001600ee03c8238805f0114009812f00ba05dc1e881790076008421380d7005e083c08b810d02fa02bc0fa402f802604bc1e886f900a207d4083817d09ee060c017403b82ea011401d818a805f03fc0fb802e80bb05d402e81810266049202ec05900b704640be405980f2011201dc02b022200ec0c040578a3a104a027d4370fe90116031804529c60452013c027009e584400991dd02223dfc08381170746183c02b8249019e04b40f781b90036024a02bc02723ba0e8c08b81070222004c02780d5031a07a40b7812707a21be402840558026000c111819318ae0abc06d405188f60372013c0270063004c04f81d30012018c0fb8107022e044408581ed003207540c44027802a05d40e98013013e16a402783d10012018c054823f092a0094028851100fa0314376861f11b6223495581ab003a015402b842500620edc013405786de50541b485870b1e042c0e28a2a80ab02c4867939306dd014608b805100fa013c06284f503a60094009809f0b52236c44692ab0032067408381ec80a300540ba81ab022e00540ba91ab03da1c940e98013013e0fcc0278495003257cc37c82cb0036183c9a2832f04022d4440c404f8232030c28783eb081e0e8c0214045808a000c122404b8a861a7c319863f29ca00cc24b40458026)) (q (ReplayFast.packedGroup 3 0x20c0d781a501fe06dc215843126ce150c27b83ed2c7608240ee9357009e011407980950356032c37384910016031caeb81ea801b00140048111005603ac1158195000605e4093963b00b1002e23983ca800f047c002c005000e002c0214007800e009c0058113001e01140068009000e0faca2b400f8016004c06a83d1031a00840698127003607a427b807903c604340fb81e102dd00360068007004e002c089400d800e003400780090c76002c0f18059001b004c004800d000e14341f592e8801b0034307801107a200249ad853710c610940038027017e065437682a710ca17e42e485a9025100460058007004e) (q (ReplayFast.packedGroup 2 0x59c01580350002021402c400b8006009c0b3800907d600d41218005023a04240ef82410192075c01e8333008e0b2c11687111555000e002800900060354a7280328007000c0bd800900660012001c00d000a0444001811309ee04740b7816101f204240f440038012000c0028111092a026ca7280df0746) (ReplayFast.packedGroup 0 0x26001400480030056001c000800b000a00240888003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35085 : (runProg 6 (evenMask 217) (s35085,get4 s35085 0) p35085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h52 h70 h71 h85 h98 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u101 (R u98 (R u70 Z1938 70) 98) 101)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u78 := (R (R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72) u102 102)
  have u86 := (R (R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72) u102 102)
  have u14 := (R u78 Z671 78)
  have u22 := (R u86 Z1095 86)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s35085 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,Z7428,(R u1 Z3 1)⟩,⟨(R u86 Z1139 86),Z5353,Z7789,(R u86 Z1139 86)⟩,⟨(R u8 Z2030 8),Z6342,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2852,(R Z7107 u71 71),Z2852,Z2852⟩⟩,⟨⟨(R u8 (R Z374 u6 6) 8),Z3784,Z7509,(R u8 (R Z374 u6 6) 8)⟩,⟨(R u27 Z1372 27),Z5613,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2304 101),Z6701,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2948 57),Z7185,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z644,Z4926,(R Z7599 u85 85),Z644⟩,⟨(R u86 Z1544 86),Z5762,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2453,Z6801,Z2453,Z2453⟩,⟨Z3187,(R Z7275 u108 108),Z3187,Z3187⟩⟩,⟨⟨Z903,Z5234,Z7677,Z903⟩,⟨(R Z1812 u97 97),(R Z6114 u71 71),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2682,(R Z7037 u71 71),Z2682,Z2682⟩,⟨Z3309,(R Z7349 u52 52),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R Z7454 u108 108),(R u1 Z37 1)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5388,(R Z7808 u52 52),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u121 Z2106 121),(R Z6440 u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2875,(R Z7125 u71 71),Z2875,Z2875⟩⟩,⟨⟨(R Z481 u14 14),Z3829,(R Z7535 u52 52),(R Z481 u14 14)⟩,⟨(R u91 Z1393 91),Z5650,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2354 u14 14),(R Z6747 u71 71),(R Z2354 u14 14),(R Z2354 u14 14)⟩,⟨(R u121 Z2981 121),Z7204,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4983,(R (R Z7617 u85 85) u108 108),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u91 Z1586 91),Z5817,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2487 u108 108),Z6820,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3240,(R Z7294 u85 85),Z3240,Z3240⟩⟩,⟨⟨(R u27 Z945 27),Z5252,Z7702,(R u27 Z945 27)⟩,⟨Z1854,(R Z6140 u71 71),Z1854,Z1854⟩,⟨Z2698,(R Z7054 u71 71),Z2698,Z2698⟩,⟨Z3341,(R Z7377 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z149,Z3666,(R (R Z7470 u52 52) u108 108),Z149⟩,⟨(R u86 Z1231 86),Z5530,(R (R Z7828 u52 52) u108 108),(R u86 Z1231 86)⟩,⟨Z2209,Z6498,Z2209,Z2209⟩,⟨Z2899,(R Z7150 u71 71),Z2899,Z2899⟩⟩,⟨⟨(R u91 Z544 91),Z3874,Z7554,(R u91 Z544 91)⟩,⟨(R u91 Z1426 91),Z5700,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,Z6765,Z2404,Z2404⟩,⟨Z3096,(R Z7231 u108 108),Z3096,Z3096⟩⟩,⟨⟨Z773,Z5018,(R Z7636 u108 108),Z773⟩,⟨Z1631,Z5859,Z1631,Z1631⟩,⟨Z2568,Z6837,Z2568,Z2568⟩,⟨Z3268,Z7312,Z3268,Z3268⟩⟩,⟨⟨Z992,Z5283,Z7718,Z992⟩,⟨(R u37 Z1885 37),Z6225,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2755,(R Z7071 u71 71),Z2755,Z2755⟩,⟨Z3420,(R Z7393 u52 52),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3745,Z7486,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1307,Z5570,Z7846,Z1307⟩,⟨Z2235,(R Z6586 u52 52),Z2235,Z2235⟩,⟨(R u121 Z2932 121),(R Z7166 u71 71),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z596,Z4415,(R Z7573 u85 85),Z596⟩,⟨(R Z1498 u85 85),Z5731,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2437,Z6782,Z2437,Z2437⟩,⟨(R u121 Z3144 121),Z7257,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u78 Z806 78),Z5052,Z7661,(R u78 Z806 78)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5982,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2621,(R Z6863 u108 108),Z2621,Z2621⟩,⟨Z3292,(R Z7331 u85 85),Z3292,Z3292⟩⟩,⟨⟨Z1036,Z5329,Z7770,Z1036⟩,⟨(R u37 Z1971 37),Z6304,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2800 u102 102),(R Z7090 u71 71),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3493,Z7410,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3574,Z7432,(R u1 Z8 1)⟩,⟨Z1148,Z5361,Z7796,Z1148⟩,⟨Z2043,Z6358,Z2043,Z2043⟩,⟨Z2856,(R Z7112 u71 71),Z2856,Z2856⟩⟩,⟨⟨(R u1 Z408 1),Z3811,Z7514,(R u1 Z408 1)⟩,⟨(R u91 Z1380 91),Z5628,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),(R Z6734 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2952 57),(R Z7189 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4930,(R Z7604 u85 85),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u27 Z1554 27),Z5769,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2463,(R Z6806 u85 85),Z2463,Z2463⟩,⟨Z3200,Z7280,Z3200,Z3200⟩⟩,⟨⟨(R Z908 u22 22),Z5239,Z7681,(R Z908 u22 22)⟩,⟨(R Z1817 u97 97),(R (R Z6120 u71 71) u85 85),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2686,(R Z7041 u71 71),Z2686,Z2686⟩,⟨Z3313,Z7364,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,Z7458,(R u1 Z89 1)⟩,⟨Z1201,Z5406,(R Z7812 u52 52),Z1201⟩,⟨(R u98 Z2148 98),Z6458,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R Z2885 u52 52),(R (R Z7138 u71 71) u108 108),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u78 Z486 78),Z3837,Z7541,(R u78 Z486 78)⟩,⟨(R u27 Z1397 27),Z5660,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u78 Z2362 78),(R Z6751 u85 85),(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7215 u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z726,Z4994,(R Z7621 u85 85),Z726⟩,⟨(R u91 Z1596 91),Z5821,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2516 121),Z6824,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3247,Z7299,Z3247,Z3247⟩⟩,⟨⟨(R u27 Z956 27),Z5257,Z7706,(R u27 Z956 27)⟩,⟨Z1863,(R Z6158 u71 71),Z1863,Z1863⟩,⟨(R u37 Z2710 37),(R Z7059 u71 71),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3384,(R Z7381 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z161,Z3690,Z7474,Z161⟩,⟨(R u86 Z1240 86),Z5536,(R Z7833 u52 52),(R u86 Z1240 86)⟩,⟨(R Z2220 u108 108),Z6503,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2904,(R (R (R Z7154 u52 52) u71 71) u108 108),Z2904,Z2904⟩⟩,⟨⟨(R u91 Z554 91),Z3882,Z7558,(R u91 Z554 91)⟩,⟨(R u91 Z1430 91),Z5705,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2412,Z6770,Z2412,Z2412⟩,⟨(R Z3102 u108 108),Z7235,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z777,Z5028,Z7640,Z777⟩,⟨Z1642,Z5871,Z1642,Z1642⟩,⟨(R u98 Z2577 98),Z6850,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3273,Z7317,Z3273,Z3273⟩⟩,⟨⟨(R Z1011 u52 52),Z5292,Z7722,(R Z1011 u52 52)⟩,⟨(R u101 Z1901 101),Z6261,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2774,(R Z7076 u71 71),Z2774,Z2774⟩,⟨Z3443,Z7397,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z317,Z3750,(R Z7493 u85 85),Z317⟩,⟨Z1325,Z5579,Z7852,Z1325⟩,⟨Z2241,(R Z6614 u52 52),Z2241,Z2241⟩,⟨(R u121 Z2936 121),(R Z7170 u71 71),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z613 u108 108),Z4547,(R Z7577 u85 85),(R Z613 u108 108)⟩,⟨Z1504,Z5737,Z1504,Z1504⟩,⟨Z2441,Z6787,Z2441,Z2441⟩,⟨Z3158,Z7262,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z819 78),Z5194,Z7665,(R u78 Z819 78)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z6010,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,⟨Z2641,(R Z6867 u108 108),Z2641,Z2641⟩,⟨Z3297,(R Z7336 u108 108),Z3297,Z3297⟩⟩,⟨⟨Z1040,Z5337,Z7774,Z1040⟩,⟨(R u101 Z1985 101),Z6317,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2813,(R Z7094 u71 71),Z2813,Z2813⟩,⟨Z3512,(R Z7415 u85 85),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R Z7437 u108 108),(R u1 Z12 1)⟩,⟨Z1161,Z5366,(R Z7800 u108 108),Z1161⟩,⟨(R (R Z2060 u72 72) u102 102),Z6390,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨Z2861,(R Z7116 u71 71),Z2861,Z2861⟩⟩,⟨⟨(R u1 Z424 1),Z3817,(R Z7518 u52 52),(R u1 Z424 1)⟩,⟨(R u91 Z1384 91),Z5634,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),(R Z6739 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2973 121),Z7194,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4940,(R (R Z7608 u52 52) u85 85),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u27 Z1565 27),Z5778,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2471,(R (R Z6811 u85 85) u108 108),Z2471,Z2471⟩,⟨Z3208,Z7285,Z3208,Z3208⟩⟩,⟨⟨(R u86 Z916 86),Z5243,Z7685,(R u86 Z916 86)⟩,⟨Z1827,(R Z6124 u71 71),Z1827,Z1827⟩,⟨Z2690,(R (R Z7046 u71 71) u108 108),Z2690,Z2690⟩,⟨Z3317,Z7368,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,Z7462,(R u1 Z101 1)⟩,⟨(R u8 Z1209 8),Z5509,(R Z7818 u108 108),(R u8 Z1209 8)⟩,⟨(R u98 Z2163 98),Z6470,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2890,(R Z7142 u71 71),Z2890,Z2890⟩⟩,⟨⟨Z501,Z3859,Z7545,Z501⟩,⟨(R u27 Z1401 27),Z5671,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u78 Z2374 78),Z6756,(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7221 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z735,Z5005,(R Z7625 u85 85),Z735⟩,⟨Z1615,Z5843,Z1615,Z1615⟩,⟨(R u121 Z2529 121),Z6828,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3259,(R Z7303 u52 52),Z3259,Z3259⟩⟩,⟨⟨(R u91 Z971 91),Z5265,Z7710,(R u91 Z971 91)⟩,⟨(R u37 Z1875 37),(R Z6166 u71 71),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u101 Z2729 101),(R Z7063 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3392,Z7385,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z187,Z3696,Z7478,Z187⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5540,(R Z7837 u52 52),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2227,Z6516,Z2227,Z2227⟩,⟨Z2909,(R Z7158 u71 71),Z2909,Z2909⟩⟩,⟨⟨Z565,Z4071,(R Z7563 u52 52),Z565⟩,⟨Z1467,Z5710,Z1467,Z1467⟩,⟨Z2429,Z6774,Z2429,Z2429⟩,⟨(R u57 Z3112 57),Z7240,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u8 Z786 8),Z5034,(R Z7653 u108 108),(R u8 Z786 8)⟩,⟨Z1652,Z5962,Z1652,Z1652⟩,⟨(R u98 Z2583 98),Z6855,(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3277,(R Z7321 u85 85),Z3277,Z3277⟩⟩,⟨⟨Z1022,Z5299,Z7726,Z1022⟩,⟨(R u37 Z1913 37),Z6282,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2778 u22 22),(R Z7080 u71 71),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3449,Z7402,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u8 Z360 8),Z3756,(R Z7498 u85 85),(R u8 Z360 8)⟩,⟨Z1331,Z5591,Z1331,Z1331⟩,⟨Z2249,(R Z6658 u52 52),Z2249,Z2249⟩,⟨(R u121 Z2940 121),Z7176,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z617 u108 108),Z4585,(R Z7582 u85 85),(R Z617 u108 108)⟩,⟨(R (R Z1524 u14 14) u22 22),Z5747,(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨Z2445,Z6791,Z2445,Z2445⟩,⟨Z3174,Z7266,Z3174,Z3174⟩⟩,⟨⟨(R u1 Z836 1),Z5206,(R (R Z7669 u52 52) u108 108),(R u1 Z836 1)⟩,⟨Z1765,Z6021,Z1765,Z1765⟩,⟨Z2646,Z6872,Z2646,Z2646⟩,⟨Z3301,Z7340,Z3301,Z3301⟩⟩,⟨⟨(R Z1066 u22 22),Z5341,(R Z7779 u108 108),(R Z1066 u22 22)⟩,⟨(R u101 Z1996 101),(R Z6322 u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2830,(R (R Z7099 u71 71) u85 85),Z2830,Z2830⟩,⟨Z3521,(R (R Z7419 u52 52) u85 85),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3602,Z7441,(R u1 Z18 1)⟩,⟨Z1173,Z5372,(R Z7804 u52 52),Z1173⟩,⟨(R u121 Z2093 121),(R Z6414 u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2868,(R (R Z7121 u71 71) u108 108),Z2868,Z2868⟩⟩,⟨⟨Z455,Z3824,Z7531,Z455⟩,⟨(R u91 Z1389 91),Z5645,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2350,(R Z6743 u71 71),Z2350,Z2350⟩,⟨(R u121 Z2977 121),(R Z7198 u52 52),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4972,(R (R Z7612 u85 85) u108 108),(R u78 (R u70 Z712 70) 78)⟩,⟨(R u27 Z1572 27),Z5785,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2482 u108 108),(R Z6815 u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3219,Z7290,Z3219,Z3219⟩⟩,⟨⟨Z924,Z5247,(R Z7698 u108 108),Z924⟩,⟨(R u98 Z1847 98),(R Z6128 u71 71),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2694,(R Z7050 u71 71),Z2694,Z2694⟩,⟨Z3326,(R Z7373 u52 52),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,Z7466,(R u65 Z129 65)⟩,⟨(R u8 Z1221 8),Z5519,(R Z7824 u108 108),(R u8 Z1221 8)⟩,⟨Z2172,Z6485,Z2172,Z2172⟩,⟨Z2894,(R Z7146 u71 71),Z2894,Z2894⟩⟩,⟨⟨(R u27 Z518 27),Z3863,(R Z7549 u108 108),(R u27 Z518 27)⟩,⟨(R u91 Z1422 91),Z5689,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,Z6761,Z2389,Z2389⟩,⟨(R Z3074 u52 52),(R Z7226 u85 85),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z749,Z5011,(R Z7630 u85 85),Z749⟩,⟨Z1626,Z5851,Z1626,Z1626⟩,⟨Z2548,Z6833,Z2548,Z2548⟩,⟨Z3264,(R Z7307 u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u91 Z980 91),Z5270,(R (R Z7714 u52 52) u108 108),(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),Z6210,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2740 101),(R Z7067 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3413,Z7389,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3727,Z7482,(R Z191 u66 66)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5557,Z7841,(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2231,Z6525,Z2231,Z2231⟩,⟨(R u57 Z2916 57),(R Z7162 u71 71),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z583,Z4227,(R Z7569 u85 85),Z583⟩,⟨Z1483,Z5716,Z1483,Z1483⟩,⟨Z2433,Z6778,Z2433,Z2433⟩,⟨(R u121 Z3137 121),(R Z7244 u52 52),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z796,Z5039,Z7657,Z796⟩,⟨Z1656,Z5971,Z1656,Z1656⟩,⟨Z2589,(R Z6859 u52 52),Z2589,Z2589⟩,⟨Z3282,(R Z7326 u85 85),Z3282,Z3282⟩⟩,⟨⟨Z1031,Z5308,Z7730,Z1031⟩,⟨(R u37 Z1961 37),(R Z6300 u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2790,(R Z7086 u71 71),Z2790,Z2790⟩,⟨Z3475,Z7406,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u8 Z370 8),Z3762,(R Z7505 u108 108),(R u8 Z370 8)⟩,⟨Z1357,Z5601,Z1357,Z1357⟩,⟨(R u37 Z2284 37),(R Z6690 u52 52),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2944 121),(R Z7181 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z639 u14 14),Z4687,(R Z7586 u85 85),(R Z639 u14 14)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5751,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2449,Z6797,Z2449,Z2449⟩,⟨Z3178,Z7270,Z3178,Z3178⟩⟩,⟨⟨(R Z878 u85 85),Z5227,Z7673,(R Z878 u85 85)⟩,⟨Z1791,(R Z6106 u71 71),Z1791,Z1791⟩,⟨Z2677,(R Z6878 u52 52),Z2677,Z2677⟩,⟨Z3305,Z7345,Z3305,Z3305⟩⟩,⟨⟨(R u86 (R u70 Z1135 70) 86),Z5349,Z7784,(R u86 (R u70 Z1135 70) 86)⟩,⟨(R u8 Z2020 8),(R Z6335 u52 52),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2840,(R (R (R Z7103 u52 52) u71 71) u85 85),Z2840,Z2840⟩,⟨Z3539,Z7423,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,Z7429,(R u1 Z5 1)⟩,⟨(R u86 (R u70 Z1140 70) 86),Z5356,Z7790,(R u86 (R u70 Z1140 70) 86)⟩,⟨(R u8 Z2031 8),Z6346,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2853,(R Z7109 u71 71),Z2853,Z2853⟩⟩,⟨⟨(R u8 (R Z377 u6 6) 8),Z3786,Z7510,(R u8 (R Z377 u6 6) 8)⟩,⟨(R u27 Z1377 27),Z5615,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),(R Z6731 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2949 57),Z7186,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z647 78),Z4927,(R (R Z7601 u52 52) u85 85),(R u78 Z647 78)⟩,⟨(R u78 Z1545 78),Z5764,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2454,(R Z6802 u52 52),Z2454,Z2454⟩,⟨Z3195,(R Z7276 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z904 u22 22),Z5235,(R Z7678 u52 52),(R Z904 u22 22)⟩,⟨(R Z1813 u97 97),(R Z6115 u71 71),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2683,(R Z7038 u71 71),Z2683,Z2683⟩,⟨Z3310,Z7350,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,Z7455,(R u1 Z38 1)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5390,Z7809,(R (R Z1198 u71 71) u85 85)⟩,⟨(R Z2112 u97 97),(R Z6441 u85 85),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2879,(R Z7126 u71 71),Z2879,Z2879⟩⟩,⟨⟨(R Z482 u14 14),Z3830,Z7536,(R Z482 u14 14)⟩,⟨Z1394,Z5651,Z1394,Z1394⟩,⟨(R Z2355 u14 14),Z6748,(R Z2355 u14 14),(R Z2355 u14 14)⟩,⟨(R u121 Z2982 121),Z7207,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z720 78),Z4987,(R Z7618 u85 85),(R u78 Z720 78)⟩,⟨(R u91 Z1590 91),Z5818,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2488,Z6821,Z2488,Z2488⟩,⟨Z3241,Z7295,Z3241,Z3241⟩⟩,⟨⟨(R u27 Z947 27),Z5254,Z7703,(R u27 Z947 27)⟩,⟨(R u98 Z1856 98),(R Z6146 u71 71),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2699,(R (R Z7055 u71 71) u85 85),Z2699,Z2699⟩,⟨Z3353,(R Z7378 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3668,(R Z7471 u108 108),(R u8 Z158 8)⟩,⟨Z1232,Z5531,(R Z7830 u108 108),Z1232⟩,⟨Z2214,Z6500,Z2214,Z2214⟩,⟨Z2901,(R Z7151 u71 71),Z2901,Z2901⟩⟩,⟨⟨(R u91 Z546 91),Z3875,Z7555,(R u91 Z546 91)⟩,⟨(R u91 Z1427 91),Z5702,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2406,(R Z6766 u85 85),Z2406,Z2406⟩,⟨(R Z3099 u108 108),Z7232,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z774 u71 71),Z5019,Z7637,(R Z774 u71 71)⟩,⟨Z1632,Z5862,Z1632,Z1632⟩,⟨(R u98 Z2570 98),Z6838,(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3269,(R Z7313 u108 108),Z3269,Z3269⟩⟩,⟨⟨Z1000,Z5285,(R Z7719 u52 52),Z1000⟩,⟨(R u37 Z1888 37),Z6234,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2764,(R Z7073 u71 71),Z2764,Z2764⟩,⟨Z3436,(R Z7394 u52 52),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3746,Z7487,(R u8 Z308 8)⟩,⟨Z1319,Z5571,Z7847,Z1319⟩,⟨Z2238,Z6589,Z2238,Z2238⟩,⟨(R u121 Z2933 121),(R (R Z7167 u52 52) u71 71),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z602,Z4423,(R (R Z7574 u52 52) u85 85),Z602⟩,⟨(R Z1499 u85 85),Z5734,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2438,Z6784,Z2438,Z2438⟩,⟨(R u121 Z3149 121),(R Z7258 u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u78 Z807 78),Z5054,Z7662,(R u78 Z807 78)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5986,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2626,(R Z6864 u108 108),Z2626,Z2626⟩,⟨Z3293,Z7332,Z3293,Z3293⟩⟩,⟨⟨Z1037,Z5332,Z7771,Z1037⟩,⟨(R u37 Z1972 37),Z6306,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2806,(R (R Z7091 u52 52) u71 71),Z2806,Z2806⟩,⟨Z3495,(R Z7411 u85 85),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,Z7433,(R u1 Z9 1)⟩,⟨Z1151,Z5362,(R Z7797 u108 108),Z1151⟩,⟨Z2054,Z6360,Z2054,Z2054⟩,⟨Z2857,(R Z7113 u71 71),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z411 1),Z3813,(R Z7515 u108 108),(R u1 Z411 1)⟩,⟨(R u91 Z1381 91),Z5629,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),(R (R Z6735 u71 71) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2953 57),Z7190,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4934,(R (R Z7605 u85 85) u108 108),(R u78 Z703 78)⟩,⟨(R u27 Z1558 27),Z5771,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2464,(R Z6807 u85 85),Z2464,Z2464⟩,⟨Z3205,Z7281,Z3205,Z3205⟩⟩,⟨⟨(R Z909 u22 22),Z5240,(R Z7682 u52 52),(R Z909 u22 22)⟩,⟨Z1818,(R Z6121 u71 71),Z1818,Z1818⟩,⟨Z2687,(R Z7042 u71 71),Z2687,Z2687⟩,⟨Z3314,Z7365,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,Z7459,(R u1 Z90 1)⟩,⟨Z1206,Z5413,(R Z7813 u52 52),Z1206⟩,⟨(R u98 Z2152 98),Z6462,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2886,(R Z7139 u71 71),Z2886,Z2886⟩⟩,⟨⟨(R u78 Z492 78),Z3841,(R Z7542 u52 52),(R u78 Z492 78)⟩,⟨(R u27 Z1398 27),Z5661,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,Z6752,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7216 u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z727,Z4997,(R Z7622 u85 85),Z727⟩,⟨(R u91 Z1597 91),Z5832,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2519 121),(R Z6825 u52 52),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3251,(R Z7300 u108 108),Z3251,Z3251⟩⟩,⟨⟨(R u91 Z964 91),Z5262,Z7707,(R u91 Z964 91)⟩,⟨(R Z1869 u108 108),(R Z6161 u71 71),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u37 Z2716 37),(R Z7060 u71 71),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3386,(R Z7382 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z165,Z3691,(R Z7475 u52 52),Z165⟩,⟨(R u86 Z1242 86),Z5537,Z7834,(R u86 Z1242 86)⟩,⟨(R Z2221 u108 108),Z6504,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2905,(R (R Z7155 u71 71) u108 108),Z2905,Z2905⟩⟩,⟨⟨(R u91 Z555 91),Z3883,Z7559,(R u91 Z555 91)⟩,⟨Z1455,Z5706,Z1455,Z1455⟩,⟨Z2415,Z6771,Z2415,Z2415⟩,⟨(R Z3103 u108 108),Z7236,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u8 Z782 8),Z5029,Z7641,(R u8 Z782 8)⟩,⟨Z1648,Z5872,Z1648,Z1648⟩,⟨Z2578,Z6851,Z2578,Z2578⟩,⟨Z3274,Z7318,Z3274,Z3274⟩⟩,⟨⟨(R Z1013 u52 52),Z5294,(R Z7723 u52 52),(R Z1013 u52 52)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z6262,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨(R Z2775 u22 22),(R Z7077 u71 71),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3445,(R Z7398 u85 85),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z326,Z3752,(R (R Z7494 u85 85) u108 108),Z326⟩,⟨Z1328,Z5582,Z1328,Z1328⟩,⟨Z2242,Z6618,Z2242,Z2242⟩,⟨(R u121 Z2937 121),(R Z7171 u71 71),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4557,(R Z7579 u85 85),(R Z614 u108 108)⟩,⟨Z1507,Z5741,Z1507,Z1507⟩,⟨Z2442,Z6788,Z2442,Z2442⟩,⟨Z3166,Z7263,Z3166,Z3166⟩⟩,⟨⟨(R Z828 u72 72),Z5195,Z7666,(R Z828 u72 72)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R Z6014 u52 52),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,⟨Z2642,Z6869,Z2642,Z2642⟩,⟨Z3298,Z7337,Z3298,Z3298⟩⟩,⟨⟨Z1041,Z5338,Z7775,Z1041⟩,⟨(R u101 Z1986 101),Z6318,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2815,(R (R Z7095 u71 71) u85 85),Z2815,Z2815⟩,⟨Z3515,(R (R Z7416 u85 85) u108 108),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3598,Z7438,(R u1 Z15 1)⟩,⟨Z1162,Z5369,(R Z7801 u108 108),Z1162⟩,⟨(R (R Z2061 u72 72) u102 102),Z6393,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨Z2862,(R Z7117 u71 71),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z437 65),Z3818,Z7519,(R u65 Z437 65)⟩,⟨(R u91 Z1385 91),Z5636,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2325,(R Z6740 u71 71),Z2325,Z2325⟩,⟨(R u121 Z2974 121),(R Z7195 u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z709 78),Z4941,(R Z7609 u85 85),(R u78 Z709 78)⟩,⟨(R u27 Z1566 27),Z5782,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2475,(R Z6812 u85 85),Z2475,Z2475⟩,⟨Z3209,Z7286,Z3209,Z3209⟩⟩,⟨⟨Z918,Z5244,Z7686,Z918⟩,⟨Z1836,(R Z6125 u71 71),Z1836,Z1836⟩,⟨Z2691,(R Z7047 u71 71),Z2691,Z2691⟩,⟨Z3321,(R Z7370 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,Z7463,(R u65 Z116 65)⟩,⟨(R u8 Z1211 8),Z5510,(R Z7820 u108 108),(R u8 Z1211 8)⟩,⟨(R Z2166 u108 108),Z6474,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2891,(R Z7143 u71 71),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z504 78),Z3860,(R Z7546 u108 108),(R u78 Z504 78)⟩,⟨(R u27 Z1402 27),Z5678,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2376 u102 102),Z6758,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7223 u52 52) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z738,Z5008,(R (R Z7627 u52 52) u85 85),Z738⟩,⟨Z1620,Z5847,Z1620,Z1620⟩,⟨(R u121 Z2532 121),Z6830,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3260,Z7304,Z3260,Z3260⟩⟩,⟨⟨(R u91 Z973 91),Z5266,Z7711,(R u91 Z973 91)⟩,⟨(R u37 Z1876 37),Z6174,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u101 Z2732 101),(R (R Z7064 u52 52) u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3395,Z7386,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3697,(R Z7479 u52 52),(R (R Z188 u66 66) u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5541,(R Z7838 u52 52),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2228,(R Z6518 u52 52),Z2228,Z2228⟩,⟨Z2910,(R (R Z7159 u52 52) u71 71),Z2910,Z2910⟩⟩,⟨⟨Z576,Z4075,Z7564,Z576⟩,⟨Z1469,Z5713,Z1469,Z1469⟩,⟨Z2430,(R Z6775 u52 52),Z2430,Z2430⟩,⟨(R u57 Z3118 57),(R Z7241 u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z787,Z5035,Z7654,Z787⟩,⟨Z1653,Z5966,Z1653,Z1653⟩,⟨(R u98 Z2584 98),(R Z6856 u108 108),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3279,(R Z7323 u85 85),Z3279,Z3279⟩⟩,⟨⟨Z1025,Z5301,(R Z7727 u52 52),Z1025⟩,⟨Z1958,Z6285,Z1958,Z1958⟩,⟨(R Z2779 u22 22),(R (R Z7082 u71 71) u85 85),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3460,Z7403,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3757,(R Z7499 u85 85),(R u8 Z361 8)⟩,⟨Z1354,Z5594,Z1354,Z1354⟩,⟨Z2276,Z6662,Z2276,Z2276⟩,⟨(R u121 Z2941 121),Z7177,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z618,Z4587,(R Z7583 u85 85),Z618⟩,⟨(R (R Z1525 u14 14) u22 22),Z5748,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2446,(R Z6793 u85 85),Z2446,Z2446⟩,⟨Z3175,Z7267,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z840 1),Z5222,(R Z7670 u108 108),(R u1 Z840 1)⟩,⟨Z1773,Z6022,Z1773,Z1773⟩,⟨Z2674,Z6873,Z2674,Z2674⟩,⟨Z3302,Z7341,Z3302,Z3302⟩⟩,⟨⟨(R Z1067 u22 22),Z5342,(R Z7780 u108 108),(R Z1067 u22 22)⟩,⟨(R u101 Z1998 101),Z6326,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2833,(R (R (R Z7100 u71 71) u85 85) u108 108),Z2833,Z2833⟩,⟨Z3522,(R Z7420 u85 85),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3603,Z7442,(R u65 Z25 65)⟩,⟨Z1183,Z5374,Z7805,Z1183⟩,⟨(R u121 Z2096 121),(R Z6418 u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2869,(R Z7122 u71 71),Z2869,Z2869⟩⟩,⟨⟨Z459,Z3825,(R Z7532 u108 108),Z459⟩,⟨(R u91 Z1390 91),Z5647,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u14 14),(R (R Z6744 u52 52) u71 71),(R Z2351 u14 14),(R Z2351 u14 14)⟩,⟨(R u121 Z2978 121),Z7199,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 Z713 78),Z4978,(R (R (R Z7614 u52 52) u85 85) u108 108),(R u78 Z713 78)⟩,⟨(R u91 Z1580 91),Z5787,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2483 u108 108),(R Z6816 u85 85),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3233,Z7291,Z3233,Z3233⟩⟩,⟨⟨(R u86 Z927 86),Z5248,Z7699,(R u86 Z927 86)⟩,⟨(R u98 Z1848 98),(R Z6134 u71 71),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2695,(R Z7051 u71 71),Z2695,Z2695⟩,⟨Z3327,Z7374,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,Z7467,(R u65 Z130 65)⟩,⟨(R Z1223 u22 22),Z5521,(R Z7825 u108 108),(R Z1223 u22 22)⟩,⟨Z2175,Z6486,Z2175,Z2175⟩,⟨Z2895,(R Z7147 u71 71),Z2895,Z2895⟩⟩,⟨⟨(R u27 Z522 27),Z3864,(R Z7550 u108 108),(R u27 Z522 27)⟩,⟨(R u91 Z1423 91),Z5691,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,Z6762,Z2392,Z2392⟩,⟨Z3075,Z7227,Z3075,Z3075⟩⟩,⟨⟨Z754,Z5013,(R Z7631 u85 85),Z754⟩,⟨Z1628,Z5852,Z1628,Z1628⟩,⟨Z2559,Z6834,Z2559,Z2559⟩,⟨Z3265,Z7308,Z3265,Z3265⟩⟩,⟨⟨(R u91 Z982 91),Z5274,(R Z7715 u108 108),(R u91 Z982 91)⟩,⟨(R u37 Z1881 37),(R Z6218 u52 52),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2748 u85 85),(R Z7068 u71 71),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3415,Z7390,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z3729,(R Z7483 u52 52),(R (R Z193 u66 66) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5562,Z7842,(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2232,Z6570,Z2232,Z2232⟩,⟨(R u57 Z2929 57),(R (R Z7163 u52 52) u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z587,Z4247,(R Z7570 u85 85),Z587⟩,⟨(R Z1494 u85 85),Z5723,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2434,Z6779,Z2434,Z2434⟩,⟨(R u121 Z3138 121),Z7245,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u8 Z797 8),Z5040,Z7658,(R u8 Z797 8)⟩,⟨Z1657,Z5972,Z1657,Z1657⟩,⟨Z2594,Z6860,Z2594,Z2594⟩,⟨Z3283,(R Z7327 u85 85),Z3283,Z3283⟩⟩,⟨⟨Z1033,Z5310,Z7731,Z1033⟩,⟨(R u37 Z1962 37),Z6301,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u86 Z2792 86),(R Z7087 u71 71),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3488,(R Z7407 u52 52),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u8 Z371 8),Z3763,Z7506,(R u8 Z371 8)⟩,⟨Z1358,Z5604,Z1358,Z1358⟩,⟨(R u37 Z2285 37),(R Z6693 u52 52),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2945 121),Z7182,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z640 u14 14),Z4715,(R Z7587 u85 85),(R Z640 u14 14)⟩,⟨(R u86 Z1535 86),Z5752,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2450,Z6798,Z2450,Z2450⟩,⟨Z3180,Z7271,Z3180,Z3180⟩⟩,⟨⟨Z883,Z5230,(R Z7674 u52 52),Z883⟩,⟨Z1799,(R Z6108 u71 71),Z1799,Z1799⟩,⟨Z2679,Z6881,Z2679,Z2679⟩,⟨Z3306,(R Z7346 u108 108),Z3306,Z3306⟩⟩,⟨⟨(R u86 Z1136 86),Z5350,Z7785,(R u86 Z1136 86)⟩,⟨(R u8 Z2021 8),Z6338,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2845,(R (R Z7104 u71 71) u85 85),Z2845,Z2845⟩,⟨Z3545,Z7425,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,(R Z7430 u52 52),(R u1 Z6 1)⟩,⟨(R u86 (R u70 Z1141 70) 86),Z5357,Z7794,(R u86 (R u70 Z1141 70) 86)⟩,⟨Z2032,(R Z6350 u85 85),Z2032,Z2032⟩,⟨Z2854,(R Z7110 u71 71),Z2854,Z2854⟩⟩,⟨⟨(R u8 (R Z379 u6 6) 8),Z3787,Z7511,(R u8 (R Z379 u6 6) 8)⟩,⟨(R u91 Z1378 91),Z5616,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),(R Z6732 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2950 57),Z7187,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4928,(R Z7602 u85 85),(R Z670 u69 69)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5765,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2458,Z6803,Z2458,Z2458⟩,⟨Z3196,Z7278,Z3196,Z3196⟩⟩,⟨⟨(R Z905 u22 22),Z5236,Z7679,(R Z905 u22 22)⟩,⟨(R Z1814 u97 97),(R Z6116 u71 71),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2684,(R Z7039 u71 71),Z2684,Z2684⟩,⟨Z3311,Z7352,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,Z7456,(R u1 Z43 1)⟩,⟨(R Z1199 u71 71),Z5399,Z7810,(R Z1199 u71 71)⟩,⟨Z2117,(R Z6442 u85 85),Z2117,Z2117⟩,⟨(R Z2881 u52 52),(R Z7127 u71 71),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R Z484 u14 14),Z3833,(R Z7539 u108 108),(R Z484 u14 14)⟩,⟨(R u27 Z1395 27),Z5652,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2356,Z6749,Z2356,Z2356⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7209,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z724,Z4989,(R (R Z7619 u52 52) u85 85),Z724⟩,⟨(R u91 Z1591 91),Z5819,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2490 57),(R Z6822 u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3245,Z7296,Z3245,Z3245⟩⟩,⟨⟨(R u27 Z951 27),Z5255,Z7704,(R u27 Z951 27)⟩,⟨(R u98 Z1857 98),(R Z6150 u71 71),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2700,(R Z7056 u71 71),Z2700,Z2700⟩,⟨Z3359,(R (R Z7379 u52 52) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3670,(R Z7472 u108 108),(R u8 Z159 8)⟩,⟨Z1234,Z5532,(R Z7831 u108 108),Z1234⟩,⟨(R Z2217 u108 108),Z6501,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2902,(R (R Z7152 u71 71) u108 108),Z2902,Z2902⟩⟩,⟨⟨(R u91 Z548 91),Z3880,Z7556,(R u91 Z548 91)⟩,⟨(R u91 Z1428 91),Z5703,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2409,Z6767,Z2409,Z2409⟩,⟨Z3100,Z7233,Z3100,Z3100⟩⟩,⟨⟨(R Z775 u71 71),Z5020,Z7638,(R Z775 u71 71)⟩,⟨Z1640,Z5869,Z1640,Z1640⟩,⟨Z2571,Z6848,Z2571,Z2571⟩,⟨Z3270,Z7314,Z3270,Z3270⟩⟩,⟨⟨Z1001,Z5286,Z7720,Z1001⟩,⟨(R u101 Z1895 101),Z6246,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2765,(R Z7074 u71 71),Z2765,Z2765⟩,⟨Z3437,Z7395,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3747,(R Z7490 u85 85),(R u8 Z309 8)⟩,⟨Z1321,Z5575,Z7848,Z1321⟩,⟨Z2239,(R Z6602 u108 108),Z2239,Z2239⟩,⟨(R u121 Z2934 121),(R (R Z7168 u52 52) u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z605,Z4455,(R Z7575 u85 85),Z605⟩,⟨Z1500,Z5735,Z1500,Z1500⟩,⟨Z2439,Z6785,Z2439,Z2439⟩,⟨(R u121 Z3150 121),Z7259,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u78 Z815 78),Z5055,(R Z7663 u52 52),(R u78 Z815 78)⟩,⟨(R u98 Z1752 98),Z5998,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2632,(R (R Z6865 u52 52) u108 108),Z2632,Z2632⟩,⟨Z3294,Z7334,Z3294,Z3294⟩⟩,⟨⟨Z1038,Z5333,(R Z7772 u52 52),Z1038⟩,⟨(R u37 Z1973 37),Z6308,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2807,(R Z7092 u71 71),Z2807,Z2807⟩,⟨Z3496,(R Z7412 u85 85),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3589,Z7435,(R u1 Z10 1)⟩,⟨Z1152,Z5363,(R Z7798 u108 108),Z1152⟩,⟨(R Z2058 u102 102),Z6370,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2858,(R (R Z7114 u52 52) u71 71),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z415 1),Z3814,Z7516,(R u1 Z415 1)⟩,⟨(R u91 Z1382 91),Z5630,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2317 101),(R Z6736 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2955 57),Z7191,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4935,(R Z7606 u85 85),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u27 Z1559 27),Z5772,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2469,(R Z6809 u85 85),Z2469,Z2469⟩,⟨Z3206,Z7282,Z3206,Z3206⟩⟩,⟨⟨(R u86 Z910 86),Z5241,(R Z7683 u52 52),(R u86 Z910 86)⟩,⟨Z1823,(R Z6122 u71 71),Z1823,Z1823⟩,⟨Z2688,(R Z7044 u71 71),Z2688,Z2688⟩,⟨Z3315,(R Z7366 u52 52),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z7460,(R u1 Z91 1)⟩,⟨(R u8 Z1207 8),Z5415,Z7815,(R u8 Z1207 8)⟩,⟨(R u98 Z2160 98),Z6464,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2887,(R Z7140 u71 71),Z2887,Z2887⟩⟩,⟨⟨(R u78 Z497 78),Z3854,Z7543,(R u78 Z497 78)⟩,⟨(R u27 Z1399 27),Z5664,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u78 Z2368 78),Z6753,(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7218 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z728,Z4999,(R (R Z7623 u52 52) u85 85),Z728⟩,⟨Z1603,Z5837,Z1603,Z1603⟩,⟨(R u121 Z2523 121),Z6826,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3257,Z7301,Z3257,Z3257⟩⟩,⟨⟨(R u91 Z967 91),Z5263,(R Z7708 u52 52),(R u91 Z967 91)⟩,⟨(R u37 Z1873 37),(R Z6162 u71 71),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u37 Z2719 37),(R (R Z7061 u71 71) u108 108),(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3388,Z7383,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z175,Z3692,Z7476,Z175⟩,⟨(R Z1252 u72 72),Z5538,Z7835,(R Z1252 u72 72)⟩,⟨Z2224,(R Z6506 u108 108),Z2224,Z2224⟩,⟨Z2907,(R (R Z7156 u71 71) u108 108),Z2907,Z2907⟩⟩,⟨⟨(R u91 Z557 91),Z3884,(R Z7561 u52 52),(R u91 Z557 91)⟩,⟨Z1456,Z5707,Z1456,Z1456⟩,⟨Z2416,(R Z6772 u108 108),Z2416,Z2416⟩,⟨Z3105,Z7237,Z3105,Z3105⟩⟩,⟨⟨Z783,Z5032,Z7642,Z783⟩,⟨Z1650,Z5907,Z1650,Z1650⟩,⟨(R u98 Z2579 98),Z6853,(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3275,Z7319,Z3275,Z3275⟩⟩,⟨⟨(R Z1014 u52 52),Z5295,Z7724,(R Z1014 u52 52)⟩,⟨(R u37 Z1907 37),Z6263,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R Z2776 u22 22),(R (R Z7078 u52 52) u71 71),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3446,Z7399,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u8 Z358 8),Z3753,(R Z7495 u85 85),(R u8 Z358 8)⟩,⟨Z1329,Z5584,Z1329,Z1329⟩,⟨Z2243,Z6622,Z2243,Z2243⟩,⟨(R u121 Z2938 121),Z7173,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4561,(R Z7580 u85 85),(R Z615 u108 108)⟩,⟨Z1513,Z5744,Z1513,Z1513⟩,⟨Z2443,(R Z6789 u52 52),Z2443,Z2443⟩,⟨Z3172,Z7264,Z3172,Z3172⟩⟩,⟨⟨Z830,Z5196,(R Z7667 u108 108),Z830⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R Z6016 u52 52),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2644,(R Z6870 u52 52),Z2644,Z2644⟩,⟨Z3299,Z7338,Z3299,Z3299⟩⟩,⟨⟨(R Z1063 u22 22),Z5339,(R Z7776 u108 108),(R Z1063 u22 22)⟩,⟨(R u101 Z1987 101),Z6319,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2824,(R (R Z7096 u71 71) u85 85),Z2824,Z2824⟩,⟨Z3517,(R Z7417 u85 85),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3599,Z7439,(R u1 Z16 1)⟩,⟨Z1163,Z5370,(R Z7802 u108 108),Z1163⟩,⟨(R (R Z2063 u72 72) u102 102),Z6394,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2863,(R Z7119 u71 71),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z441 65),Z3820,Z7520,(R u65 Z441 65)⟩,⟨(R u91 Z1387 91),Z5637,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,(R (R Z6741 u71 71) u108 108),Z2329,Z2329⟩,⟨(R u121 Z2975 121),Z7196,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u78 Z710 78),Z4943,(R Z7610 u85 85),(R u78 Z710 78)⟩,⟨(R u27 Z1570 27),Z5783,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2476,(R Z6813 u85 85),Z2476,Z2476⟩,⟨Z3210,(R Z7287 u52 52),Z3210,Z3210⟩⟩,⟨⟨(R u86 Z920 86),Z5245,Z7687,(R u86 Z920 86)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6126 u71 71),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z2692,(R Z7048 u71 71),Z2692,Z2692⟩,⟨Z3323,Z7371,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,(R Z7464 u52 52),(R u65 Z117 65)⟩,⟨(R u8 Z1218 8),Z5511,(R Z7821 u108 108),(R u8 Z1218 8)⟩,⟨Z2170,(R Z6478 u52 52),Z2170,Z2170⟩,⟨Z2892,(R Z7144 u71 71),Z2892,Z2892⟩⟩,⟨⟨(R Z509 u66 66),Z3861,(R Z7547 u108 108),(R Z509 u66 66)⟩,⟨(R u27 Z1403 27),Z5684,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2382,Z6759,Z2382,Z2382⟩,⟨Z3052,(R Z7224 u85 85),Z3052,Z3052⟩⟩,⟨⟨Z739,Z5009,(R (R Z7628 u52 52) u85 85),Z739⟩,⟨Z1621,Z5848,Z1621,Z1621⟩,⟨(R Z2537 u97 97),Z6831,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3262,Z7305,Z3262,Z3262⟩⟩,⟨⟨(R u91 Z977 91),Z5267,(R Z7712 u108 108),(R u91 Z977 91)⟩,⟨(R u37 Z1878 37),Z6186,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2734 101),(R Z7065 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3397,Z7387,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3701,Z7480,(R (R Z189 u66 66) u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5544,(R Z7839 u52 52),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2229,Z6522,Z2229,Z2229⟩,⟨Z2911,(R Z7160 u71 71),Z2911,Z2911⟩⟩,⟨⟨Z578,Z4093,Z7565,Z578⟩,⟨Z1470,Z5714,Z1470,Z1470⟩,⟨Z2431,Z6776,Z2431,Z2431⟩,⟨(R u121 Z3132 121),Z7242,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u8 Z794 8),Z5037,Z7655,(R u8 Z794 8)⟩,⟨Z1654,Z5969,Z1654,Z1654⟩,⟨(R u98 Z2586 98),Z6857,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3280,(R Z7324 u85 85),Z3280,Z3280⟩⟩,⟨⟨Z1027,Z5302,(R Z7728 u52 52),Z1027⟩,⟨(R u37 Z1959 37),Z6294,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2780,(R Z7083 u71 71),Z2780,Z2780⟩,⟨Z3463,(R Z7404 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3758,Z7503,(R u8 Z362 8)⟩,⟨Z1355,Z5595,Z1355,Z1355⟩,⟨(R u37 Z2278 37),Z6665,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2942 121),Z7179,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z630,Z4621,(R (R Z7584 u52 52) u85 85),Z630⟩,⟨(R (R Z1526 u14 14) u22 22),Z5749,(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨Z2447,Z6794,Z2447,Z2447⟩,⟨Z3176,(R Z7268 u52 52),Z3176,Z3176⟩⟩,⟨⟨(R u1 Z842 1),Z5223,(R Z7671 u108 108),(R u1 Z842 1)⟩,⟨Z1787,Z6026,Z1787,Z1787⟩,⟨Z2675,Z6875,Z2675,Z2675⟩,⟨Z3303,Z7342,Z3303,Z3303⟩⟩,⟨⟨(R u86 Z1132 86),Z5345,Z7782,(R u86 Z1132 86)⟩,⟨(R Z2009 u71 71),(R Z6333 u52 52),(R Z2009 u71 71),(R Z2009 u71 71)⟩,⟨Z2834,(R (R Z7101 u71 71) u85 85),Z2834,Z2834⟩,⟨Z3524,(R Z7421 u85 85),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3604,Z7443,(R u65 Z26 65)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5375,Z7806,(R (R Z1195 u71 71) u85 85)⟩,⟨(R u121 Z2100 121),(R (R Z6434 u52 52) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2873,(R Z7123 u71 71),Z2873,Z2873⟩⟩,⟨⟨Z475,Z3826,Z7533,Z475⟩,⟨(R u91 Z1391 91),Z5648,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2352 u14 14),(R Z6745 u71 71),(R Z2352 u14 14),(R Z2352 u14 14)⟩,⟨(R u121 Z2979 121),Z7200,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4979,(R (R Z7615 u85 85) u108 108),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u91 Z1584 91),Z5788,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2484 u108 108),(R Z6817 u85 85),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3234,Z7292,Z3234,Z3234⟩⟩,⟨⟨(R Z933 u66 66),Z5250,Z7700,(R Z933 u66 66)⟩,⟨Z1850,(R Z6136 u71 71),Z1850,Z1850⟩,⟨Z2696,(R Z7052 u71 71),Z2696,Z2696⟩,⟨Z3337,Z7375,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3663,(R Z7468 u108 108),(R Z139 u71 71)⟩,⟨(R u86 Z1228 86),Z5525,(R Z7826 u108 108),(R u86 Z1228 86)⟩,⟨Z2179,Z6490,Z2179,Z2179⟩,⟨Z2896,(R (R Z7148 u52 52) u71 71),Z2896,Z2896⟩⟩,⟨⟨(R u27 Z524 27),Z3866,Z7552,(R u27 Z524 27)⟩,⟨(R u91 Z1424 91),Z5696,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z6763,Z2401,Z2401⟩,⟨(R Z3076 u52 52),Z7229,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R Z771 u71 71),Z5014,Z7634,(R Z771 u71 71)⟩,⟨Z1629,Z5855,Z1629,Z1629⟩,⟨(R Z2563 u52 52),(R Z6835 u52 52),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3266,Z7309,Z3266,Z3266⟩⟩,⟨⟨Z985,Z5276,(R Z7716 u108 108),Z985⟩,⟨(R u37 Z1882 37),Z6222,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2753,(R (R Z7069 u71 71) u85 85),Z2753,Z2753⟩,⟨Z3417,Z7391,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3742,(R Z7484 u52 52),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5568,(R Z7843 u52 52),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2233,Z6572,Z2233,Z2233⟩,⟨(R u121 Z2930 121),(R Z7164 u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z590,Z4271,(R (R Z7571 u85 85) u108 108),Z590⟩,⟨(R Z1495 u85 85),Z5725,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2435,(R Z6780 u85 85),Z2435,Z2435⟩,⟨(R u121 Z3142 121),Z7246,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z800 u14 14),Z5045,Z7659,(R Z800 u14 14)⟩,⟨Z1658,Z5974,Z1658,Z1658⟩,⟨(R Z2615 u52 52),Z6861,(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3284,(R (R Z7328 u52 52) u85 85),Z3284,Z3284⟩⟩,⟨⟨Z1034,Z5312,Z7732,Z1034⟩,⟨(R u37 Z1969 37),Z6302,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u86 Z2794 86),(R (R Z7088 u71 71) u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3489,Z7408,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u8 Z372 8),Z3778,Z7507,(R u8 Z372 8)⟩,⟨(R u27 Z1363 27),Z5606,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2291 37),(R Z6694 u52 52),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2946,Z7183,Z2946,Z2946⟩⟩,⟨⟨(R Z642 u14 14),Z4924,(R Z7597 u85 85),(R Z642 u14 14)⟩,⟨(R u86 (R u78 Z1540 78) 86),Z5760,(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,⟨Z2451,(R Z6799 u108 108),Z2451,Z2451⟩,⟨Z3181,(R Z7272 u108 108),Z3181,Z3181⟩⟩,⟨⟨Z885,Z5231,Z7675,Z885⟩,⟨Z1800,(R Z6110 u71 71),Z1800,Z1800⟩,⟨Z2680,Z6882,Z2680,Z2680⟩,⟨Z3307,Z7347,Z3307,Z3307⟩⟩,⟨⟨(R u86 (R u70 Z1137 70) 86),Z5351,Z7786,(R u86 (R u70 Z1137 70) 86)⟩,⟨(R u8 Z2026 8),Z6340,(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨Z2847,(R (R Z7105 u71 71) u85 85),Z2847,Z2847⟩,⟨Z3546,Z7426,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,Z7431,(R u1 Z7 1)⟩,⟨(R u86 (R Z1143 u85 85) 86),Z5360,Z7795,(R u86 (R Z1143 u85 85) 86)⟩,⟨Z2042,Z6354,Z2042,Z2042⟩,⟨Z2855,(R (R Z7111 u71 71) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z406,Z3810,Z7513,Z406⟩,⟨(R u91 Z1379 91),Z5625,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),(R Z6733 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2951 57),Z7188,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4929,(R Z7603 u85 85),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1553,Z5767,Z1553,Z1553⟩,⟨Z2461,Z6804,Z2461,Z2461⟩,⟨Z3198,(R Z7279 u52 52),Z3198,Z3198⟩⟩,⟨⟨(R Z906 u22 22),Z5238,Z7680,(R Z906 u22 22)⟩,⟨(R Z1815 u97 97),(R (R Z6118 u71 71) u85 85),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2685,(R (R Z7040 u71 71) u85 85),Z2685,Z2685⟩,⟨Z3312,Z7362,Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z88,Z3617,(R Z7457 u52 52),Z88⟩,⟨(R (R Z1200 u71 71) u85 85),Z5401,Z7811,(R (R Z1200 u71 71) u85 85)⟩,⟨Z2130,Z6450,Z2130,Z2130⟩,⟨(R Z2884 u52 52),(R Z7137 u71 71),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R Z485 u14 14),Z3835,Z7540,(R Z485 u14 14)⟩,⟨(R u27 Z1396 27),Z5656,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u78 Z2359 78),Z6750,(R u78 Z2359 78),(R u78 Z2359 78)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7211 u52 52),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z725,Z4993,(R Z7620 u85 85),Z725⟩,⟨(R u91 Z1592 91),Z5820,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2503 57),Z6823,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3246,Z7298,Z3246,Z3246⟩⟩,⟨⟨(R u27 Z954 27),Z5256,(R Z7705 u108 108),(R u27 Z954 27)⟩,⟨(R u98 Z1860 98),(R (R Z6154 u52 52) u71 71),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u37 Z2703 37),(R Z7057 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3382,(R Z7380 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3689,(R Z7473 u108 108),(R u8 Z160 8)⟩,⟨(R u86 Z1238 86),Z5534,(R Z7832 u108 108),(R u86 Z1238 86)⟩,⟨(R Z2219 u108 108),Z6502,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2903,(R (R Z7153 u71 71) u108 108),Z2903,Z2903⟩⟩,⟨⟨(R u91 Z550 91),Z3881,(R Z7557 u52 52),(R u91 Z550 91)⟩,⟨(R u91 Z1429 91),Z5704,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2411,Z6768,Z2411,Z2411⟩,⟨(R Z3101 u108 108),(R Z7234 u52 52),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z776 u71 71),Z5027,(R Z7639 u52 52),(R Z776 u71 71)⟩,⟨Z1641,Z5870,Z1641,Z1641⟩,⟨(R u98 Z2573 98),(R Z6849 u108 108),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3271,(R Z7316 u52 52),Z3271,Z3271⟩⟩,⟨⟨Z1003,Z5289,Z7721,Z1003⟩,⟨(R u101 Z1896 101),Z6258,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2770,(R (R Z7075 u71 71) u108 108),Z2770,Z2770⟩,⟨Z3441,Z7396,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3749,(R Z7492 u85 85),(R u8 Z310 8)⟩,⟨Z1324,Z5578,(R Z7849 u52 52),Z1324⟩,⟨Z2240,Z6606,Z2240,Z2240⟩,⟨(R u121 Z2935 121),(R (R Z7169 u52 52) u71 71),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z608,Z4463,(R Z7576 u85 85),Z608⟩,⟨Z1501,Z5736,Z1501,Z1501⟩,⟨Z2440,(R Z6786 u108 108),Z2440,Z2440⟩,⟨Z3155,Z7260,Z3155,Z3155⟩⟩,⟨⟨(R u78 Z816 78),Z5056,Z7664,(R u78 Z816 78)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6006,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2639,(R Z6866 u108 108),Z2639,Z2639⟩,⟨Z3296,Z7335,Z3296,Z3296⟩⟩,⟨⟨Z1039,Z5336,Z7773,Z1039⟩,⟨(R u37 Z1974 37),Z6316,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2811,(R Z7093 u71 71),Z2811,Z2811⟩,⟨Z3510,(R Z7414 u85 85),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,Z7436,(R u1 Z11 1)⟩,⟨Z1158,Z5364,(R (R Z7799 u52 52) u108 108),Z1158⟩,⟨(R (R Z2059 u72 72) u102 102),Z6378,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨Z2859,(R Z7115 u71 71),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z417 1),Z3816,Z7517,(R u1 Z417 1)⟩,⟨(R u91 Z1383 91),Z5631,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),(R Z6737 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2956 57),Z7193,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 (R u70 Z706 70) 78),Z4939,(R Z7607 u85 85),(R u78 (R u70 Z706 70) 78)⟩,⟨(R u27 Z1560 27),Z5773,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2470,(R Z6810 u85 85),Z2470,Z2470⟩,⟨Z3207,Z7284,Z3207,Z3207⟩⟩,⟨⟨Z913,Z5242,(R Z7684 u52 52),Z913⟩,⟨Z1825,(R Z6123 u71 71),Z1825,Z1825⟩,⟨Z2689,(R Z7045 u71 71),Z2689,Z2689⟩,⟨Z3316,Z7367,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R Z7461 u108 108),(R u1 Z92 1)⟩,⟨Z1208,Z5417,Z7816,Z1208⟩,⟨(R u98 Z2161 98),(R Z6466 u108 108),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2888,(R (R Z7141 u52 52) u71 71),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z498 78),Z3858,Z7544,(R u78 Z498 78)⟩,⟨(R u27 Z1400 27),Z5670,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u78 Z2371 78),Z6755,(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7219 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z733,Z5000,(R Z7624 u85 85),Z733⟩,⟨Z1606,Z5839,Z1606,Z1606⟩,⟨(R u121 Z2525 121),Z6827,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3258,Z7302,Z3258,Z3258⟩⟩,⟨⟨(R u91 Z970 91),Z5264,Z7709,(R u91 Z970 91)⟩,⟨(R u37 Z1874 37),(R Z6164 u71 71),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u37 Z2720 37),(R Z7062 u71 71),(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3390,(R Z7384 u52 52),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z176,Z3694,Z7477,Z176⟩,⟨Z1254,Z5539,Z7836,Z1254⟩,⟨Z2226,(R Z6508 u108 108),Z2226,Z2226⟩,⟨Z2908,(R (R Z7157 u71 71) u108 108),Z2908,Z2908⟩⟩,⟨⟨(R u91 Z558 91),Z4055,(R Z7562 u52 52),(R u91 Z558 91)⟩,⟨Z1461,Z5709,Z1461,Z1461⟩,⟨Z2418,Z6773,Z2418,Z2418⟩,⟨(R u57 Z3106 57),Z7239,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u8 Z785 8),Z5033,Z7652,(R u8 Z785 8)⟩,⟨Z1651,(R Z5958 u71 71),Z1651,Z1651⟩,⟨(R u98 Z2581 98),Z6854,(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3276,(R Z7320 u85 85),Z3276,Z3276⟩⟩,⟨⟨Z1018,Z5296,Z7725,Z1018⟩,⟨(R u37 Z1908 37),(R Z6278 u52 52),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R Z2777 u22 22),(R Z7079 u71 71),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3447,Z7400,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u8 Z359 8),Z3754,(R (R Z7497 u52 52) u85 85),(R u8 Z359 8)⟩,⟨Z1330,Z5588,Z1330,Z1330⟩,⟨Z2245,Z6626,Z2245,Z2245⟩,⟨(R u121 Z2939 121),(R Z7175 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4563,(R (R Z7581 u85 85) u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1521 u14 14) u22 22),Z5745,(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨Z2444,Z6790,Z2444,Z2444⟩,⟨Z3173,(R Z7265 u108 108),Z3173,Z3173⟩⟩,⟨⟨(R u1 Z833 1),Z5197,(R Z7668 u108 108),(R u1 Z833 1)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),Z6018,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,⟨Z2645,Z6871,Z2645,Z2645⟩,⟨Z3300,(R Z7339 u52 52),Z3300,Z3300⟩⟩,⟨⟨(R Z1065 u22 22),Z5340,(R (R Z7778 u52 52) u108 108),(R Z1065 u22 22)⟩,⟨(R u101 Z1995 101),Z6320,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2829,(R (R Z7098 u71 71) u85 85),Z2829,Z2829⟩,⟨Z3519,(R Z7418 u85 85),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3601,(R Z7440 u52 52),(R u1 Z17 1)⟩,⟨Z1164,Z5371,Z7803,Z1164⟩,⟨Z2086,(R Z6402 u85 85),Z2086,Z2086⟩,⟨Z2867,(R Z7120 u71 71),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z447 65),Z3823,Z7521,(R u65 Z447 65)⟩,⟨(R u91 Z1388 91),Z5641,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2341,(R Z6742 u71 71),Z2341,Z2341⟩,⟨(R u121 Z2976 121),Z7197,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z4968,(R Z7611 u85 85),(R u78 (R u70 Z711 70) 78)⟩,⟨(R u27 Z1571 27),Z5784,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2481,(R (R Z6814 u52 52) u85 85),Z2481,Z2481⟩,⟨Z3211,(R Z7288 u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u86 Z922 86),Z5246,Z7697,(R u86 Z922 86)⟩,⟨(R u98 Z1845 98),(R Z6127 u71 71),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2693,(R (R Z7049 u52 52) u71 71),Z2693,Z2693⟩,⟨Z3325,Z7372,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,Z7465,(R u65 Z118 65)⟩,⟨(R u8 Z1220 8),Z5518,(R Z7822 u108 108),(R u8 Z1220 8)⟩,⟨Z2171,Z6482,Z2171,Z2171⟩,⟨Z2893,(R (R Z7145 u71 71) u108 108),Z2893,Z2893⟩⟩,⟨⟨Z512,Z3862,(R (R Z7548 u52 52) u108 108),Z512⟩,⟨(R u27 Z1404 27),Z5688,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2388,(R Z6760 u52 52),Z2388,Z2388⟩,⟨(R Z3073 u52 52),(R Z7225 u85 85),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z748,Z5010,(R (R Z7629 u52 52) u85 85),Z748⟩,⟨Z1622,Z5850,Z1622,Z1622⟩,⟨Z2541,(R Z6832 u108 108),Z2541,Z2541⟩,⟨Z3263,Z7306,Z3263,Z3263⟩⟩,⟨⟨(R u91 Z979 91),Z5269,(R Z7713 u108 108),(R u91 Z979 91)⟩,⟨(R u37 Z1879 37),Z6202,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2738 101),(R Z7066 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3412,(R Z7388 u52 52),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3706,Z7481,(R (R Z190 u66 66) u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5550,Z7840,(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2230,Z6524,Z2230,Z2230⟩,⟨(R u57 Z2915 57),(R Z7161 u71 71),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z580,Z4199,(R Z7567 u85 85),Z580⟩,⟨Z1473,Z5715,Z1473,Z1473⟩,⟨Z2432,Z6777,Z2432,Z2432⟩,⟨(R u121 Z3136 121),Z7243,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u8 Z795 8),Z5038,(R Z7656 u52 52),(R u8 Z795 8)⟩,⟨Z1655,Z5970,Z1655,Z1655⟩,⟨(R u98 Z2587 98),Z6858,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3281,(R (R Z7325 u85 85) u108 108),Z3281,Z3281⟩⟩,⟨⟨Z1029,Z5307,(R Z7729 u52 52),Z1029⟩,⟨(R u37 Z1960 37),(R Z6298 u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u86 Z2786 86),(R Z7084 u71 71),(R u86 Z2786 86),(R u86 Z2786 86)⟩,⟨Z3470,Z7405,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3760,Z7504,(R u8 Z363 8)⟩,⟨Z1356,Z5596,Z1356,Z1356⟩,⟨(R u37 Z2281 37),(R Z6674 u52 52),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2943 121),Z7180,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z634,Z4685,(R Z7585 u85 85),Z634⟩,⟨(R u86 Z1528 86),Z5750,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2448,Z6795,Z2448,Z2448⟩,⟨Z3177,Z7269,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z866 65),Z5224,(R Z7672 u108 108),(R u65 Z866 65)⟩,⟨Z1788,(R Z6102 u71 71),Z1788,Z1788⟩,⟨Z2676,Z6876,Z2676,Z2676⟩,⟨Z3304,Z7344,Z3304,Z3304⟩⟩,⟨⟨(R u86 (R u70 Z1133 70) 86),Z5346,(R Z7783 u52 52),(R u86 (R u70 Z1133 70) 86)⟩,⟨Z2011,(R Z6334 u52 52),Z2011,Z2011⟩,⟨Z2836,(R (R Z7102 u71 71) u85 85),Z2836,Z2836⟩,⟨Z3525,(R Z7422 u85 85),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3613,Z7453,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R Z1196 u85 85),Z5381,Z7807,(R Z1196 u85 85)⟩,⟨(R u121 Z2102 121),(R Z6438 u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2874,(R (R Z7124 u52 52) u71 71),Z2874,Z2874⟩⟩,⟨⟨(R Z480 u14 14),Z3828,Z7534,(R Z480 u14 14)⟩,⟨(R u91 Z1392 91),Z5649,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2353 u14 14),(R Z6746 u71 71),(R Z2353 u14 14),(R Z2353 u14 14)⟩,⟨(R u121 Z2980 121),Z7201,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4981,(R (R Z7616 u85 85) u108 108),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u91 Z1585 91),Z5812,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2486 u108 108),Z6818,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3239,Z7293,Z3239,Z3239⟩⟩,⟨⟨(R u27 Z941 27),Z5251,(R Z7701 u52 52),(R u27 Z941 27)⟩,⟨Z1851,(R Z6138 u71 71),Z1851,Z1851⟩,⟨Z2697,(R Z7053 u71 71),Z2697,Z2697⟩,⟨Z3339,Z7376,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3665,(R Z7469 u108 108),Z141⟩,⟨(R u86 Z1229 86),Z5529,(R (R Z7827 u52 52) u108 108),(R u86 Z1229 86)⟩,⟨Z2207,Z6492,Z2207,Z2207⟩,⟨Z2897,(R Z7149 u71 71),Z2897,Z2897⟩⟩,⟨⟨(R u91 Z541 91),Z3868,(R Z7553 u52 52),(R u91 Z541 91)⟩,⟨(R u91 Z1425 91),Z5697,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2403,Z6764,Z2403,Z2403⟩,⟨(R Z3077 u52 52),Z7230,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z772 u71 71),Z5017,Z7635,(R Z772 u71 71)⟩,⟨Z1630,Z5857,Z1630,Z1630⟩,⟨(R (R Z2565 u34 34) u52 52),Z6836,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,⟨Z3267,Z7311,Z3267,Z3267⟩⟩,⟨⟨Z989,Z5282,(R Z7717 u108 108),Z989⟩,⟨(R u37 Z1883 37),Z6224,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2754,(R Z7070 u71 71),Z2754,Z2754⟩,⟨Z3418,(R Z7392 u52 52),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3743,(R Z7485 u52 52),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5569,(R Z7845 u52 52),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2234,Z6578,Z2234,Z2234⟩,⟨(R u121 Z2931 121),(R Z7165 u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z591,Z4407,(R Z7572 u85 85),Z591⟩,⟨Z1496,Z5729,Z1496,Z1496⟩,⟨Z2436,Z6781,Z2436,Z2436⟩,⟨(R u121 Z3143 121),Z7247,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u78 Z804 78),Z5051,(R Z7660 u108 108),(R u78 Z804 78)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5978 u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2616 u52 52),Z6862,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3291,(R Z7329 u85 85),Z3291,Z3291⟩⟩,⟨⟨Z1035,Z5327,(R Z7769 u108 108),Z1035⟩,⟨(R u37 Z1970 37),Z6303,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u86 Z2797 86),(R Z7089 u71 71),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3491,Z7409,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3780,(R Z7508 u52 52),(R u8 Z373 8)⟩,⟨(R u27 Z1365 27),Z5609,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2294 37),(R Z6698 u52 52),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2947 57),(R Z7184 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z643 u14 14),Z4925,(R (R Z7598 u85 85) u108 108),(R Z643 u14 14)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5761,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2452,Z6800,Z2452,Z2452⟩,⟨Z3186,(R (R Z7274 u52 52) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z898,Z5233,Z7676,Z898⟩,⟨Z1811,(R Z6113 u71 71),Z1811,Z1811⟩,⟨Z2681,Z6883,Z2681,Z2681⟩,⟨Z3308,Z7348,Z3308,Z3308⟩⟩,⟨⟨(R u86 (R u70 Z1138 70) 86),Z5352,Z7788,(R u86 (R u70 Z1138 70) 86)⟩,⟨(R u8 Z2029 8),Z6341,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2851,(R (R Z7106 u71 71) u85 85),Z2851,Z2851⟩,⟨Z3563,(R Z7427 u108 108),Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35085 ok35085)
