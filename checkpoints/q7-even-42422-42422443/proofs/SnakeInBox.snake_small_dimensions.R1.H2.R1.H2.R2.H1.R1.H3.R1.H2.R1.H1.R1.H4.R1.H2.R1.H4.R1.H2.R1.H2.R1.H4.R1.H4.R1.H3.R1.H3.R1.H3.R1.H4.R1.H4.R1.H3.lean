import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s29531 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457387) (lf 8117459193125526880288) (lf 155653)) (node (lf 1035920284480454790) (lf 1135006070465789980) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1728707) (lf 1008919574685155406) (lf 1728707) (lf 1728707)) (node (lf 8523735119) (lf 124809468690512) (lf 8523735119) (lf 8523735119))) (node (node (lf 1138699) (lf 8926511132) (lf 8117540273311982485564) (lf 1138699)) (node (lf 11216124826914660876304) (lf 94566456148012) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136904298930329) (lf 9150666049822886068324) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023543) (lf 8117540246923703418892) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331460) (lf 131948911968261) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 94905178115550791936065562) (lf 125352782102574) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510338081) (lf 1022438071625023508) (lf 6510338081) (lf 6510338081)) (node (lf 3514795) (lf 747678907372978196) (lf 3514795) (lf 3514795))) (node (node (lf 1319067) (lf 123154363039840) (lf 1319067) (lf 1319067)) (node (lf 7047159881) (lf 1080987063388209206) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404841) (lf 1022438072698765348) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424565) (lf 8117306067439661121562) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204359) (lf 3391869) (lf 8117396144929766834212) (lf 1204359)) (node (lf 12416524455) (lf 1008919572671741980) (lf 12416524455) (lf 12416524455)) (node (lf 1098999269854691524) (lf 8855446079352376918102) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1085498367919587504) (lf 5903624713299868942348) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9887652990688889487364) (lf 1135001673023848492) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1482805) (lf 8412724198492798189612) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029609626) (lf 124807858315334) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121032761) (lf 720654011073822734) (lf 8121032761) (lf 8121032761))) (node (node (lf 3825410071) (lf 125353386082362) (lf 3825410071) (lf 3825410071)) (node (lf 139100905971885) (lf 1008905279020417076) (lf 139100905971885) (lf 139100905971885)) (node (lf 1013431976714764448) (lf 1022439171270885398) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178773) (lf 8191201126827155750932) (lf 3178773) (lf 3178773))) (node (node (lf 1826967) (lf 1135033558861054054) (lf 1826967) (lf 1826967)) (node (lf 14698537163) (lf 1117005965339246650) (lf 14698537163) (lf 14698537163)) (node (lf 893003) (lf 1022424879364341808) (lf 893003) (lf 893003)) (node (lf 3473723) (lf 8191201130125690634266) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1613957) (lf 9060139013) (lf 999890383050244134) (lf 1613957)) (node (lf 11611234443) (lf 119855223881756) (lf 11611234443) (lf 11611234443)) (node (lf 122610110882003) (lf 1135024762298269782) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056437) (lf 6936669403027247153164) (lf 2056437) (lf 2056437))) (node (node (lf 5435957263) (lf 131950321729582) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447573) (lf 1116991671687872558) (lf 103916265447573) (lf 103916265447573)) (node (lf 2072797) (lf 1022401787338113038) (lf 2072797) (lf 2072797)) (node (lf 2056315) (lf 8117459183229922230286) (lf 2056315) (lf 2056315))) (node (node (lf 14564139161) (lf 1135020364721520718) (lf 14564139161) (lf 14564139161)) (node (lf 14161600707) (lf 9150593965840568942644) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 1130525562596212762) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473693) (lf 7969714098252183502870) (lf 3473693) (lf 3473693))) (node (node (lf 15100813457) (lf 136348368355448) (lf 15100813457) (lf 15100813457)) (node (lf 44535523106831) (lf 1080987063388209210) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958091) (lf 1022438074040942648) (lf 1958091) (lf 1958091)) (node (lf 3342673) (lf 6494001599448057430048) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1106053) (lf 117656804573212) (lf 846777890384609336) (lf 1106053)) (node (lf 8707709976289488486564) (lf 1117024657037197340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12691792317210438467608) (lf 8486529217773582450784) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8389599349) (lf 6936768482219049484300) (lf 8389599349) (lf 8389599349))) (node (node (lf 1812127763) (lf 981883680853491717) (lf 1812127763) (lf 1812127763)) (node (lf 31339772813337) (lf 1080981565829988398) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101321431) (lf 1044959917650018318) (lf 15101321431) (lf 15101321431)) (node (lf 8523800687) (lf 8117261028144852451348) (lf 8523800687) (lf 8523800687))) (node (node (lf 33537051025421) (lf 1117012562409111557) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023109831) (lf 8456192054) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 1022438072430329888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375405) (lf 8191201127926667378710) (lf 3375405) (lf 3375405))) (node (node (lf 125905692565667) (lf 3892690972) (lf 125905692565667) (lf 125905692565667)) (node (lf 8781650092016033906830) (lf 8265105228598277226574) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517101) (lf 1022425980218163268) (lf 16980517101) (lf 16980517101)) (node (lf 3514795) (lf 7969822190140798730272) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3359091) (lf 999887084515360800) (lf 155655)) (node (lf 2751782949) (lf 131948911968284) (lf 2751782949) (lf 2751782949)) (node (lf 14430134419) (lf 9298239990318203011150) (lf 14430134419) (lf 14430134419)) (node (lf 16175194319) (lf 1022439175700070488) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033385995) (lf 810742499986800684) (lf 8560280145480326545468) (lf 5033385995)) (node (lf 16174686381) (lf 1135001672419328044) (lf 16174686381) (lf 16174686381)) (node (lf 51133398212635) (lf 1117018060370149476) (lf 51133398212635) (lf 51133398212635)) (node (lf 8523800679) (lf 8117234003248553295886) (lf 8523800679) (lf 8523800679))) (node (node (lf 810731505810817156) (lf 138547391594550) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064504349) (lf 1117024657037197358) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510321745) (lf 1022401787874983958) (lf 6510321745) (lf 6510321745)) (node (lf 3211529) (lf 792714903646765076) (lf 3211529) (lf 3211529))) (node (node (lf 14966595735) (lf 1080989263955099748) (lf 14966595735) (lf 14966595735)) (node (lf 14564270277) (lf 1117018059967332406) (lf 14564270277) (lf 14564270277)) (node (lf 132506789388489) (lf 1022420480646676518) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424567) (lf 747682205907861530) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3506557) (lf 6789194543922755797030) (lf 1597579)) (node (lf 15637749925) (lf 1117005965339246620) (lf 15637749925) (lf 15637749925)) (node (lf 1098999269451923604) (lf 9150611998930776129622) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 974965) (lf 6789068428839538032652) (lf 974965) (lf 974965))) (node (node (lf 774698310208405636) (lf 98959536537605) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661720085) (lf 1008900882987483180) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057755) (lf 1022407284762116108) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775456473) (lf 6125057700878335901710) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972893717) (lf 136347495383045) (lf 5972893717) (lf 5972893717)) (node (lf 1548449) (lf 8486430114392524308532) (lf 1548449) (lf 1548449)) (node (lf 827491) (lf 1022408385213284378) (lf 827491) (lf 827491)) (node (lf 3293461) (lf 891794095449096212) (lf 3293461) (lf 3293461))) (node (node (lf 53328528777241) (lf 126452897923174) (lf 53328528777241) (lf 53328528777241)) (node (lf 14832722117) (lf 1008923970718318650) (lf 14832722117) (lf 14832722117)) (node (lf 909355) (lf 1022438073504071728) (lf 909355) (lf 909355)) (node (lf 3547567) (lf 999883785980477466) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 126452897726469) (lf 8117396151526836600880) (lf 319495)) (node (lf 26941055082509) (lf 1117015860944044060) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881943) (lf 9298167939321234718810) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056439) (lf 8191048000041778364428) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 138547391594542) (lf 3288604689) (lf 3288604689)) (node (lf 6936804533563976614036) (lf 138546787041326) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 69825498701915) (lf 1022408384407977998) (lf 69825498701915) (lf 69825498701915)) (node (lf 1007675) (lf 8117540248023215046670) (lf 1007675) (lf 1007675))) (node (node (lf 50031738724379) (lf 1008923973335646294) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953940559313576148996) (lf 9298185932829023305780) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8707908163813707907236) (lf 1130494776672829472) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244321) (lf 6789194535126662774806) (lf 3244321) (lf 3244321))) (node (node (lf 12013838499) (lf 138547525828732) (lf 12013838499) (lf 12013838499)) (node (lf 52232104501263) (lf 1135032458745249850) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056395) (lf 1022424880169648188) (lf 2056395) (lf 2056395)) (node (lf 3178841) (lf 7969741125347505913888) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1646727) (lf 125353386082332) (lf 972878680488017976) (lf 1646727)) (node (lf 8707709976289488437388) (lf 136347898544156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711885015) (lf 1026943868799320160) (lf 16711885015) (lf 16711885015)) (node (lf 8389566517) (lf 8560081960708442816524) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013707411) (lf 1035926879402246196) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289750265880) (lf 1008926169741606958) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14967070927) (lf 1130491477332590612) (lf 14967070927) (lf 14967070927)) (node (lf 8523849825) (lf 6493974571253223391252) (lf 8523849825) (lf 8523849825))) (node (node (lf 33537319477269) (lf 119855828156506) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466157489772093574) (lf 1135020364117164086) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498697) (lf 1044959918857977888) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408175) (lf 999881586957221910) (lf 3408175) (lf 3408175))) (node (node (lf 6641602578041397330052) (lf 123151745138716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12396644407632502259728) (lf 9150548944137946316878) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941733) (lf 1130524465903140932) (lf 1941733) (lf 1941733)) (node (lf 3457381) (lf 7305757417884556427296) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 8191345248612301635616) (lf 548875)) (node (lf 3288670245) (lf 113254932627484) (lf 3288670245) (lf 3288670245)) (node (lf 14564352149) (lf 1135020364251758670) (lf 14564352149) (lf 14564352149)) (node (lf 7584161873) (lf 1130525567025397852) (lf 7584161873) (lf 7584161873))) (node (node (lf 13624254603) (lf 1008900880973791237) (lf 8191246189211708604484) (lf 13624254603)) (node (lf 3691421747) (lf 8265105209906579554348) (lf 3691421747) (lf 3691421747)) (node (lf 104576584816600607743361050) (lf 1080990362862747750) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 7986798647) (lf 675618014800035854) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546404981246148614) (lf 9060728886) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860061) (lf 136347898544174) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332287299617) (lf 1022420479572934678) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326217) (lf 6936804515414115024916) (lf 3326217) (lf 3326217))) (node (node (lf 10403111055) (lf 1135032459483644004) (lf 10403111055) (lf 10403111055)) (node (lf 1663051) (lf 126452293746742) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 124805710479398) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178809) (lf 8117360110635189665818) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 6936804525309719674918) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 1008923970718318620) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52232775721031) (lf 9150621006130030886998) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 8191020978444014092300) (lf 974947) (lf 974947))) (node (node (lf 9961593105863934074886) (lf 8925954094) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 93091568025196665124454420) (lf 1035922480751755308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1567305453124927516) (lf 1130506869958737932) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 136905641238713) (lf 792711605111881742) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268893333) (lf 138547525812282) (lf 10268893333) (lf 10268893333)) (node (lf 12685090993) (lf 8265105214304626065460) (lf 12685090993) (lf 12685090993)) (node (lf 1892579) (lf 1130506870898262042) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 1044916484390387732) (lf 3227927) (lf 3227927))) (node (node (lf 1297089471455658000) (lf 131949851967493) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 129757137682628) (lf 117656200593466) (lf 129757137682628) (lf 129757137682628)) (node (lf 109412288176133264657432618) (lf 1044959919931719728) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3260743) (lf 6125057710773940551712) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 94566925828124) (lf 8117414165925346115632) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 1080989262411497500) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609976533143) (lf 9298194960918998990938) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056419) (lf 6936696424625011425292) (lf 2056419) (lf 2056419))) (node (node (lf 11879456911) (lf 9060728878) (lf 11879456911) (lf 11879456911)) (node (lf 9002857884217955877012) (lf 8456192046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909938767) (lf 1130506870092955662) (lf 52232909938767) (lf 52232909938767)) (node (lf 8389566573) (lf 8117243013746342936596) (lf 8389566573) (lf 8389566573))) (node (node (lf 119857170497674) (lf 1117010363385823237) (lf 119857170497674) (lf 119857170497674)) (node (lf 1876165) (lf 9298239976024551850036) (lf 1876165) (lf 1876165)) (node (lf 108203214782563847118798918) (lf 1022420480244023328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178789) (lf 828744800177422358) (lf 3178789) (lf 3178789))) (node (node (lf 1351717) (lf 1008900880973791260) (lf 1351717) (lf 1351717)) (node (lf 131406606491847) (lf 126452293746746) (lf 131406606491847) (lf 131406606491847)) (node (lf 1941613) (lf 138001326407740) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 6936768493214165762080) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1646725) (lf 131948911755271) (lf 8191345261806441168952) (lf 1646725)) (node (lf 11142328842320922066958) (lf 94566456082476) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 123709622509721) (lf 1035951068054077536) (lf 123709622509721) (lf 123709622509721)) (node (lf 2040053) (lf 8117414146134136815628) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 98964502642693) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 119855223881774) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051153) (lf 1022418280415428628) (lf 53332690051153) (lf 53332690051153)) (node (lf 8389599345) (lf 720657309608706068) (lf 8389599345) (lf 8389599345))) (node (node (lf 51131384602653) (lf 1035951066443415557) (lf 51131384602653) (lf 51131384602653)) (node (lf 5436416071) (lf 1135024762163740726) (lf 5436416071) (lf 5436416071)) (node (lf 66527500754985) (lf 1022418281489170468) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522863) (lf 6493974574551758274586) (lf 3522863) (lf 3522863))) (node (node (lf 8412526040113757855876) (lf 136347495284764) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12396716473473078722576) (lf 8855419053356566134862) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941677) (lf 1022435875957178438) (lf 1941677) (lf 1941677)) (node (lf 3424615) (lf 8191201133424225517600) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 7305658340891777351716) (lf 1204357)) (node (lf 7046832169) (lf 138546787074076) (lf 7046832169) (lf 7046832169)) (node (lf 14564237461) (lf 9298140915524447191126) (lf 14564237461) (lf 14564237461)) (node (lf 132507192074417) (lf 6493893502061884063756) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7453250302387237781643) (lf 1035922481221517356) (lf 999917870841004112) (lf 7453250302387237781643)) (node (lf 3959840787) (lf 8265123224305089069100) (lf 3959840787) (lf 3959840787)) (node (lf 121510733439131) (lf 9298276037806919712880) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 6125039686479826386958) (lf 16577781975) (lf 16577781975))) (node (node (lf 963853893275631750) (lf 123151745236997) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570745373) (lf 1080962874132054068) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025179297) (lf 124804636737558) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211535) (lf 8191183112428646236180) (lf 3211535) (lf 3211535))) (node (node (lf 14966546575) (lf 1080990361923141637) (lf 14966546575) (lf 14966546575)) (node (lf 1663171) (lf 136347898544182) (lf 1663171) (lf 1663171)) (node (lf 9150634525732254580904) (lf 1022439172344627238) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309881) (lf 8117396139432208695322) (lf 3309881) (lf 3309881)))) (node (node (node (lf 565253) (lf 3539327) (lf 8117414160427787976742) (lf 565253)) (node (lf 3959808043) (lf 1008926169741606940) (lf 3959808043) (lf 3959808043)) (node (lf 47834326425623) (lf 9298239994716249522262) (lf 47834326425623) (lf 47834326425623)) (node (lf 811059) (lf 5903651734897633214476) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 125353251864622) (lf 1187857) (lf 1187857)) (node (lf 103915996995749) (lf 9298276000423524368428) (lf 103915996995749) (lf 103915996995749)) (node (lf 16980353243) (lf 1022438071088152588) (lf 16980353243) (lf 16980353243)) (node (lf 1121531563521802424) (lf 828740402130911246) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416393365) (lf 1008919575289135182) (lf 12416393365) (lf 12416393365)) (node (lf 103366442483872) (lf 9298140896832749518900) (lf 103366442483872) (lf 103366442483872)) (node (lf 57731139018789) (lf 137999044706330) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244315) (lf 8117261029244364079126) (lf 3244315) (lf 3244315))) (node (node (lf 15100813465) (lf 1135043453861691397) (lf 15100813465) (lf 15100813465)) (node (lf 1062970471896088716) (lf 1135026961187029050) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1941707) (lf 1022425979412856888) (lf 1941707) (lf 1941707)) (node (lf 3178833) (lf 738678305187987488) (lf 3178833) (lf 3178833)))) (node (node (node (lf 598033) (lf 3892543493) (lf 999895880608383024) (lf 598033)) (node (lf 103915728511117) (lf 1080990361923141660) (lf 103915728511117) (lf 103915728511117)) (node (lf 9076770979996205891734) (lf 1080983765792981082) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859763) (lf 8191075021639542636556) (lf 1859763) (lf 1859763))) (node (node (lf 792721505079378060) (lf 98964972453940) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11437512781245968695334) (lf 1135020364117164078) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 123710025195735) (lf 1022435872199081998) (lf 123710025195735) (lf 123710025195735)) (node (lf 1139548161054703836) (lf 6493947549655459119124) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51129505521691) (lf 1135024762902249558) (lf 51129505521691) (lf 51129505521691)) (node (lf 98530627489893313900199942) (lf 1135006070600597556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 1022425977802244128) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326245) (lf 7305757412386998288406) (lf 3326245) (lf 3326245))) (node (node (lf 88255274378863047984037892) (lf 1135001672419213340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 999912930287337614) (lf 1135043453861691450) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389501029) (lf 1130524465366270012) (lf 8389501029) (lf 8389501029)) (node (lf 3490139) (lf 8191147090228696973344) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1384601) (lf 138546786828293) (lf 8191246184813662093372) (lf 1384601)) (node (lf 62125695688749) (lf 810742499382820908) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101272217) (lf 9298276029010826690656) (lf 15101272217) (lf 15101272217)) (node (lf 16980549813) (lf 8191246158425383026700) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 113258757996598) (lf 1220629) (lf 1220629)) (node (lf 1116994424494424216) (lf 1117015860944044078) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510338137) (lf 1022425976996937748) (lf 6510338137) (lf 6510338137)) (node (lf 14167666970339759226976) (lf 6125057704176870785044) (lf 14167666970339759226976) (lf 14167666970339759226976))) (node (node (lf 51131384569869) (lf 1135030259721961477) (lf 51131384569869) (lf 51131384569869)) (node (lf 5973286981) (lf 1117012562409111606) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404901) (lf 1022425978070679588) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260721) (lf 7969714100451206758426) (lf 3260721) (lf 3260721))) (node (node (lf 88858040197222780681601030) (lf 1008905279020367900) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839151123) (lf 8412724217184495861838) (lf 5839151123) (lf 5839151123)) (node (lf 7584210991) (lf 1130525565549002822) (lf 7584210991) (lf 7584210991)) (node (lf 3309929) (lf 7969876233336327274528) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 8191246169420499304480) (lf 286725)) (node (lf 126455112851590) (lf 98964502642716) (lf 126455112851590) (lf 126455112851590)) (node (lf 1728659) (lf 1026933973194670158) (lf 1728659) (lf 1728659)) (node (lf 8523735087) (lf 138003608223824) (lf 8523735087) (lf 8523735087))) (node (node (lf 1006739467) (lf 9060728860) (lf 8191327249606954909756) (lf 1006739467)) (node (lf 11879686313) (lf 1008900880973905964) (lf 11879686313) (lf 11879686313)) (node (lf 9150593986187843141784) (lf 9298240002412830916708) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8523817079) (lf 8191345237617185357836) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268876947) (lf 131950321729590) (lf 10268876947) (lf 10268876947)) (node (lf 11585104749883086422042) (lf 1117019159478976558) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332555800657) (lf 1022439171136667668) (lf 53332555800657) (lf 53332555800657)) (node (lf 3547567) (lf 8117315071340380995604) (lf 3547567) (lf 3547567))) (node (node (lf 14966595739) (lf 1035953265466703877) (lf 14966595739) (lf 14966595739)) (node (lf 13490512069) (lf 1117015860944044086) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915977) (lf 1044959919126413348) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473717) (lf 6494001596149522546714) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335431) (lf 3416479) (lf 882795692287361060) (lf 1335431)) (node (lf 15637749927) (lf 1026933971449659420) (lf 15637749927) (lf 15637749927)) (node (lf 990910679371776148) (lf 9150593984532266614870) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132507124990128) (lf 6051198665889813790732) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 9731940491) (lf 1135001673158066220) (lf 9731940491) (lf 9731940491)) (node (lf 33538930286629) (lf 8855446056262632734764) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224362949183415074970) (lf 1022398488668962828) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8120901689) (lf 7969714093854136991758) (lf 8120901689) (lf 8120901689))) (node (node (lf 5972893719) (lf 126452763508794) (lf 5972893719) (lf 5972893719)) (node (lf 138551150149804) (lf 1080962874132086836) (lf 138551150149804) (lf 138551150149804)) (node (lf 123709958095008) (lf 1044959918186889238) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195157) (lf 882786896194338836) (lf 3195157) (lf 3195157))) (node (node (lf 1826959) (lf 1135033558995271782) (lf 1826959) (lf 1826959)) (node (lf 13893197963) (lf 1135020364117164090) (lf 13893197963) (lf 13893197963)) (node (lf 892971) (lf 1022425978875985968) (lf 892971) (lf 892971)) (node (lf 3506491) (lf 891797393983979546) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 113258757996549) (lf 8117540261217354580006) (lf 1105927)) (node (lf 94569476931722) (lf 1026943867054456860) (lf 94569476931722) (lf 94569476931722)) (node (lf 119311441748119) (lf 8486511200076538052698) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007267) (lf 693631313797922828) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 136347495284741) (lf 2214731789) (lf 2214731789)) (node (lf 101716973625493) (lf 98964502642734) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 1022405085873045518) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 972855590743834638) (lf 1024123) (lf 1024123))) (node (node (lf 7969822190145161576596) (lf 1135020364855738446) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8338874188302428700867) (lf 9298167918430513791028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 1044959918455324698) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490077) (lf 8117288050842128351254) (lf 3490077) (lf 3490077))) (node (node (lf 2617548835) (lf 136348502573176) (lf 2617548835) (lf 2617548835)) (node (lf 52232238784527) (lf 1117015860944044090) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958059) (lf 1022439173552586808) (lf 1958059) (lf 1958059)) (node (lf 3424599) (lf 6789149504627947126816) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1187975) (lf 123151744991237) (lf 7969840217733447778360) (lf 1187975)) (node (lf 8707655931444491223180) (lf 1135039055815114780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12691900407449987383320) (lf 8855464099248444571744) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8121131109) (lf 792710505600253964) (lf 8121131109) (lf 8121131109))) (node (node (lf 5570224147) (lf 1026919680013271092) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136309) (lf 1117010363385823278) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101321423) (lf 1022399588717477908) (lf 15101321423) (lf 15101321423)) (node (lf 14093884496544902529118) (lf 8191048004439824875540) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 51129237069837) (lf 1135026961187028997) (lf 51129237069837) (lf 51129237069837)) (node (lf 7896134315035445444742) (lf 1008919572671742006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 1130524463487221792) (lf 1908841) (lf 1908841)) (node (lf 3440941) (lf 882787995705966614) (lf 3440941) (lf 3440941))) (node (node (lf 99517413531813) (lf 113254932529180) (lf 99517413531813) (lf 99517413531813)) (node (lf 62127843434569) (lf 8412679181188222074958) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974509) (lf 124807723745348) (lf 1974509) (lf 1974509)) (node (lf 3375461) (lf 8117396142730743578656) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548871) (lf 3391859) (lf 1044923081460154400) (lf 548871)) (node (lf 3288670247) (lf 136347495350300) (lf 3288670247) (lf 3288670247)) (node (lf 14698569923) (lf 1080977168723214414) (lf 14698569923) (lf 14698569923)) (node (lf 16040911055) (lf 1130525566756962392) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 94566925910060) (lf 8560289152679581302844) (lf 9597722763)) (node (lf 16174686377) (lf 94566456180780) (lf 16174686377) (lf 16174686377)) (node (lf 104576584825608357357961290) (lf 1135032458879664228) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523800663) (lf 8191020979543525720078) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 138547525812278) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 1135039055815114798) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555735073) (lf 1022405086409916438) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227913) (lf 8117360107336654782484) (lf 3227913) (lf 3227913))) (node (node (lf 1319055) (lf 1117018059967332357) (lf 1319055) (lf 1319055)) (node (lf 15638012101) (lf 125352782102582) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388457) (lf 1130506871703568422) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473719) (lf 8117315074638915878938) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335443) (lf 3539325) (lf 792724799251415078) (lf 1335443)) (node (lf 12416589993) (lf 1135020364117164060) (lf 12416589993) (lf 12416589993)) (node (lf 1098999269854576788) (lf 9298185951520720978006) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 958563) (lf 6936642381429482881036) (lf 958563) (lf 958563))) (node (node (lf 1171471) (lf 98964972404782) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 9150611975841031946284) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555816989) (lf 1022408384273760268) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775456441) (lf 6936723447322287325198) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3825475609) (lf 136348502523962) (lf 3825475609) (lf 3825475609)) (node (lf 1515697) (lf 9298086853637220974644) (lf 1515697) (lf 1515697)) (node (lf 843875) (lf 1022413882771505178) (lf 843875) (lf 843875)) (node (lf 3326229) (lf 8191246162823429537812) (lf 3326229) (lf 3326229))) (node (node (lf 1297054836503805968) (lf 1135039055815114757) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14832722061) (lf 1080981565829988410) (lf 14832722061) (lf 14832722061)) (node (lf 811083) (lf 1130524464560963632) (lf 811083) (lf 811083)) (node (lf 3227973) (lf 1044919782925271066) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 131950455947269) (lf 8191183127821809025072) (lf 581639)) (node (lf 33538124849165) (lf 1135030259721961500) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311441649815) (lf 1008926171754922074) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023651) (lf 6125039685380314759180) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 138547525812270) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424759972) (lf 8456159278) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690001999) (lf 1022413881966198798) (lf 53332690001999) (lf 53332690001999)) (node (lf 2072827) (lf 5903633724897170210836) (lf 2072827) (lf 2072827))) (node (node (lf 10404368996933625331722) (lf 1026938371845161046) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1614019) (lf 1026919679543509044) (lf 1614019) (lf 1614019)) (node (lf 9003074083391570215076) (lf 1022413883174158368) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277089) (lf 7231916392896497319958) (lf 3277089) (lf 3277089))) (node (node (lf 12013854883) (lf 94561087356956) (lf 12013854883) (lf 12013854883)) (node (lf 100949364644900102929465414) (lf 125352782102586) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056363) (lf 1022425979681292348) (lf 2056363) (lf 2056363)) (node (lf 3227993) (lf 8117315077937450762272) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1187973) (lf 126450682527749) (lf 990893079265935416) (lf 1187973)) (node (lf 26941189316623) (lf 138546921832476) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564384921) (lf 8855473106447699329120) (lf 14564384921) (lf 14564384921)) (node (lf 7852564533) (lf 6936804511016068513804) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 1116991671687872517) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289616048152) (lf 1080983764853276718) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14967038159) (lf 1022407285298987028) (lf 14967038159) (lf 14967038159)) (node (lf 8523817073) (lf 6789122476433113088020) (lf 8523817073) (lf 8523817073))) (node (node (lf 51129505521685) (lf 1026943867054456837) (lf 51129505521685) (lf 51129505521685)) (node (lf 8486466157489704943750) (lf 113258154016822) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498665) (lf 1022408385884373028) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440943) (lf 8117540252421261557782) (lf 3440943) (lf 3440943))) (node (node (lf 8412490009117514285188) (lf 125351036829724) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12396716465226540187664) (lf 9298122896727891165262) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 15906676909) (lf 1022439174357893188) (lf 15906676909) (lf 15906676909)) (node (lf 3539301) (lf 846764696245076000) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 8560280130087163756576) (lf 286739)) (node (lf 3825541157) (lf 123151745237020) (lf 3825541157) (lf 3825541157)) (node (lf 14832836805) (lf 8265123247394833252438) (lf 14832836805) (lf 14832836805)) (node (lf 7584161841) (lf 1044959922884509788) (lf 7584161841) (lf 7584161841))) (node (node (lf 10403045515) (lf 1008900883457245228) (lf 990900775847329862) (lf 10403045515)) (node (lf 3959857203) (lf 8412679162496524402732) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825607806998102042) (lf 9298276032309361573990) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986667575) (lf 5903651735997144842254) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044238889312262) (lf 113258757996602) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 33538661785629) (lf 138546921832494) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510288929) (lf 1130506870629826582) (lf 6510288929) (lf 6510288929)) (node (lf 3195149) (lf 828743700665794580) (lf 3195149) (lf 3195149))) (node (node (lf 1269911) (lf 125352782102533) (lf 1269911) (lf 1269911)) (node (lf 5302214723) (lf 1135039055815114806) (lf 5302214723) (lf 5302214723)) (node (lf 9150666052579048063176) (lf 137999850012710) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211577) (lf 8560081968405024210970) (lf 3211577) (lf 3211577)))) (node (node (node (lf 106501) (lf 3441023) (lf 7969822193439333613606) (lf 106501)) (node (lf 1400875) (lf 1117010363385823260) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 9298194958719975735382) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 5682272791614206427148) (lf 974931) (lf 974931))) (node (node (lf 13892722831) (lf 117656804573230) (lf 13892722831) (lf 13892722831)) (node (lf 103916265447603) (lf 9150666019036560490540) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101305051) (lf 1022424876948422668) (lf 15101305051) (lf 15101305051)) (node (lf 136904835801273) (lf 7969786151448175050766) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416393367) (lf 8926511162) (lf 12416393367) (lf 12416393367)) (node (lf 12685090977) (lf 9298122882434240004148) (lf 12685090977) (lf 12685090977)) (node (lf 1859779) (lf 1022424877887946778) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 8191345242015231868948) (lf 3277079) (lf 3277079))) (node (node (lf 1297089471455625232) (lf 131950321844336) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 120959836651660) (lf 1008926169741606970) (lf 120959836651660) (lf 120959836651660)) (node (lf 1958125) (lf 1022420481854636088) (lf 1958125) (lf 1958125)) (node (lf 3342663) (lf 6493992592248802672672) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 98959536390151) (lf 8191201142220318539824) (lf 1630343)) (node (lf 97318390292621) (lf 1117018059967332380) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798002144061571270) (lf 1035947769519194202) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056403) (lf 720652911562194956) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 98959670804485) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424645268) (lf 981897974504865838) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825364451415) (lf 1022424877082640398) (lf 69825364451415) (lf 69825364451415)) (node (lf 8389369917) (lf 8191029990041315360788) (lf 8389369917) (lf 8389369917))) (node (node (lf 18143888236565) (lf 1117010364392734806) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 1080962875072053300) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1130506871300915232) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195173) (lf 7969822184643240591382) (lf 3195173) (lf 3195173))) (node (node (lf 55528357437477) (lf 1026915279751708700) (lf 55528357437477) (lf 55528357437477)) (node (lf 122609439662223) (lf 1117024657037197370) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584194661) (lf 1022435875286089788) (lf 7584194661) (lf 7584194661)) (node (lf 3391835) (lf 792721500716531744) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253521) (lf 136347495137285) (lf 8117450201319434911804) (lf 1253521)) (node (lf 1450033) (lf 810742494819418156) (lf 1450033) (lf 1450033)) (node (lf 136903762043033) (lf 9150666047623862812768) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712114357) (lf 8191201122429109239820) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013756563) (lf 98964973010996) (lf 12013756563) (lf 12013756563)) (node (lf 136901614280873) (lf 1026943867054456878) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510338141) (lf 1022420479438716948) (lf 6510338141) (lf 6510338141)) (node (lf 8389599329) (lf 7969714097152671875092) (lf 8389599329) (lf 8389599329))) (node (node (lf 33537050976269) (lf 1035951068658057312) (lf 33537050976269) (lf 33537050976269)) (node (lf 5973286983) (lf 117656200593462) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642341) (lf 1022420480512458788) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178801) (lf 6789122479731647971354) (lf 3178801) (lf 3178801))) (node (node (lf 1368103) (lf 138546786975772) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 9150566958536455831630) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 1022438074980466758) (lf 7584211047) (lf 7584211047)) (node (lf 3457383) (lf 8560136014899087638560) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 792723699739787300) (lf 1335429)) (node (lf 7046897705) (lf 8456192028) (lf 7046897705) (lf 7046897705)) (node (lf 16443449493) (lf 981902374967394390) (lf 16443449493) (lf 16443449493)) (node (lf 132507057856689) (lf 6936615359831718608908) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1155085) (lf 1116987273641295877) (lf 999920069864292432) (lf 1155085)) (node (lf 12148170915) (lf 8412697176895033917484) (lf 12148170915) (lf 12148170915)) (node (lf 121510733373595) (lf 1117024657439916144) (lf 121510733373595) (lf 121510733373595)) (node (lf 2039929) (lf 6493974567954688507918) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 123154362794042) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 1135006070465806388) (lf 12685058221) (lf 12685058221)) (node (lf 123709890961569) (lf 137998776270870) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244303) (lf 846758099175309332) (lf 3244303) (lf 3244303))) (node (node (lf 1826971) (lf 1080990363466727526) (lf 1826971) (lf 1826971)) (node (lf 1794251) (lf 138546921832502) (lf 1794251) (lf 1794251)) (node (lf 9150666052579047833768) (lf 1044959919260631078) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3359035) (lf 846761397710192666) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3244417) (lf 8191201136722760400934) (lf 1155205)) (node (lf 3959775267) (lf 1080983764853276700) (lf 3959775267) (lf 3959775267)) (node (lf 52232641372183) (lf 1080981566769725526) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 6125012663782550487052) (lf 679987) (lf 679987))) (node (node (lf 1140973581) (lf 126450682675205) (lf 1140973581) (lf 1140973581)) (node (lf 103915996995733) (lf 1116987274044571692) (lf 103915996995733) (lf 103915996995733)) (node (lf 1843421) (lf 1044959917515800588) (lf 1843421) (lf 1843421)) (node (lf 9187586568371679461560) (lf 846754800640425998) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563877013) (lf 1026933973664432206) (lf 14563877013) (lf 14563877013)) (node (lf 4765294659) (lf 981883683269722164) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 1022435873004388378) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277083) (lf 6493974572352735019030) (lf 3277083) (lf 3277083))) (node (node (lf 1319057) (lf 1135043454465704056) (lf 1319057) (lf 1319057)) (node (lf 129757137633420) (lf 119855223881786) (lf 129757137633420) (lf 129757137633420)) (node (lf 1941675) (lf 124806918438968) (lf 1941675) (lf 1941675)) (node (lf 3244369) (lf 7969732118148251156512) (lf 3244369) (lf 3244369)))) (node (node (node (lf 335897) (lf 9060171804) (lf 8117540266714912718896) (lf 335897)) (node (lf 130304007577741) (lf 1117019159478976540) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798002144061472918) (lf 9298276025712291807322) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1728691) (lf 6125057699778824273932) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 98965106671668) (lf 1204243) (lf 1204243)) (node (lf 11437512781245968695318) (lf 113258154016814) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123710025195727) (lf 1022438071222370318) (lf 123710025195727) (lf 123710025195727)) (node (lf 1139548161054703804) (lf 6789095454835348815892) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15944730714125) (lf 117656670683222) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768226848774) (lf 123151745237046) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 124805307826208) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162407) (lf 846759198686937110) (lf 3162407) (lf 3162407))) (node (node (lf 88255274414891845003001860) (lf 94566456066076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1071970524325265550) (lf 136347898544186) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7315693613) (lf 999902478013808700) (lf 7315693613) (lf 7315693613)) (node (lf 3539291) (lf 8560081971703559094304) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646745) (lf 138547391594524) (lf 972880879511273532) (lf 1646745)) (node (lf 11215841098488869093392) (lf 1008900880973873196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711885001) (lf 1117015861346893920) (lf 16711885001) (lf 16711885001)) (node (lf 2007269) (lf 972854491232206860) (lf 2007269) (lf 2007269))) (node (node (lf 83417800140907063963435012) (lf 123154362794038) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104750433446281258) (lf 1135030259721961518) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332690018337) (lf 124804502519828) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260675) (lf 7231862348601457147924) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663780156267462668) (lf 1135030260326170720) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7047028805) (lf 1135026961187029046) (lf 7047028805) (lf 7047028805)) (node (lf 136904835916005) (lf 124805576261668) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309873) (lf 8117288053041151606810) (lf 3309873) (lf 3309873))) (node (node (lf 88859811120682653817520134) (lf 1035926877187244060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107586627) (lf 8855446074954330406990) (lf 6107586627) (lf 6107586627)) (node (lf 8523735143) (lf 1044959921408114758) (lf 8523735143) (lf 8523735143)) (node (lf 3359083) (lf 8191237162221244547104) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 972865486348484640) (lf 548869)) (node (lf 126455045701766) (lf 113254932594716) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698602707) (lf 1035941172449427534) (lf 14698602707) (lf 14698602707)) (node (lf 7449731119) (lf 127558583386192) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812045835) (lf 94566925844524) (lf 8560262131081817030716) (lf 1812045835)) (node (lf 132503030833321) (lf 1026915279751823404) (lf 132503030833321) (lf 132503030833321)) (node (lf 1794139) (lf 1080989263351119972) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 5903624714399380570126) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147925139) (lf 136348368306230) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 1135033558256893998) (lf 1548349) (lf 1548349)) (node (lf 6510321753) (lf 1130525562193559572) (lf 6510321753) (lf 6510321753)) (node (lf 3383707) (lf 8191102047635353419796) (lf 3383707) (lf 3383707))) (node (node (lf 10805764239) (lf 1035953267547095140) (lf 10805764239) (lf 10805764239)) (node (lf 14564270279) (lf 1135030259721961526) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915945) (lf 1022413883576811558) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522869) (lf 6789149501329412243482) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3441021) (lf 8117450188125295378468) (lf 1204363)) (node (lf 11879653541) (lf 1035941170838618140) (lf 11879653541) (lf 11879653541)) (node (lf 1098999269854691476) (lf 9298167937122211463254) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 132507124957360) (lf 6124985642184786214924) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 11610988683) (lf 94566456066053) (lf 11610988683) (lf 11610988683)) (node (lf 33538930286613) (lf 9150593961442522431532) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956382669815962) (lf 1022401787203895308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66527500640313) (lf 8117288046444081840142) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214797333) (lf 131948912001029) (lf 2214797333) (lf 2214797333)) (node (lf 1548473) (lf 1135006070465839156) (lf 1548473) (lf 1548473)) (node (lf 123709958062240) (lf 1022405086678351898) (lf 123709958062240) (lf 123709958062240)) (node (lf 3227925) (lf 8117450179329202356244) (lf 3227925) (lf 3227925))) (node (node (lf 999887088542466190) (lf 126452293746693) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14698504387) (lf 113258154016826) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 124806381568048) (lf 909411) (lf 909411)) (node (lf 3522875) (lf 972862187813601306) (lf 3522875) (lf 3522875)))) (node (node (node (lf 122887) (lf 117656804573189) (lf 8191345251910836518950) (lf 122887)) (node (lf 1417261) (lf 1035951066443415580) (lf 1417261) (lf 1417261)) (node (lf 122610110881991) (lf 8855446081551400173658) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007251) (lf 7969687071156861091852) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 136348368306222) (lf 3288473613) (lf 3288473613)) (node (lf 134702591025317) (lf 123151745204270) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332690034775) (lf 1130491476929937422) (lf 53332690034775) (lf 53332690034775)) (node (lf 1040507) (lf 990869989521752078) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 113258624172110) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1008905281033994292) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 1022407286104293408) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178785) (lf 8191075027137100775446) (lf 3178785) (lf 3178785))) (node (node (lf 11208532131) (lf 138546921832453) (lf 11208532131) (lf 11208532131)) (node (lf 52232104534087) (lf 1135030259721961530) (lf 52232104534087) (lf 52232104534087)) (node (lf 1859787) (lf 1130525564609478712) (lf 1859787) (lf 1859787)) (node (lf 3473751) (lf 6936723457217891975200) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1253511) (lf 123151744991239) (lf 8191201146618365050936) (lf 1253511)) (node (lf 8707709976289488486540) (lf 131949851967516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101272279) (lf 9150612004428334268512) (lf 15101272279) (lf 15101272279)) (node (lf 8121131061) (lf 8117360102938608271372) (lf 8121131061) (lf 8121131061))) (node (node (lf 10134659219) (lf 1035926877187244037) (lf 10134659219) (lf 10134659219)) (node (lf 11511025036863824265240) (lf 1135024762163740718) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610245099727) (lf 1022401787740766228) (lf 122610245099727) (lf 122610245099727)) (node (lf 8523849849) (lf 6051252713483388846100) (lf 8523849849) (lf 8523849849))) (node (node (lf 51131384569883) (lf 1135026961925505114) (lf 51131384569883) (lf 51131384569883)) (node (lf 8486430125394151096454) (lf 1080977167783411766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243941) (lf 1022439171941974048) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457325) (lf 972859988790345750) (lf 3457325) (lf 3457325))) (node (node (lf 125905692598437) (lf 117653515911196) (lf 125905692598437) (lf 125905692598437)) (node (lf 62127843434513) (lf 8486466157483194499150) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177901) (lf 1022435875822960708) (lf 16175177901) (lf 16175177901)) (node (lf 3391845) (lf 8191183119025716002848) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 8117540257918819696672) (lf 155659)) (node (lf 3825541159) (lf 138546787041308) (lf 3825541159) (lf 3825541159)) (node (lf 14698569875) (lf 9298276019115222040654) (lf 14698569875) (lf 14698569875)) (node (lf 1974385) (lf 1044959922616074328) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 94566925942828) (lf 891820483728162884) (lf 10403029131)) (node (lf 16174686353) (lf 927836089694666796) (lf 16174686353) (lf 16174686353)) (node (lf 104576584825608357357961242) (lf 9150666050922397696102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523800631) (lf 6124994650483552600078) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632912558071889926) (lf 8456159237) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 33539064438813) (lf 131949851967534) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321697) (lf 1130491477466808342) (lf 6510321697) (lf 6510321697)) (node (lf 3260681) (lf 8191147083631627206676) (lf 3260681) (lf 3260681))) (node (node (lf 14966595727) (lf 1135032458745249797) (lf 14966595727) (lf 14966595727)) (node (lf 15638143177) (lf 1117019159478976566) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899561) (lf 1022424878693253158) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506487) (lf 6936768489915630878746) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597587) (lf 3359103) (lf 8191147093527231856678) (lf 1597587)) (node (lf 15637815465) (lf 113258154016796) (lf 15637815465) (lf 15637815465)) (node (lf 1761367) (lf 1026938371241181270) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 666609716033650700) (lf 958547) (lf 958547))) (node (node (lf 9961448974183116652550) (lf 8925921326) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337364) (lf 9298185928430976794668) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725718605853) (lf 1022418279878557708) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775325369) (lf 7305658328797149446158) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972959257) (lf 138546787074053) (lf 5972959257) (lf 5972959257)) (node (lf 1515681) (lf 927840487741177908) (lf 1515681) (lf 1515681)) (node (lf 811075) (lf 1022418280818081818) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 972858889278717972) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164750401552) (lf 1135039056419192944) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14832672909) (lf 1117010363385823290) (lf 14832672909) (lf 14832672909)) (node (lf 811051) (lf 1022439173015715888) (lf 811051) (lf 811051)) (node (lf 3342661) (lf 8191345245313766752282) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1171591) (lf 138547525812229) (lf 8560118009296671146032) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 123153758814236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 135804250415255) (lf 1026940570264436826) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023635) (lf 6493974566855176880140) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 8456093701) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759956) (lf 123151745237038) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825498701911) (lf 1022418280012775438) (lf 69825498701911) (lf 69825498701911)) (node (lf 2056411) (lf 6789077440436839301140) (lf 2056411) (lf 2056411))) (node (node (lf 14698111123) (lf 1035945571099918422) (lf 14698111123) (lf 14698111123)) (node (lf 15369543875) (lf 9298194940028278063156) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 1022418281220735008) (lf 1892455) (lf 1892455)) (node (lf 3293473) (lf 792716003158392854) (lf 3293473) (lf 3293473))) (node (node (lf 12013887651) (lf 810742494416699420) (lf 12013887651) (lf 12013887651)) (node (lf 100949364644899552838074382) (lf 1117019159478976570) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1663147) (lf 1130512370738184252) (lf 1663147) (lf 1663147)) (node (lf 3277145) (lf 8191102054232423186464) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1253509) (lf 126452897726492) (lf 999900278654894136) (lf 1253509)) (node (lf 11142328842871013457958) (lf 1116987273641312300) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 123709622509769) (lf 9150621011627589025888) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980582645) (lf 8117396131735627300876) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403111059) (lf 1135006070465789957) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 1117012562409111598) (lf 12416622761) (lf 12416622761)) (node (lf 1008928926708973774) (lf 1022408384810631188) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 8523817057) (lf 6936696429023057936404) (lf 8523817057) (lf 8523817057))) (node (node (lf 33537319477261) (lf 1026943869269082208) (lf 33537319477261) (lf 33537319477261)) (node (lf 1646665) (lf 1008923970718318646) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 747687706351681572) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457327) (lf 8191345243114743496726) (lf 3457327) (lf 3457327))) (node (node (lf 8412526037914533249156) (lf 126450682675228) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12396716473473078771728) (lf 963883578411368526) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2072813) (lf 1044959921273897028) (lf 2072813) (lf 2072813)) (node (lf 3359079) (lf 7969840204539308245024) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 6789149506826970382372) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 131948912001052) (lf 7046766629) (lf 7046766629)) (node (lf 16443482329) (lf 8855419057754612645974) (lf 16443482329) (lf 16443482329)) (node (lf 62129454063665) (lf 1044959923018727518) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476885643) (lf 1026915281966759980) (lf 8191345269503022563398) (lf 11476885643)) (node (lf 3959873587) (lf 9298122878036193493036) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350227) (lf 1117019159881777254) (lf 122610379350227) (lf 122610379350227)) (node (lf 16712130791) (lf 6125012664882062114830) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429659287) (lf 117656804573242) (lf 14429659287) (lf 14429659287)) (node (lf 68723570810925) (lf 98959939256372) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510223393) (lf 1022424877619511318) (lf 6510223393) (lf 6510223393)) (node (lf 3244301) (lf 7969822183543728963604) (lf 3244301) (lf 3244301))) (node (node (lf 14966546583) (lf 125353252077668) (lf 14966546583) (lf 14966546583)) (node (lf 6107553867) (lf 131949851967542) (lf 6107553867) (lf 6107553867)) (node (lf 9150666052579048063144) (lf 1022435873809694758) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227961) (lf 6936804518712649908250) (lf 3227961) (lf 3227961)))) (node (node (node (lf 172037) (lf 3473791) (lf 8560118003799113007142) (lf 172037)) (node (lf 3154485291) (lf 1135024762163740700) (lf 3154485291) (lf 3154485291)) (node (lf 48934106488855) (lf 1035945570495938646) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 5903633720499123699724) (lf 974899) (lf 974899))) (node (node (lf 13892706443) (lf 123154228576302) (lf 13892706443) (lf 13892706443)) (node (lf 101716973740197) (lf 9298239971626505338924) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101305051) (lf 124803965648908) (lf 15101305051) (lf 15101305051)) (node (lf 1121531563521933528) (lf 8117360104038119899150) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14563877015) (lf 9060728890) (lf 14563877015) (lf 14563877015)) (node (lf 12685025441) (lf 963869284760207412) (lf 12685025441) (lf 12685025441)) (node (lf 1859747) (lf 1022425977399590938) (lf 1859747) (lf 1859747)) (node (lf 3293463) (lf 5903651740395191353366) (lf 3293463) (lf 3293463))) (node (node (lf 10625756950164750401552) (lf 131949851967495) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 129755929673868) (lf 1080983764853276730) (lf 129755929673868) (lf 129755929673868)) (node (lf 1941731) (lf 1130506872911527992) (lf 1941731) (lf 1941731)) (node (lf 3408207) (lf 6789140497428692369440) (lf 3408207) (lf 3408207)))) (node (node (node (lf 204817) (lf 98965106622492) (lf 972874282441506864) (lf 204817)) (node (lf 103915728511141) (lf 1135032458745249820) (lf 103915728511141) (lf 103915728511141)) (node (lf 8191327264458147414166) (lf 9150666044325327929434) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056371) (lf 7969714092754625363980) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 98964972421172) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 1008919572671741998) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364451407) (lf 1022425976594284558) (lf 69825364451407) (lf 69825364451407)) (node (lf 114852565098911132447113276) (lf 5903651739295679725588) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 18143888236557) (lf 1135024762163740677) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687899719) (lf 9298276004821570879540) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563297027211302) (lf 1022424878290599968) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227941) (lf 8117396137233185439766) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 1080958476085461020) (lf 55528894341157) (lf 55528894341157)) (node (lf 131405532684431) (lf 1135039055815114810) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389533805) (lf 1130522266342981692) (lf 8389533805) (lf 8389533805)) (node (lf 3440987) (lf 7969786161343779700768) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384593) (lf 136347495137287) (lf 7969885255928744820796) (lf 1384593)) (node (lf 26941189365801) (lf 8264952087519248678956) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101272265) (lf 9298240000213807661152) (lf 15101272265) (lf 15101272265)) (node (lf 16980549861) (lf 8117450174931155845132) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 3892756485) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 1035951066443415598) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051105) (lf 1130506870495608852) (lf 53332690051105) (lf 53332690051105)) (node (lf 8389533793) (lf 8117288049742616723476) (lf 8389533793) (lf 8389533793))) (node (node (lf 51129237020685) (lf 1080987064797626464) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047028807) (lf 1008926169741606966) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738601) (lf 1130506871569350692) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211569) (lf 6936696432321592819738) (lf 3211569) (lf 3211569))) (node (node (lf 56628540153895) (lf 8456093724) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107619411) (lf 9298140911126400680014) (lf 6107619411) (lf 6107619411)) (node (lf 8523751535) (lf 1130524466037358662) (lf 8523751535) (lf 8523751535)) (node (lf 3506535) (lf 7305793446681575456800) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 8117360116132747804708) (lf 1597573)) (node (lf 11342766245) (lf 963883575726948380) (lf 11342766245) (lf 11342766245)) (node (lf 14832672917) (lf 8412724221582542372950) (lf 14832672917) (lf 14832672917)) (node (lf 132507124990184) (lf 8117206980551277395980) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 80999653353768227677749252) (lf 1116987274514333740) (lf 1044957166320730192) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 9298140892434703007788) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956933029675210) (lf 1135039055949430896) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121131065) (lf 6936696425724523053070) (lf 8121131065) (lf 8121131065))) (node (node (lf 1677910037) (lf 125351036928005) (lf 1677910037) (lf 1677910037)) (node (lf 16980091061) (lf 98964502659124) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095064) (lf 1022435872735952918) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293455) (lf 7969840197942238478356) (lf 3293455) (lf 3293455))) (node (node (lf 1237135) (lf 1117019159478976517) (lf 1237135) (lf 1237135)) (node (lf 1663115) (lf 1008919572671742010) (lf 1663115) (lf 1663115)) (node (lf 9150666052578913616040) (lf 1022418282294476848) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391803) (lf 7969840201240773361690) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1220741) (lf 9060073477) (lf 972868784883367974) (lf 1220741)) (node (lf 3959775243) (lf 1117012562409111580) (lf 3959775243) (lf 3959775243)) (node (lf 103367511432038939215151174) (lf 9298276023513268551766) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395718072385586) (lf 6493947545257412608012) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731791) (lf 126452763508782) (lf 2214731791) (lf 2214731791)) (node (lf 99517816152213) (lf 1135001672554086444) (lf 99517816152213) (lf 99517816152213)) (node (lf 16980386013) (lf 1022398488803180558) (lf 16980386013) (lf 16980386013)) (node (lf 1121531562716496056) (lf 8117414147233648443406) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12416458905) (lf 1117005965339246597) (lf 12416458905) (lf 12416458905)) (node (lf 13356277955) (lf 8412724202890844700724) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 1022438072027676698) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375389) (lf 6789122477532624715798) (lf 3375389) (lf 3375389))) (node (node (lf 1843361) (lf 1135043454599921784) (lf 1843361) (lf 1843361)) (node (lf 1695823) (lf 1026943867054456890) (lf 1695823) (lf 1695823)) (node (lf 1958115) (lf 138001057972280) (lf 1958115) (lf 1958115)) (node (lf 3260753) (lf 8117306070738196004896) (lf 3260753) (lf 3260753)))) (node (node (node (lf 598041) (lf 113254932381701) (lf 8191345257408394657840) (lf 598041)) (node (lf 103915460010125) (lf 1135033558256893980) (lf 103915460010125) (lf 103915460010125)) (node (lf 9076798001593970114710) (lf 1117012562812010586) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 6936723446222775697420) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 927840488210939956) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 981902372551442478) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321435) (lf 1022439170734014478) (lf 15101321435) (lf 15101321435)) (node (lf 1139548161054572732) (lf 6936669407425293664276) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 33537051025429) (lf 117656804900950) (lf 33537051025429) (lf 33537051025429)) (node (lf 127008023060679) (lf 131948912001078) (lf 127008023060679) (lf 127008023060679)) (node (lf 8781695141208057757862) (lf 137999447359520) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227943) (lf 7969840199041750106134) (lf 3227943) (lf 3227943))) (node (node (lf 95119098552483) (lf 98959536537628) (lf 95119098552483) (lf 95119098552483)) (node (lf 1071978770998050958) (lf 138546921832506) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389500973) (lf 1130525564877914172) (lf 8389500973) (lf 8389500973)) (node (lf 3342685) (lf 6936804522011184791584) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1646761) (lf 138547525812252) (lf 990895278289190972) (lf 1646761)) (node (lf 91882494582086001678942224) (lf 1026915279751790636) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711884953) (lf 1135030259856408672) (lf 16711884953) (lf 16711884953)) (node (lf 16443547829) (lf 990868890010124300) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182728842672787832836) (lf 125353251864630) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11585104750433446281242) (lf 123153758814254) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6510338129) (lf 137998642053140) (lf 6510338129) (lf 6510338129)) (node (lf 3416479) (lf 8117306064141126238228) (lf 3416479) (lf 3416479))) (node (node (lf 10805797015) (lf 1135030260460388448) (lf 10805797015) (lf 10805797015)) (node (lf 5973352521) (lf 119855223881782) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803303) (lf 137999715794980) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326257) (lf 8191075029336124031002) (lf 3326257) (lf 3326257))) (node (node (lf 92370185240710) (lf 1080962874132037660) (lf 92370185240710) (lf 92370185240710)) (node (lf 1761491) (lf 9150593980134220103758) (lf 1761491) (lf 1761491)) (node (lf 7449927759) (lf 124809065988176) (lf 7449927759) (lf 7449927759)) (node (lf 3391851) (lf 891800692518862880) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 990879885126402080) (lf 90119)) (node (lf 1384489) (lf 123151745204252) (lf 1384489) (lf 1384489)) (node (lf 14430134467) (lf 9150666037728258162766) (lf 14430134467) (lf 14430134467)) (node (lf 16175194343) (lf 1022438076188426328) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812062219) (lf 810742499852582956) (lf 8191345264005464424508) (lf 1812062219)) (node (lf 11879686289) (lf 1080958476085575724) (lf 11879686289) (lf 11879686289)) (node (lf 52233044189211) (lf 9298276031209849946212) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147447) (lf 666610815545278478) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147957909) (lf 138546787041285) (lf 12147957909) (lf 12147957909)) (node (lf 33539064504365) (lf 126452293746734) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555800609) (lf 1044959918052671508) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178761) (lf 6936768486617095995412) (lf 3178761) (lf 3178761))) (node (node (lf 1319063) (lf 1035953267681312868) (lf 1319063) (lf 1319063)) (node (lf 15638012103) (lf 123153758814262) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803301) (lf 1022418281623388198) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408183) (lf 7305658335394219212826) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3473789) (lf 990882084149657636) (lf 1335435)) (node (lf 12416524453) (lf 1080977167783411740) (lf 12416524453) (lf 12416524453)) (node (lf 1098997070428668052) (lf 1008923972731666518) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 132506990739632) (lf 6493920523659648335884) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 11611021453) (lf 94566926499884) (lf 11611021453) (lf 11611021453)) (node (lf 31339638464533) (lf 9298167914032467279916) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 1022405085738827788) (lf 1810525) (lf 1810525)) (node (lf 113643491687329514818043960) (lf 8191075022739054264334) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3825410069) (lf 131950455947322) (lf 3825410069) (lf 3825410069)) (node (lf 1548465) (lf 98964502691892) (lf 1548465) (lf 1548465)) (node (lf 123709823844512) (lf 1022407285701640218) (lf 123709823844512) (lf 123709823844512)) (node (lf 3277077) (lf 8191237155624174780436) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 126452763705446) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 981902372551442490) (lf 14698504331) (lf 14698504331)) (node (lf 909387) (lf 1022435874480783408) (lf 909387) (lf 909387)) (node (lf 3350935) (lf 990876586591518746) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 125353386082309) (lf 828759093828583472) (lf 188423)) (node (lf 33538393350181) (lf 1080987063388209180) (lf 33538393350181) (lf 33538393350181)) (node (lf 135804653084887) (lf 9150593986731289870426) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007219) (lf 8117261023746805940236) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 138546786975749) (lf 5435957261) (lf 5435957261)) (node (lf 103915996881045) (lf 131948911968302) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332690034767) (lf 1022407284896333838) (lf 53332690034767) (lf 53332690034767)) (node (lf 1007707) (lf 999877188910710798) (lf 1007707) (lf 1007707))) (node (node (lf 50029725442067) (lf 113258758389838) (lf 50029725442067) (lf 50029725442067)) (node (lf 1459205866317692932) (lf 8486529193584326639668) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9003074085041039229092) (lf 1022408385615937568) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211553) (lf 7231862349700968775702) (lf 3211553) (lf 3211553))) (node (node (lf 11476967587) (lf 138547391611004) (lf 11476967587) (lf 11476967587)) (node (lf 43435743043599) (lf 123153758814266) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859755) (lf 1044959920468590648) (lf 1859755) (lf 1859755)) (node (lf 3490135) (lf 747685504442744864) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384583) (lf 123154362794012) (lf 8560136028093227171896) (lf 1384583)) (node (lf 8707709974640019669132) (lf 1135043453861691420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564384969) (lf 9298185957018279116896) (lf 14564384969) (lf 14564384969)) (node (lf 8389566565) (lf 8191147079233580695564) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403094675) (lf 1035926879268028468) (lf 10403094675) (lf 10403094675)) (node (lf 94300641405253634983526424) (lf 117656200593454) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14967070935) (lf 1022405086275698708) (lf 14967070935) (lf 14967070935)) (node (lf 8523849841) (lf 6125039689778361270292) (lf 8523849841) (lf 8523849841))) (node (node (lf 18143888187405) (lf 119855693938778) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466154191170060422) (lf 1117005965339246646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 1130525562998865952) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522861) (lf 990874387568263190) (lf 3522861) (lf 3522861))) (node (node (lf 125906229502117) (lf 119852807602204) (lf 125906229502117) (lf 125906229502117)) (node (lf 12396716473473078771784) (lf 8855401038958056620110) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16980484325) (lf 1022438074846249028) (lf 16980484325) (lf 16980484325)) (node (lf 3424613) (lf 7231970441589584003104) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286731) (lf 3473779) (lf 8191327234213792120864) (lf 286731)) (node (lf 7046766631) (lf 8456159260) (lf 7046766631) (lf 7046766631)) (node (lf 14832836819) (lf 1117005965742243918) (lf 14832836819) (lf 14832836819)) (node (lf 62129722695761) (lf 1022439175968505948) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476770955) (lf 94567060160556) (lf 7969885260326791331908) (lf 11476770955)) (node (lf 1466419) (lf 8043744281021662281772) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 9298240003512342544486) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986798679) (lf 7305586271203111387150) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777027746147745798) (lf 8926511158) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 68723570860077) (lf 1135043453861691438) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510288977) (lf 1022407285433204758) (lf 6510288977) (lf 6510288977)) (node (lf 3293449) (lf 8560081965106489327636) (lf 3293449) (lf 3293449))) (node (node (lf 1826977) (lf 1135032459349426276) (lf 1826977) (lf 1826977)) (node (lf 1044953874296258756) (lf 1135033558256894006) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136905372803273) (lf 1022425978204897318) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522871) (lf 792718202181648410) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 3383707) (lf 8560081975002093977638) (lf 1597603)) (node (lf 15637881001) (lf 981902372551442460) (lf 15637881001) (lf 15637881001)) (node (lf 48934106587159) (lf 8855473100950141190230) (lf 48934106587159) (lf 48934106587159)) (node (lf 958515) (lf 8117234002149041668108) (lf 958515) (lf 958515))) (node (node (lf 9961593089371192508422) (lf 3892690949) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93091568007182266614972436) (lf 1026915281496997932) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725987057693) (lf 1022420478901846028) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905641238745) (lf 747675608838094862) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5973155865) (lf 138547391594554) (lf 5973155865) (lf 5973155865)) (node (lf 1450145) (lf 8043744285419708792884) (lf 1450145) (lf 1450145)) (node (lf 1876195) (lf 1022420479841370138) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 990873288056635412) (lf 3211543) (lf 3211543))) (node (node (lf 1297089471455658008) (lf 1135039056553410672) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 15906611341) (lf 1135024762163740730) (lf 15906611341) (lf 15906611341)) (node (lf 614443) (lf 1130525564072607792) (lf 614443) (lf 614443)) (node (lf 3162439) (lf 8560280126788628873242) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 9060728837) (lf 846773492338098224) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 1035953265466703900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 135804653068487) (lf 8855473103149164445786) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023603) (lf 6789122472035066576908) (lf 2023603) (lf 2023603))) (node (node (lf 9731956877) (lf 8926511150) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 138546787074094) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825498701903) (lf 1022420479036063758) (lf 69825498701903) (lf 69825498701903)) (node (lf 2072701) (lf 7969669061156398088212) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 1080981567373705302) (lf 14698111115) (lf 14698111115)) (node (lf 1646789) (lf 1035926878798266420) (lf 1646789) (lf 1646789)) (node (lf 57731273252903) (lf 1130504672277626912) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326241) (lf 8191147084731138834454) (lf 3326241) (lf 3326241))) (node (node (lf 8338730055520019054755) (lf 94561892663324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 122609439695047) (lf 1135033558256894010) (lf 122609439695047) (lf 122609439695047)) (node (lf 9224444023323630321834) (lf 124807186874428) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3342681) (lf 6789194540624220913696) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1384581) (lf 131948911755269) (lf 8117540271112959230008) (lf 1384581)) (node (lf 11142328842871013457934) (lf 1135001672419229740) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 136904298930391) (lf 9298194964217533874272) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712114405) (lf 7969840193544191967244) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 1135006071070359604) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 1135026961187029038) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 1022413882368851988) (lf 1843297) (lf 1843297)) (node (lf 8523751521) (lf 7305631310497920057364) (lf 8523751521) (lf 8523751521))) (node (node (lf 51129505521677) (lf 1026943869403299936) (lf 51129505521677) (lf 51129505521677)) (node (lf 4899528773) (lf 1035945568885194806) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243881) (lf 1022413883442593828) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506479) (lf 6125039693076896153626) (lf 3506479) (lf 3506479))) (node (node (lf 8412526040113556504708) (lf 131948911902748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 101553901350691461298454544) (lf 8265123242996786741326) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980484269) (lf 124807857963078) (lf 16980484269) (lf 16980484269)) (node (lf 3408231) (lf 8117414157129253093408) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 6936723459416915230756) (lf 1138821)) (node (lf 3825606697) (lf 136347495383068) (lf 3825606697) (lf 3825606697)) (node (lf 14832836757) (lf 9150566962934502342742) (lf 14832836757) (lf 14832836757)) (node (lf 7583965233) (lf 5903597691702104670220) (lf 7583965233) (lf 7583965233))) (node (node (lf 13624369291) (lf 1035922479140667397) (lf 990910671452045392) (lf 13624369291)) (node (lf 3959840803) (lf 963864886713696300) (lf 3959840803) (lf 3959840803)) (node (lf 122610379350171) (lf 1135033558391292006) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712130775) (lf 8117261024846317568014) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 119855827861562) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 1008905279020384308) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025212121) (lf 1022425977131155478) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162383) (lf 8117396136133673811988) (lf 3162383) (lf 3162383))) (node (node (lf 1269903) (lf 125353386295396) (lf 1269903) (lf 1269903)) (node (lf 1695947) (lf 1135043453861691446) (lf 1695947) (lf 1695947)) (node (lf 8855486620552901755048) (lf 1022438072832983078) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277113) (lf 828746999200677914) (lf 3277113) (lf 3277113)))) (node (node (node (lf 303109) (lf 3506559) (lf 846767994779959334) (lf 303109)) (node (lf 3959791659) (lf 117656200593436) (lf 3959791659) (lf 3959791659)) (node (lf 52232641470487) (lf 9150666042126304673878) (lf 52232641470487) (lf 52232641470487)) (node (lf 811091) (lf 8117243009348296425484) (lf 811091) (lf 811091))) (node (node (lf 927820697673220230) (lf 123154362794030) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973740181) (lf 1080958477025542188) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810651) (lf 1022435872064864268) (lf 1810651) (lf 1810651)) (node (lf 1121531563521933496) (lf 7305739393590442262542) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805780629) (lf 963883579015348302) (lf 10805780629) (lf 10805780629)) (node (lf 12416589985) (lf 8265123228703135580212) (lf 12416589985) (lf 12416589985)) (node (lf 1876069) (lf 124804905173018) (lf 1876069) (lf 1876069)) (node (lf 3162395) (lf 6125012669280108625942) (lf 3162395) (lf 3162395))) (node (node (lf 1319065) (lf 131950456062064) (lf 1319065) (lf 1319065)) (node (lf 129757137682572) (lf 1117012562409111610) (lf 129757137682572) (lf 129757137682572)) (node (lf 2056429) (lf 1022424879901212728) (lf 2056429) (lf 2056429)) (node (lf 3457359) (lf 6936714450018637217824) (lf 3457359) (lf 3457359)))) (node (node (node (lf 335889) (lf 9060139036) (lf 990888681219424304) (lf 335889)) (node (lf 97318390243469) (lf 125352782102556) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798002144061571222) (lf 9298239996915272777818) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859795) (lf 8117288045344570212364) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 98959939239941) (lf 11879587985) (lf 11879587985)) (node (lf 30239992635415) (lf 1117005965339246638) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825364418639) (lf 124804099866638) (lf 69825364418639) (lf 69825364418639)) (node (lf 139104664395965) (lf 6125012668180596998164) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537319477275) (lf 1135024762768031830) (lf 33537319477275) (lf 33537319477275)) (node (lf 56630687948871) (lf 1116991672091082804) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 1130511269347491872) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260709) (lf 8560117995003019984918) (lf 3260709) (lf 3260709))) (node (node (lf 88253503491431971867082756) (lf 1116987273641295900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1071978770998051014) (lf 131949851967546) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584194605) (lf 1022438074309378108) (lf 7584194605) (lf 7584194605)) (node (lf 3473755) (lf 8117360113933724549152) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646737) (lf 136348502523932) (lf 8117459208518689669180) (lf 1646737)) (node (lf 26941189365777) (lf 9297969755648862617644) (lf 26941189365777) (lf 26941189365777)) (node (lf 16711950553) (lf 1080987064327864416) (lf 16711950553) (lf 16711950553)) (node (lf 2072821) (lf 8191237151226128269324) (lf 2072821) (lf 2072821))) (node (node (lf 7748434236364146507923) (lf 8925954102) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 1080987063388209198) (lf 16711622809) (lf 16711622809)) (node (lf 53332690018385) (lf 1022424877485293588) (lf 53332690018385) (lf 53332690018385)) (node (lf 8121098337) (lf 8191075026037589147668) (lf 8121098337) (lf 8121098337))) (node (node (lf 51131384569877) (lf 1080987064931844192) (lf 51131384569877) (lf 51131384569877)) (node (lf 5436416069) (lf 1080983764853276726) (lf 5436416069) (lf 5436416069)) (node (lf 108807751488355205353373736) (lf 1022424878559035428) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244337) (lf 720660608143589402) (lf 3244337) (lf 3244337))) (node (node (lf 56628540203047) (lf 98959939239964) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839151171) (lf 981897976920883278) (lf 5839151171) (lf 5839151171)) (node (lf 7584211023) (lf 1022439174492110918) (lf 7584211023) (lf 7584211023)) (node (lf 3539303) (lf 882793493264105504) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 6936804524210208047140) (lf 1138823)) (node (lf 11879653543) (lf 981897974504865820) (lf 11879653543) (lf 11879653543)) (node (lf 16443482261) (lf 8486511197877514797142) (lf 16443482261) (lf 16443482261)) (node (lf 1085498367919587504) (lf 5682263784414951669772) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9887580933094851559428) (lf 1135001672419213317) (lf 8191345279398627213400) (lf 9887580933094851559428)) (node (lf 98968060313746) (lf 981879285223211052) (lf 98968060313746) (lf 98968060313746)) (node (lf 9224371956933029675162) (lf 1135043453995942008) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121032793) (lf 7305631307199385174030) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214797335) (lf 125353251864634) (lf 2214797335) (lf 2214797335)) (node (lf 16980091053) (lf 981883680853540916) (lf 16980091053) (lf 16980091053)) (node (lf 1013431976714764448) (lf 1022438071759241238) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326223) (lf 8117414150532183326740) (lf 3326223) (lf 3326223))) (node (node (lf 14966513807) (lf 1135033558256893957) (lf 14966513807) (lf 14966513807)) (node (lf 13893198019) (lf 1080977167783411770) (lf 13893198019) (lf 13893198019)) (node (lf 893027) (lf 1022420481317765168) (lf 893027) (lf 893027)) (node (lf 3440955) (lf 8117414153830718210074) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1351813) (lf 98965106622469) (lf 990883183661285414) (lf 1351813)) (node (lf 11611234467) (lf 1135026961187029020) (lf 11611234467) (lf 11611234467)) (node (lf 103367511432038389123694614) (lf 1117010363788755030) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023669) (lf 6789095450437302304780) (lf 2023669) (lf 2023669))) (node (node (lf 3288473615) (lf 131948911902725) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447589) (lf 1026919677798285358) (lf 103916265447589) (lf 103916265447589)) (node (lf 16980386013) (lf 1022399588314824718) (lf 16980386013) (lf 16980386013)) (node (lf 1121530463204868280) (lf 8191201123528620867598) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14563942553) (lf 1135020364117164037) (lf 14563942553) (lf 14563942553)) (node (lf 13624729795) (lf 8855446060660679245876) (lf 13624729795) (lf 13624729795)) (node (lf 107598382910851810972958756) (lf 1022439171539320858) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3440925) (lf 720658409120333846) (lf 3440925) (lf 3440925))) (node (node (lf 15100813465) (lf 136347898544133) (lf 15100813465) (lf 15100813465)) (node (lf 52232238784583) (lf 1035951066443415610) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056431) (lf 1022435875017654328) (lf 2056431) (lf 2056431)) (node (lf 3293521) (lf 8191093047033168429088) (lf 3293521) (lf 3293521)))) (node (node (node (lf 79791760605869320014184452) (lf 113258757996572) (lf 8560289146082511536176) (lf 79791760605869320014184452)) (node (lf 6936768500368374268044) (lf 126452293746716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1777753) (lf 1135026961321525338) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 8117315066942334484492) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 927840488345157684) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 1008923970718318638) (lf 1515577) (lf 1515577)) (node (lf 123710025162959) (lf 1130525561790906382) (lf 123710025162959) (lf 123710025162959)) (node (lf 1139548160517701820) (lf 693635711844433940) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 51129237069845) (lf 1008926172358901850) (lf 51129237069845) (lf 51129237069845)) (node (lf 118211393151171) (lf 138546787074102) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076843046387410583718) (lf 1022435873407041568) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260711) (lf 8117414151631694954518) (lf 3260711) (lf 3260711))) (node (node (lf 99517413499043) (lf 3624255516) (lf 99517413499043) (lf 99517413499043)) (node (lf 1071978770998018190) (lf 8043744299713359953998) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175177957) (lf 1044959920737026108) (lf 16175177957) (lf 16175177957)) (node (lf 3318163) (lf 828750297735561248) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7379454317793767374980) (lf 8455946245) (lf 999902477678149692) (lf 7379454317793767374980)) (node (lf 11216124826914795094032) (lf 1135001672419295276) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136904298930377) (lf 1035953267077333092) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007221) (lf 1044912086343876620) (lf 2007221) (lf 2007221))) (node (node (lf 10182836929063844724740) (lf 126450682740741) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104750433446215706) (lf 1117018059967332398) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 53332689952801) (lf 1022435872601735188) (lf 53332689952801) (lf 53332689952801)) (node (lf 3482023) (lf 6789149498030877360148) (lf 3482023) (lf 3482023))) (node (node (lf 10805797007) (lf 123154228822112) (lf 10805797007) (lf 10805797007)) (node (lf 7047094345) (lf 1026943867054456886) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 1022435873675477028) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375413) (lf 738675006653104154) (lf 3375413) (lf 3375413))) (node (node (lf 1035920284480454790) (lf 1116991671687872540) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1794259) (lf 9298167932724164952142) (lf 1794259) (lf 1794259)) (node (lf 7449927727) (lf 124809334456400) (lf 7449927727) (lf 7449927727)) (node (lf 3441003) (lf 7969885240535582031904) (lf 3441003) (lf 3441003)))))))
set_option maxRecDepth 524288 in
private def p29531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc1fa80d107b62c4c1a985ff0f8b1a3c21e87c50aa111ce3668c5f0b9216fc8b284c7098a304462083d707ba11cc06890e6998b264436089c90902450a360cb490afa16442b181f10a52264436685c90b7e3314240846f19d233f48a1868b0d8217242df804d00a6268c1ed85fb0dc6453c4a14d0d903a1c4a67ec959228533a62618ce909a613544ac8beb00fe33d606883dc99d3130c4b28c1900fe135c06883dd17e933165a4859113221b342e485bf19d231244b28cc50986133c2668bf518320f7423980d100fd33a65a4857d132233a46378cf508e6309426986890bf62f1413986c105122a9c57d8237220a07dc5c24cf592fa450a674cb490afa13242df85c90d8207c4294856319ea33164c881f10a6e2d242c8916322ca33142be86cd0b9216fc0ff802f22ce13b41b38d74998b16448b186b30afa1b3434d916709da457c1e981a106ce00bc19e9143023604ec32a832721de33f428a8d4f198a34346a48ce91aae083402280c105aa00d41bb910299fb195432082cd1ba236f468d8d931afa33f415482d51635459e2399142a2cb380c28a8d66a2c704fc8b0c0d700fd457e2e485bf07ae35d60d183da99eb1324026805313460f6c2fd868912861b8c41a88070fe644b42348958969316fc5a4861e910f0c3c185888696931904324832b0d6d07c62df81f10b0e18724c8c5bf12db163c30e41f183e20cac5a441f183e2190432486b70b22163c35c8b4912da263c4c89142969316fc31141f19692161c0f84b498c92190435a81410d6d07c68af85bf0c462d2417b86490c821ae4240813f02760a2432a8641059a35d4036807903e233d41858315150935d65a586e9167933d632a8641059a36d46a98cf51ba235d428a82a716792d262df915f0c4601b403c86550c9219045e482f70d7204ec1668b4905122ab40f883071aea36d41538cf492db0a348a886e912d9457e2df914a92db11f4146847712da25bc03f515d8ea61c223c3d0af0f0d1c3602f870d0f99456e02f83f122a7454c385515986fa04b4288846322af0fc48aac7cb22a7204c3dd475590261d528a8c995132e01fa8a7c835227644b28a6c14100fd452e1938622a29311a422b47d98d16134c1fa848d0fb21f843d1883705fe16a437151478c061a2c864514589aa2faa8a1c28d051601fa8a0c237061e0bfa215c2ff227e124a211c4230c8a10aa89fc7a50f521f6a886c6cd2219442e365910a8f8720643e1459587fe165289ec7a90f491e2e3c5913b900e1fca89cc3610ab144de867881ea26b0a54899c6c905f544c61fa84c50915444e2959112a25f171432b84a2a25b0d5c2a8512b8bc21b6a894c38b00fd449e2b1861ca24b0e6c1ff84b709451cde40d8736a2471c3402f51218e921e5640987948f331f7c3cc47d188ca1f4288ec5e30c39200640085b0904317941d0911c8dfb1bf4410511f86a20ec23e8c3fd08ad116e41787d088031004201803088ab116c3268454a1fb054c87e511d8c12173a1d1c3a3073e00c22aac52b0aa9446e111821d0a8d4466298853503fd1fee36a85b1103e20bc3fd47018e021f6288bc8230fa50e661ce83990061432e86587d2a22b1fc4419479d8a6614d40184771880a139c25246df897e1b7a3b4c52b0b621ff437e87690fde20c4138855507921b8a37fc52b0f3a1e8437e86ff0ed21fbc40082710aaa0f1c2d847038e061dc23b5c76b0fe320643f850a5a14a16c2889c3570aa91f163f988070f894416371910504d944462d887d7100e2002864c6c70472052486486e2a21f08e414a8302a21b19dc25c86d8a21712f433b86d8a0bf185c308905ea213201c3b651078d8a08e413886e3220b1db44038834a2070ba402f87970e1b20143865101867a0d92169c03f043a07140f642c98592191c16950ff80a2087c0fe40a98076096405450fd824a037c07d81af21f71c8c87cc81d0e8d03ae202849e81d303ac074865ca1ef1104223865c9fff43dc7ff8371200943de1b9837d1ff943d601e813900fd43ce0e281ea9fef19fc166433f80a60cfc1cb83629feb3fd41b8836f1fed3fd67fe83771fe943c66ac83711ab5428685090f106ce0cf41d850f187060ec2850c3cf214143be2cc81ed0d5e0b32876c051044201fa875c0e7021143a607381390211439e029838700fd439617c857b03d9402e30986172015438e12e90dca1c3039c1618108a1bf43742f88260a1bb00ec0544753903a1d4a86dc21d00a2071410047af90361eba382c6c30f361e8c3828701103e1f64246848f0c5a168436a50d98d96179c33a86daa1af0bd417b807e8b3f167c36a881f0e0a1e6c40482fb0b5a18f22cfc59f0b4618f417d90d5901a20643cf50d3896642e623b852089b70ffc25986cd09b642e2868c14d029e00c2867c82f0f35433636683ff0939432e37e8830a18f431c64850c9a1620bfa855c5290cd6176c85550c78dd21bb46478c8d218b19b4854c6cb2151430e36585ef0cee0c7c36d50c18a5e151285fc73110261c6a85ec6cd0736128a36fc5ed0dbd42ee17882cca1730e8424e50b78d9a101427283a1094942d60f390b38a5e0d442a550b1906242be411879ca15b0a4c17d50ab83aa1502854c5ed09821b62853c71710361ee2852c8230ff9428e14a8300905b20bc41650a1867e0daa2cac4b90939164e2c9807d0b29) (ReplayFast.packedGroup 6 0x224c44688b89127224c47e89850ffb14ac3fe48938d8600f4020888d8cce1b5425384288ffb17fc348917e8edb1774361803b0082247c45888f7124614a4333823503ee17fc34885530fda1fbc4178823103e1ff43b648879132222c442888d0a5617fc34881f7047245ca3b6c6d50b62129c1c883b883ff007444386c300821514030801b00de22540fe876903fe22ac47188d911ce14a42ec8239052a0bec0fb86910bfe1e8437f88070eda23720ffc06100de006c00e8887112a07f43b486c30082151444985dd03fe22e448f8985046a3dbc29581f70d2217fc3d086ff100e24ec3b6c76d0fe6182413691770aa520362b1861e83ff0074443889511261774148866900c201bc00d81fd0ed21b0c01e80410a5207fc45888bd046e0bec348879b0f3e20bc40c881f101a45f20ffc01d110e225444981d500361774334806100de07f4361803b008208d480b8f6f0f3620bc40f91790daa17040ff501783aa09143b4801d110e00fc49181f70646405a449c03b007e224c144916504c545fe0fb8552910f00ec01f830522e2221c46c8315111945c6144826891ab00f40209170912b235436180410a8a19a447b88fd115a3dbc2ec879b105e207c8bf86d4912719a436180410a8a00f4442888d112a3dbc2ec879b105e207c449517f894e45ba8bec6d50c7a129c1f98671085145ee29487e30efe14f4155856305be1ada449c6d51126129c8b847698a621da28bcc5290fc61d8429e824d22ef158c139861e8ecb201c3b2517188ee108a8b7c03b00820eea856c15b1a4940667b88ee902b639327e1c60907bd3dbe11c90ac9c973dbc725815b1dcd1da62be86950ed13bfe7c28eff02a63f0a7d8ce5b03e609cc1364ef98c12188a72dc57d1adb181c30f49a18ce21ada484c3f509a612323dbc8070f6d202e1198e5102b63dd2119c15302ce39020ffc4a707710076405801d0afa2684030801b007e01bc46481ff121208cc0fb8d6a931f00f401f916e9017396c00e857d1342158c0208545131e14a401e8061003600fc0378023119207fc2ff823312121a440fb8d6d0aa61fbc411880b1df20bc419482c89df315f44d089090d2201042a2898f0a5200f400c801b11de19ac148863d07e619c421386a9053f0a7c32e4233803a15f411989a08fd31b2411c82fa8f070aac3f488070f05396e00e857d134200f401d8061003600fc03788c903fe45c448481f71df2396c80c8fb0a2eb1f9c40c8762a2e300742be89a1119208ce2ff8563008215144c78529007a00fc11988ef0ce60bc416482cf12120c1418d828f0d2207dc450892f0aa608d43649170846700742be89a10bfe158c0208545131e14a401d803f03aa2284144826304d208cc182892f0d920a4c484869103ee45ce2a99171998a0bea8b2c5c30c45441688487a09a9f20641f98d4ea1ab435431e4ea983aa35ca00ec03f003a3aa429889a100c2006c03788c903fe35ac0fb89089d5300742de861f00821514754898ea033059c43d4ea98c86192c35b8ea905122282754c1d505e223ba72ec2091b35255e8b2805e803b19c400e47698c0e156a00ec01d138d1536195861e878f1b14371401d803a2504304861c803b007426784d712f6255c34b846f0d690076300801d12121a341449170803b01042a2898f00c2006c03788a1003a268434a860703fa156a00ec5db002e0ef4030806b016e232400d806f0a9a07fc3b4890900e200741de80610a9a0d9434482350c021b1401d803f03ee0f1c8828247049239723b4c6890bb6232411a86010d8a0c1448481f70dfe44d449743c78d12180436281f71d5240641e387688a8b14bc2a25171807600fc1348305063623bc13186c5046624bc3718293106242bc17d45458cde161c2a2516f85e20b3a8b6c46908a545ae40387e88047008c01d80410b920ed2449c8a70dd2224a8b0c477084d45762fd855087df0fbc8a9c1b31b9b1ef4402874a8e17204c385805e9b6b1f040d687a70e9d362e1f78b49a2a6017a4c8c05f22ba075a239c7e7103220920f8c13300fd008e0f88b4908e6008c2df862313221924320828d2286435c68dc47d0d7133468b188890d7123e63e4872d90361cb246dc48100fd222609e9160804716fc311832700450b5e2fe8691225a1fbc16b85379046202c31e40238b9201342df805307b6014402785910a6e0cac0118dd11b6a33446c58dcd1a260b541e088f88047008c32a8641051207ac1658888911f0f0421a893691132224447831511b52226185830f111120760d68d1b0e611c8e40e8722a2d30c2c541516794f20c2c54551659a1a1c228afc74903691c763bd87df0e39453e46886e9116d451606e810e9803300426284c709922fb2600d14518021344613514589a613545f0510397de135c60950f99836132c5fb50ef899a133c5ef44738b7e11cc3114dbd98fa31242698c248e2743e43894d938d121a445cd4d7d85260a5458d478990321e226bac66b1aaf20646a7c80d0c791f2e40987ca9a931d1438bc81b0e2d346e409874899d333a48a28c1899d3134c26b8bf488e711cc6744cfd8d1217ec22c845709860d4c37191150aa133a6324864106561ae2662d13b0f411b0617b914288e72d242be85910ac607c429489910d9a17242df845f0d82317c4e48c9722c6331463e8473098611a423e8c4109da)) (q (ReplayFast.packedGroup 6 0xc3c89a47118e22207a8ecc70b0e3542ee33990baa3af173413251d5852a0bf28e9c70505f92c8e5918b5106122f52591c31706222c8a8e8c2210405473e5238a630de629828e6c3fd0849472e2f5854aa39308dc17f51c796920faa8e2c08f21b9470e1cd91388abf1a542af51c186c20f5a8b9c57b22e546fe2bd86b4a37b08ac17c455f8af6157a8dbc7010919446e1cd917e8abf15642af85b3223646da8ddc3ff084146e634a857b0d6a1adc22f82f5087a0d4c2ac855f0b6646de0fe81c50a8d46d619e8362a36712dc1ff918722e60d441c68483027610a28bec4bf22f946c623f85830d6946be1fe8420a35b088c0fe51a781d20adc0844805a34e20128d5c3170da946a61a387ad00bd19d62f386750db1469e3808837078d46961c686b8a34719c423d86b8a34312ec28e519f805a0d928cec1410905466e0e090d6a33308bc2cb519788d21ad28cac43d0f861f528c9c77b0e11464609c8108a2e717a48b9518f81d204228c6c7090ef609fa8c5c1e70595462625d8526a30f0ffc25b83510841461639686faa30712ec1a883fd08ca19ec2105181872e447e2f484bb223d45fe2f4911ea2fb17b436c45958b7216528bdc68f106a20cc89d87c3101e10f42b1845f0d7945e625b90cca2ef17a433d917386a243028b7c23922dd45c62f3910aa2df0c4436a913705fd458633b86dca2bb1edc3eb51598bda1b6a8a2c4450905450633b90a8a27312cc24e47fb8d8608e418887faa26319b435b512d845a165a883c39509154396143828300fd4386384877b0501428e2ec86d4a14308e41814f6f846a1fe21ecc5c107b1362e19e836699fb19ac8bd42d78a560b5a49dc6c519f91bfe30286fe9213012c6c5442b8d9210aa449c22721c9167e361859e8f8b14ac3e247d98d921f62444c0cb22b120be347912c9047180c883481b80a6428240cc52b12751b8e36286e2902f05ac449423382d208ca409c6c91edd20460239144901f14ac8ae48098bca45c2403c22b11112016362890890071b248a048018d8e44c23f6c13921c10bfe36482fe8a7714a429d40fb806a03ea2a8c52b0aa1076601b81d883b700dc0ed41d7806e075a1a3c039068d0d2601c8348814300cc050409d8066027204fc033013d04460238110821f011c0874113808e044a086c047021903fe01a80fe815b011405640af808a02ba058c045016107ee02481fa83f301240fc4101806a040207ec03501f91f9636490a286b3012c1ac435b80960d6a2a9c52b0aa51f8641187e48e2320bc38847bd905e1fb200ac80500291d7e402875e8eaf20143ab4779900a1de23d8c8050f791eae40287b08f53204c3d5475d90261d72398c8130e611c9640987248f1f1ea43c747858f521e123b3c7a90ecd1f1e3f087c68e871f843a147f9900e20023f3c819102d1e0640c87808fbb20643f347a78f4e1f723d6c7a70f591f3e3d387ce8f831e9c3e047b38f4e1eca3efc7df0ff11dee3ef877a8eb7206c3ad463d902218f23ffc80f0c791c46404863c8b63200c2d8470f8ffe16c202fc71100bd1c26387805e8e0f1c2402f46fb8e0e017a00ac6fb0029432630190c88f4b1e943d48839078d1f4e41888230fa6124a181c6c906050bf636482fc86031b2418046d58d861b52247c6c7091d124e363849289171b1c245448d8d8e1232248c6c7092114f6294853c8a7f14a429f45418a5215024c7c673131d44be2f18ef8a257178c8b740238d96008a892c6cb225502a606a80a8a23714bc88d510180a6440236fc6cb0dbd1dc6366877081d71b3407550f3843a43ca874c03d21d143ae01e90eaa233023487141fd80a207f2100c05104010816028820486cf014c1b3436b80a60daa1b2c05306c90d8e029836286d3014c1b4420380a2080a0f5c03f03d5128636684a0893f1b3424f44a58d9a129224ec6cd0939128e36684a28b2b1b342ca46dd8d961b720e7c535039d0d0e2998342821300f408440b7809a02da2b0c5310ac1046602781188a8f14bc2a3455f8a62157a2aec5310ab9156e298855a8ab314c42ac41e9807e07a20f6c03f03d907be01f81ee8a9314bc2a4454b8a5e152a36dc6cb0db51b6636586d891fb1b0c47e507b8d9a44922a2c5df0a89405e366912e9f7f014488c4f4d88ee149a6c5c0cd1b153bbe3dd83f09b170dc46c54e93a056411c16a8f4c9c6b0d9c29983410cb9346e71a8ecb02b63cd2204c65d01ee25b2203c407081200c24c2c9851fd6143c7f649858a2a144c83d496d8b8e171404c879c927717ec2a949238c86192c35a491f8bb6075412648fd8d8e1b1462f48f78d2e1824298857d2271239e02984548dc717fc34486e291c719c468d48dd8d121a2c61948db8316068c29248b19162133c2668bea91632ffc26b8c24915722c445548d98d2e19c445ec4690d7122e61fe84269163133c2648bf491572ffc26a8c488d7f19c48b046bd8d7a18fc35f48998a4e225623f88da9127054c0b38e46911b1824443c39707b91fce3f9816b02de38c23f9cf3302ce3a0a3cdcfbf1dee0a9c7f2476d9de23a141e08eee85f73a4c70b815b1d0907fe338847b0d690186304896c803b00740208545007a018400d803f00de07fc33982f1131e0b24147864f0cb607f4182831b0d6e1da42b186c3007a010444385dd0eda08dc17d879b0f4220bc403881f0fe6) (ReplayFast.packedGroup 6 0x109a594c54f16514c86152812701f54c7698e8ded06ee381272ed3211cba360a996c2a9242d4cae096812519fd4ca6891872701f94c9e6978155195d48ae0618085013930c62978535245530a62978531186e30c46145325a64a33cc1518ceaa64b0a941538d72a647373c2888dd2a64308541078d6aa63f00e401b8d76a63b0dfc1bd8de29323070c4c8531ba63605a40ab8ce4a63733cc0a98d2ea633030c0658cb4a62f4bb4524522f8e4648ba98ac035007233da986d30d195e059c679530d82d24c32989ca511a854c4616192b0a61f38142888e0c816f022c05b530d82da328a13ec61504f936166c28db10416366a6c2c219041e3612962c38525894c2e9848d5f1aca13dc6ad5309a61237f427d8e00a613144427f8e08a60f33fc2888cfaa60b35540a98d32a60718348cc53018ff21e8418052ff84d6338297ec6151b514bee0b58d1e94a314bc2988a50a5f3047c0928d1d25de33fa97bc7430f454afe08788f908c1294695f8a510ada15cc52752f58f9a118a979d0eb00ca4aa2977c13125dd4bc638b80ac8e271c4c0d652ef81ca0422958c52f0a6a4ac2976c52f0a6229142b38a42a5d737043528e06a5d34ba4630857318d54ba62b3856d18c54b9e6968d27054e3392972c11f021d4b8e06490e0a5c3009408452dfa5be1a7c3508dbea5bf371c3518e0ca5bb42c44094a518a5e14c452c856714a14b6e05983dc8a0f141c288850b1c0d141e6ff85071bf94b1e96192c6a5b30c0496bc5af09214b562978535045207b2969d2cb1aa94b460a492cf898a4b361fa848ca59714546f152c98a2a3812963cd5b0a1e357a962c5310a6611141b3427d84d609f2961c5130a2a37f2960c285045e187a954c03d25514afe297853114a629842b28a5aa57b20c495dd0af05f94ae6297853100d2019c2cb52b79c2635a40ac816b2556350c683806521d532e695b8cb902ce340295bc16b02de328a95aca450aca291a955ce1302b24aaa94bc70b252d4ace70286171b6105360a7814d0f394ac611381eca207300488152af9a9a35141538ce6a55b37dc70484351a414aae6a18e1302d605bc6838cbb2553039c046879ca54f14bc29892a580f601e42cb52a38c861b62950c7db227a0bf294fc395091d4a7626984c917512e9e5d384cd17654a6e3868460a53304d42258118a52f1d240d9529584420802949c0d521b94a4609b8108a51f15848d68558a51b152c11490c0a51704ec875528981aa0ed225ac39b096a1282943c525037e0704941858f250b189419b86bca507435c03f85910d794a061cd849ca4ff1b944f8527d88d2479a93dc6070afa1872903c5310d32481a93cc427075a1092903c3fd240d189e8a186258c4e16cc312482f8a5620ba93bc611079549d6202845286c30d8434c8452a4e71c2c8af527187361dc2859c67b2165136626c91c2a4df27cc936c67722f942a62f0910a93bb15e4303861c837306e423885248bcf197c85489e90bce27ac333866b13e6277425e9267863a1b722f3d26713e6179c854910b13d149ae3db83caa4cf42a44f4866113e211dc33489dd24ce27bc934c58724b9499e37389f4a15342a44fa5265846e44ca854d0a90dd227ca931c5ed23ed42a632f90a8939708dc4e5526186a215120e2c1c503f942d62f890b4a4bf193c165525d85e21af2907c5650a75431e8638c6a8f1f1ff40fb87f70f1e0b72078c591003a01fa077c0ef01e21abe35786a90cb90cfe1b38363067e483a92dc11901e203bc32e47b38f661c7a92cc0dd01fd0eee2d985c107690ece1dd85b90765495e1d783ab0b9d49560658db507d1494e065915e826704cc11082f8a4a31cb4086524f818600cc02380dd0e0e1c8c926c16701f9492e06f815301f94926359838d0b32152c1efc6b30b36177c2cc43d987b20f7a13ec7090ef609f2923c079090549160398482a487043400981f8a4830e1c1b45179873645e291fc63f0c9a109291ec5b30b820eda91dc13f090530c62b28c308b371acc2cd523986ea1c2a91bc4830ce21a5432e40f381e648d604681508fff44ec3ff523381e61972918c0dd01f948be07d800d01391c6604180af013e343438c521181f64844087522d874213a4252522b844a07b2914c22703d5489e398810ea25301048944add89922b72912c67f0802109a911c4730a75488610582092035487e05f80bd1fa5487604380ae87db032c0608e9a87cf0f9c02c83eca4370df470247df9be236542a78e0c8aef1c243ef8576880f101c22b521981ee00c2137c23904dd362e1c18d8aa42f070c0eb521584ae07aa909c6e914c54846391872ea41f182c2e7520d8c060f1a905c2152245482659f8c6303aa2a8a903c67f0cb948162f79203863e1b6a900c1d50cd614f28ffc5af060547f61858812a3f717bc8fcc6770db547de33c831d0db547d6188830b13f9462e2d186d48cfb19f48c551f3862205248e951dd8dca47728f8c46f23cd47be1cb91c18c1647022afc66f0abd122e2d5848aa3cb19a42ee91e4a3db158c3fe4c8d8d221a1c64651b98cde46e28f5c1490fb147a634a8672a3cf1a5c33951ab8cd246aa339c67305e21ae23c5c69103ee1ff43c582d8a3cb0c5436a51e38a561a446ab51e18dd21bcc64d51dfa3be1bcc3728c76a3bf326c8eec6e918e53dbe3028f6ea16b19ec85a51db846e))) (q (q (ReplayFast.packedGroup 6 0x187a9fdc39527f5509e86a8300a84b177c86042658bca0992980c239060117be2959300864319e42f783210db5508e2f086d881d7139c075542185721972a01d0af28064292a0fc1531e39507601f803d05a1506e0fb8554a82b1b248579414a81350249f1421d843a0802a0cd0cb220d1f9e3f386a688570524215541790262beaa0ad4030a6d4f8e2f193e2a8270d041b15411872e0ed28c2d185021d4fc604a93f0a81f05cc71c540d8a5617f41ca87f8a81700543935409a3f20f6aa03c5c50cb9501614e865ca80716b431c9132869314e41a4540182b6395a9ffcaaf0aca2ac29fec6950ab14fee30287f88ac301440298560a7f307e43af8732a7ef35240d64713810a030c0aa8712a7d314ac9f4429f805a00bc14f53f5892216bc17f52d988b6433c96c53f3819620729f8c0f502a112d626e84b5278e43429f7c45b09214fb60a98f98a7d712442d58d56a7d31a3c6ab476b84da1dac2a941df8536077a9f3c70b24a5077e11f81dea7cb0e2428f53e3872e0eda9f0cf1f1ce2059c7f753df82e605d47f753dd872a124a9edcc830ace323a9ecc16902da38a29ebc5b327ab17041d853d3a7a64f540b593d69f1b3f4473081551f194f5e9ea815f1ee14f5676c81591dd14f4e7eb8f0b02a63e429e8c565192d4f3e2b68c7e812f025c04683b6a79b317460784d1187d4f2e6298c3509a23012946c54b251a07a29e4c3970bc622348fc83b6a4bf0a242f286228a7b18fc92f44a18bb2199c29e440d893e128420683a700614f1e20583a509394f162f883b883bf077c0e75301847217fc3649300a763159c3fe4fb19f621da226cc40509b14cfe2e98565267e4e8e2b287fca4cb0a4c1839264855719ac3d0879f22d61e0429e86a105554d8e2959362a6b304949ac40f18b1e03c291bc531246d24ee295893aa1f7049487d536186de4d82002c04b000938d60298e34912700fc44947a986fa1ea240ec0e110394a7627a9344974f4a745d3524f823e493a924c22f24911e3e348878ea6fb12ec88d51f3895a47ca8d9c67b236543f601a90fca6f30a54932434787020d1a9abc12727614d2e093934a8f3303043cc535381824d5a9a6c12326994cb6104932ca5f304b497c52c18bca4b02926c12524991c6605d8718a4b3048c92c43df871a0f7a2cdc22f0b3506e627081b8a3631a548d851e18dea47828eec6e723b9150e114937c873b08a42a14241873a090200cc10500314d3e1179378a5e30e849a752178412485a915c155245520be2fe882e93bb177c4ee5215844a485290fc0c1243d0fb606683eca2e719bc8b951878cf6461a40cc6891031204608e8810901f1a24407510f8d92443a3f6c03d0fd91dce05f827f25e21dca8fcc08b26a5071610e81c4816f033c05b51b58bda47e21c1c3832369008e2db8022a2030e0c88050f3807e43ca14ec29d27454f0e0b38f10891f052424753c189aa123a8a6c22b22994df61c5937ca77f011c091870a83b3083c29c81c303b1151e3378546a77b182431093bb8b720f722a1c54303d94ee606f812902be03f23d4c4f707860fa21a3c12f0d4a118a005c0390f521c2c0058346a76f03549c753b5a14e0fa29d9c5c30b9a0f829d8c2a702014ebe62586e518914eb62d985c304c14eae14093a98ef21d2a04ac097012a173a9d3c0a300614e9630b8b3ea7470a6c01853a18c120e5c2f185ce8f0f0a5416e878722654e7e2d785a90f6e44ec1e586110aa145f6336917c8e2346ac1488710a73b191432686b8a48b01dc922539b8dd631d29ccc57d0d794e1e9c383b0a72f0c3c50953958dde298a907c5d3241d4e4e18482fca723034c9c7c08d21b94e363738a46a717178c116912907610906052824101314e264588c7ca70f17c486e83b2a70b128c0c1849ca7070d5c2b387c4a46304749185233848a07ba07ac0f524654e060419380a16717a485953818176027a9aac72701fd1c4e389809e8f33021c9aa47298d3e118a134c7290f320baa12fc25f0b7609a2912c04b265100660128021003200ac912537f827e4d429bec5430b314dee0b3922f836a48bc3a3537982821acc17c5377870e0d9a9bac61107e14dce06990dca6e3021404f5345824a4d1240ec11f103a043a9b7c10d05d21cd63cc8734a6db1c8c3a381b4a68b03749a2536b8452439a9b4c3ff093d48e60259238a6cf0064010807e802f005c00f807e858b0b1415a865ca6cb0dc41df83e8a45f343491753638a6e1fbc2aa40e9821219c4074536180960cec8d4460b845e16622adc60b0ab525064a1894122c54d7e1609190a4970494925535d81ea0ffc0a8535b858243a2047c08f0122173a9acc035036a1d1c3a487230e16002407e5357878602ba9aac3c1015d4ca601a9328a6a7033c86e53518076034c03f534f89d212729a6c435021d4d2e06f82a701f51c26384879905c9482e01b8123008e0e0490553498412070c0ed47ab87fa11a43388426800b1eac891800506b14d1e0649296a68b05ac87dc1ad21f603f29a1c087015908ce1198e1f02ae38aa901c5ef0c86480a993d32702da055c6525341886a348a99fc53d267b1f843f75323a672055c99144fb9c1a13ec70a533b81261e7295ad2b514854ce669d85111a6d4cde6ef81571a854cd69928d711b660aa46785333817a335a998c6151ab54cbe32b8643068a) (ReplayFast.packedGroup 6 0x1ea28d9d37d236551963459464a823178ca0852018bb648022cdc38d0b3551de2f091f68e2319a4388541985da50623c1c5db240207543c1546f8bc6187aa33c567190951765728b0506ae2b623f9c7f320223bdc0ba8e5889170a542459414939708e44e554538faa1f6c6ab913d0b5a0c02a1fc5e30c3a4e2c31147e78ac61f9aa0cc2290591499e1838abc8cf319e493341e785120c6c0f393ada75a497aa0bd1370fc915262bc8548a82b0a543f4451f89be147a908c0dd242108fe11f81fca3ff42bc88b91fea7ab1c9491853938c120f6a9bcc3ff24594afe09192be87cb0f941e542dd8092011c16e51278cfe1084212834f224d4aee0a49392a3ff47fc24951c1a45a2ffa852c289285129be2f28ef8901f138c29143fb8bc60e341c493d522390f7ea3484d528310d8629283391df218942dc91c1045e0f7a155c2ab0dca1bb434383612736292c8528c49029229bc40783faa24f041c03f480f8bc61e8489e9473227620e46129469078e2ffc2618609224e203a852c6ed05561b941b0868720f645e40a284c314de0f1c41890af07f529be3018afa87f7443c57d436185561b94375829507f6298ca3a8c57029229bc37286eb0d0e1e843cf913d28e644ec3c48839187251a41b08c0894df443c58543fb85561b941fd8a6f13e650dc11c86030dca0aac51f8687052a1b24a338a2b106a20cc418839522761e24a1f8a5d0c0e277492f8a5513b214a42ed90a494df0fec15586e50d0e12cc26d9415106242bc83d8145221e27ca1fdd37905561b94343830d28ea0fec304925f153a0524a3b8a6e87f751d49bc830d05561b941fd86870d36178c25d945d257620c48578a6f0512497c31285c10c0e4eb42a183b094df2a74a298a6ea5770f1c26192bb19d14de615586e50d0e505ca3d947d0c12497c4ec9379227a20e42718a3f037a14944f984650c0651bc51a547da8ce20c48579135047227caa3dc4b309b6505441890af23aa051483d5417a82e50de304925f0976138c9e454178dca0aaca3a9417227a20e43439436a82f475489a814904722bba86cc4dd09390aae1fd90d90cf2449490282ab0dd61bb4a0b8a47061a2a8a86cc2ab0dd61bb41fd941728f60c24a358a468557498c37586ed07f60aaca0b946b21862a8a155c3fb21b21bac376829526f2505ca3d82ab28d6318aa3dcb3f28d719dc89254178dbe0fee37683faa75f440422c43fba2820c1434386e507f651ac9cd831b154e292c9bc87a122764ebc5ff941718920524a398c2528da158c57d880f09864322407c3970c1247bc1eb8c6f06a6203aa0bd1410dca51ac9d78bff281713a48bc53af860a1b948a0946b07f60c6c5539379227a20e4343860128d20f1ca0593ae86c30ff423284df06c2505c6475477a8e62a5423284df234151ce89e88390f461c041fa84d3078e169c249546b87f651ac27184bb0652148aa35c6e522821a1ca3a9473060a4de418d946b13b151ce372913d107250dea1b947f09764aeaa33ca2b28d228faa1bd13d10721b94674947ca82b28ac3009465078e28d426192bb88ca06f429043fb8dca1bac8a083fb18ea1bac37291412576136c62b8b510cca0c1434382950d92298c0a482fd0f421e7c89d8789282a30e41fe8465286e137c1b08c8ea86f450437286eb052a505ea1f8b0aa82b44f441c879f07ea134ca1b8d56a577450437286eb060a1a1c14a8a630dca1bac60494152576315aa0ac6e5037a0ffc25984dd093e14840a2846505fa42c4a3343fb8dca4504182868728e60fec5a18aa7051244bc525829517fe505495d8c48a82b2ffca0b8601227a20e41e3940b898645e21fdd14107f6182492f832287f71b948a083050d0e0a54a3a9477106620c43c08789215e475489a823d047608e4a3d82e30cca0ab416d9415006a03740238aef02920feca059230a8f72ce40a48a00a8ef51d43729141060a1a1ca3b82e30cca51ec3cf91d510262bbca348149145551ee14a86c90f021e2415682db01f2042ca3d947928ff130ca3ed45d078d51ee67483c70b4a18046ab8bf507ea2faaa3cc3fd08ca115422b863f0d3244042135477965651a459c547589ba45e295dd2bb28d151ce8a08245064551c626e9368a57720c40a492baa7d705249f5546f89a60f1a155c1d50bb60aaaa36c609223951ae8ea937902922a72a34c60109aa0f1aa33c6eb18723024a32c60109ae0f1aa2ec60328b9518e7358fdd02aa3e52a30c5b90b82187aa2fc07500e60be2a2ec60115b1516e2b18624a1ff06f419c47ffa1fe0ce22bfc52b0ffe1ff22acd13b0ff906e627081b90a4a11b48a1435d8afe1a64303835d0ab1516605b81a4a8af04c408c545584725122a29c149221d51468678812a89f1b9c622544d8bca187aa24d4492265512e8ed9449a26e1b52a14c6072851511e4c086e512f94e6ea1d939b18f95116020803b0771510e1869378a583089c9d692c0891707dc3cf878905b106c6412881f1aae116c24541af835e01540d85439a8722f12a1fc687287d51063d28302a87f07dc3fe86a105b1462e85786fd231644caa1ed10f198a1ff2a14c5df285150ee34d86f123bd50e63728bc6a86f16941e354358446080aa19c289225d025604a8150a8630a4c15852f7a5ee05eaa17c4e9279150b62ed8293060e49940ea82aaa857433c3f154298af2)) (q (ReplayFast.packedGroup 6 0x75455b49579aaa32cc69980c3024a255a8aec5310a5e164c32586430672443635c838d2259442e96f8bd2a16b03b499d50a58c9614bc29886430b26088c85250a9871a165a852d1a50b2d425e97f8d9a9f873f0c28a8513212d42868508bd30dea527464950a18de61bdc9ed4fc3a01a143c8034c9b96ae2d2c2b38b4e990316ec2e1861e98f729a43788a6a92571b943738bd2922b24ac489c913287624549cd491392260932495c917124f09343778bd2922f1bb49cd49158dee3272489d1e1193d16762d993ba8b2b163c2c8807e8abb0134029859d193624ac2ae89131f86249c37589348abb320448d846518f6320448d859d122a428425e85950aba245a850c4d71269326e64084771235320649a86e9228224c233ac4052501167633a89270b3a320448d46758cea244c64cc60900a601341cb83da99031bbc49a46758cea31ee498859d1236248637489348ceb24d42ce891b0cea1bb44954675877a167448d846909da44342f086ef124d167649a847712561b9449890a918f5157623b892b00a60144033806908be24541fa8c81126219d4854910b124216742d993830aba2efa640c6e5126931ee3758926881b4f1c868840c8feb15f49fe47c787ea1fbc3fa91170f8e51fc282843c98f300fc9b54c73844207f2636cc6d099a134c6224c6d9842132460a4c55809e014c22e4c478ffa2efa61bc6ed17a5308e90690b12141301e15b920697fb17342dd944497a71f648f0914119312f0e14992ba96830c348e44b09a2021152559c535040a3662530c5ff22091f6612687d914c12a9634594728fb3326c5528ab30fb2326418f86de8fb351d462a8bd3029212b4188947518aa2f4c3ec8c3709c206f457cc4bb0a452a96a3a8c5517a605248a08c99095a1774a6a87012782301c584916f0cce46046404a498bba0c6436a4803872a51fc8ae83cc8bf31ba4126459f89a60fd4a3991ff060620c42a8c5a9078d0f161fa93dc84df4bdc180424d8bf229245e1831115f208e41e28aa50bba09bc3fc859f1682199c1268c6484df0f145528bc318f647741378c47094e1544611942f20f62ff40a294652162200a2cfc3c5154a177463d8af90c062f0c11c8a49062209bc623859f0daa45bc3fd9449103e05141c88635105a0f1c2618b8387fe12921e2cc7b23ba50cc1e247f9852619a4a2443c598f647741448bfd0ff20f14a148c650cce2e0c5e18c7b15f208e4524831104de311c14a9415289244f42a8883928ca308a3fccbfd18f62be43018bc3047229241888c6d0d121fe45c1941503ee1e8489e8555221220e413883c9078d1fe65e187ef215e44d45c146d18d1e532a1d3c67f0d9a17141d394048c731b34a0384a48c6f1a241e3448b8d22122a315d0b128c909be13785f9a28231e2137c6d1154a531c2fc8c7318f62f0c18794d10e02534c9e08bfd0c56169c897827315f2200c3d087052212130c13780ab111918ae2ee830f046e1244316863b2891167e31b862b0c6218e42cf46d1949212b45e1814929a21c0463d85f9278231cca198bfc8c5308e417f45798a6214bc2cc455189ce10142539280878b17642ee8c65214a2a92126cc7b0bf231cc5e186c923b6535ca5391870c5218ac31786d122661e8489e90b5216645dc3b2913b0ff220e455281d10ac615e41e3824d18da09cc2a8912f078a2ff2a6bcbc304722be28edc60315f1461e33f85f918e629240f38aa50bba42cc1a891db0daa129c2568c470d9a0ffc8c382bd0851476e5e1881f219e476c5c145f98dce31ea136c5f90ffa07dc309826ca9ab0c3c2ee82370f4620a425681490daa18bc18054d198f62f0c57c8b830f46443c0a288370c061a341e384c329a2311ca6a8c2328ca4de45fe54d5880a0e6c25254d197862e0c3d194d1221d534ea688bc28b630e542d854d182922922882d41503ee441413654cf845e0be2a66c22903d5532e2fe9112a7830e549e054c9811a00c2a63c4ad1491531618f9160a98718ec31987a5214149de93b882ea98319fc01f803d059d43e660090f8a70717f49c154bf872e0f5aa5ec311297712bca2454b9861e276a947c607251d52de1c383649edf14a47b741c7838e090aa5ac56328d952ce2668baea9632ee4a57c2ab16f552b65c982ab17a90fbe09680cb07dd3dbe2ed8f6ea9570d7c1eb5121825606d489082e4a95317c41d854a797860c445245039a0a23af41359038a7f708e49fd54a58b32189286ac6c5052a435489a54a38aca20baa50c31114d1186e30d85cea93f1bac641480589a62012a4ec56d0aca321aa4dc477293319c435c5497851252562c38624a9270f5ca48c38506cd470e1a2842084cb0a241324bcf81e21ada2cac59522152f3633b86d8977f45045e78bcd29222efa89cc4ad28fd2f461ff9138979b2f345e84f4d89ba470a5e6c4bb0dca2f340de8f4ca9231ba45e8548fa47a104c1dd514987fa4522a46c027005605424c8c2091321490e398875d2485522e32e80f509320542a44c66d0db1521e1c48041009a03448a6425984b24edaa42ce4f02ea3baaa41c3970761461e8bc852f236643dc8c3548180e60422a3fc3f509a2441aa38c4b328e14bc61ff92f0a53f052425584c7253d48ae1a280f90851255e4ab922aa8fb178c311547b81ba4ca2960c28525810d261bd8348a7bf059c9ef47a98182) (ReplayFast.packedGroup 6 0x377c03e854f1b96045c1b349a98326061c0ce8d2f1aa2333c05e93430e2e1d140d581092635153602780510a99265e49a8b59164e0c445014935926a0c5c1848bdc926b29ac1858a1a902b459c5ee926716b11a9e15686430b6a1a9c40a8ad106220c3436d8abc902b286c35394b90c8616d436d8a6a8d4f480c5898ad1062227d2217c531160e0ab615685310a6a08140fa864b0cb216d4321842f1b0e1a9c193832f0db636245ee881517b61adc8ae828923920b2c8b348158d361a843518d9b294e3652353c5310a6a08140fa842f1b0e14bc2de86a7060a0ca46a3881517b61a846cd947d0b25205629881f5177e14bc5e5864b0b6a190c35b85630ffa1fbc3f086fd102a2f7490191f71516480459348158cce176436a850d29362f1a353c93503ea192c2da86430db643fc19c8bdd178e06dc0dd86f30dea2f6c5e78bd68a9b344416a8d88855b153414a8531055a205418287e90f4244ec3fe86a7132e325a353c5b5240647dc35349978a62269c2978c7f135208e414a85350a66199c2ec9449094e265c8689016932f07d4325853129364bfa40ac64b0c8607d415686b70d720e3411c82950a6214d4102852f0b6a1b6c64690ff067204fc0c581bb031e20540fb8c7f192e31c452f8667132d20562de85c5102a33246cc803f18f208a46c783e100fe0f244a34c8d8c8616d436d864b03ea0ab435b86b9071a153411c85310a6a081432c852f04e644b414491c905961a9c2ff81f7220a4cc46b546a78a5e14c463f8ab128562d3a156c54d03ea16d429886430d4e07dc94a82ad064e1b6c3318c970a620c4452f46639b66377c351949d071a374a156c5310d4e4a5429781f718fe198c11c829503ea16d432182ad0db643fc64b8c710bb252f452f42ad8a621a9c94a852f03ee31fc2a682950b7a16d418287e90f421e7c89e916b0f0220ac1568ab128562d3c8fb8c970de251f464842ad860a14c42978c7f0cc6195c32192030636325c5a785d90daa0b8c156853b094e48aa353c54d0a6214d410281f50a5e366c6c385930d4e1a8c6ca838d293a4f424cbc5d9297920566b581f50b8e196429785b50c86362413082cb26611a9e298854d0b6a190c64a87fd0fde42bca0a83050db6528464f454d8c96190c0fa85630d6e51cc4cb442f977e07dc56841f5865607d216bd4d113b507d619281f505ae377c32185b50db6153422f82df0b7a171c29785310c3e36c421782f105da367c13081d12566321464e8bd30cce12843f08815172a32343534d9f8a5e14d40f58d83048e486c55b442f83ea0b5c1928ddf0c8616d436d85c70a5e4ac46c1826126610b5e19286f903ea16f42e3852f0b6a14c416b8d9f0656187c4cb8c91172a0bc40fb92b11ad609842174d9f86560b5c2da81f50b7a187c58642d78c1a461c8ed82f125fa14d429782f503da190c2da83250db60b5c19585c70b6a09848ee933b062a367a99dc27923b9461e2978531160e2c342b28b008a9b0c948c381f50c86192c35a854d132e1be46cd85b50a621b6c94a86f1192e2e6c0fb8b12a52b32545cc81f71621486e55d86f11579461e0fa86430c961ad42a689970df2366c2988c91172a07dc5864c7b98f629922a6c1f50a9935be41d8dee8f071e0c6ac4ca1877a44024cbd1db0a5e14c45e994671921213e11585c50cae16d432183b7084a035487a4381909e0e041bf8dfc909f486c706483b9c0a153c6c847839a8e153c6b4437b86f60e046f246f98a6214d494a44e58a6214cc1b384e506c90b5e2978531267507d6192832b288a0bc496a852f03ea171c2da86430db6098416b8d9f1b9e35cc30b842f990a461c5a942d78a5e4cc48b38d7b1ade185c64e41f58f0613bca2286b30d3614c429a822f0402158c2da86430c1a4f440fa82f7051a50eca6c41f58c9616f42e286570a5e14c4027804d00a6213c488899713520f6c22c894712ba0d5c6508def1b1e33546f88d1706fa07d4060842f277e0b5c41d86670df1536636d80f08f0751142b182df0b8e14bc2da864305e20cac19292d50db60984a6c8c69170e2d1463e8aa9052219ac18a8782a9b3511419686b3258d3346117864b0a5e14c4321919919a24f42a6bcd950a26351aa22c5310a5e164c2de85b52889534ea688abd13b60c4454554d1a9a22f7418c8a1aa9a30c3c1868a6a8ecf1d9c128542ba40250ac93254c781aa52de00b90dca94f0e34a4e50ada15a059c0aa8ce4a93b08b42bc54738b6a16f430e51c98a5e14d48e454458656188aa1dc5bd0b6a0cc43115331a2ce4cc45ac5167a2ce50be18a830f164d501e2978531045e0e2c2cc540596b2280c2568b3aa15b42b467353ff843e3efa9fec66722dd4f7610982171add4f6e2988535051608029e8c5bd0b6a188a9e7c64b0c861ae29ddc31b06714e6e10b80c905014e0e6f9850b1bdd4dae298853308960d9a2a6c5bd0b6a1532754c3151d514cee9e88c8aa663322c0ea8abca5fb14bc29892fca5ff31c42548c52a5fb2d2c2b28b4e816b02d41ee45f38be617dc60251c3894e470a97bd2fd1c254a061118fbe8813192c32b86590ca2190c0c381810811481e297853100ef01dc03a8596a3ff14c429994b6a3b714c48ed51dd8a5e14c49ff51dba3b615cc2b28c94a3b714bc29893cf19110956297853504aa472611281eaa34b35a49988d4aa30f)))) (q (q (q (ReplayFast.packedGroup 6 0x82c1968d55024a0dec1358cd3009a1d6c1aa803b01161a9c01843558eb60cb437c8d8d0656368410580490ad200d4659835512ad1d6e1958da10df2363401a804900b21d4c125820b065a3554092837b04d6065c669437b9bc6185c2b4918c86ab14bc29a8245049248a46bb424b9bc614bc29a80cd0182031c6d08cd3196607ec90a83551b9235dc122932c80b31be46c6824b1a2a047402c8035009215a4383832b06f636822b4c36d0a5e14c42b48de28497092c1958da08497092c1bdc0c90fd9092e6c6820b0eb601243ba8035049629c4383424b8a5e14c41b6837b049637b2538c1250fdb0cb46aa475b9b1a0cac6d0826b193515a61be931d1bca1acc305424ba60609fa02cc52f0a6a015c104820b1aee368412a921500b232ca0fcc42d0a6214cc219843b1bca52446f040998092083c38340599b9205cc3a38059066e355202cc1a725a606d2001ccf727fe363432c85310c860b7c0018c6503ee35dc16782a713f5000e5e7809904961fb40018d5501ae04dc2b4400381321fb41258059041a0124297853505d21e443cb875b03f2000c0e191231aee030c90a8cb28fdb04ac37dc32f1aa9026602c8bcf007a083402485c50b8e14bc29a82d51a2a013c072879d0fda06740c980991aaa334c6999215025635ac9a1931f23b115a66f182df0cb214bc29a86430df60a8453880c7018232cc669921503f60b2a02cc2df0c9614bc29886430496361c68a82d500b237b435b8b890ad22e3202cc2df179e361c68a82d50496017402c836d0c9616f42e28643293a1ae409d8de30df60dc41508de114e247fc9628cf49b0f0db432586431b112f3e16f864b0c8631945e782d51a2a361c1b68d8986f637b4a4e86b926d6378c1b88de09b0f0b7c6328bcf05aa34541978d551ad633dc6bb82a7024e4c54106804922461e5c12582ea9ad702f464dc19d19a532362b38dec86f70db41bd8375190f4dac6f04c658cb2190c12a82cd18612f3e67b8127041a35dc0e182a703f21d6c3c882e48df708346188d77038607e43ad87910df635545e78c6519ee049c1724c65986235dc37d8d55179e08340e181f90eb61e449778d150242092c17346fb9bc6032c0958d7703864c7c106804903f21d6c3c886fb263a2a041744bcf854230c46bb82a315870cd46e4424b84962a0634d949d071a1a8c6f24a719bc6083402482e70f221e5c3ad81f90006070c8918d77263a0dc401f822521ce37823f6c2d50ebb061c68a435581164a4a125c6a11bd907ee04580a88107334c05d809b008a14c429a80130fda064c0cd81811a2a37ac6aa80dd023e33dc041871b0eba07ec1028d8c8107020c9a98de283f700cc3aa81fb049636da0fdc7310c96196432885310c86083416a81fb0e16044c1b6842d06aa38d46f047ed81b634cc06f80e119ee345401e804f12d9092e9ad8dc90fda43a46bb82a10496485a4d4c20d05aa07e2488c5bd0b6a4f6c940861e8f6b1ed45e986ed18c51ed637586ef18c9198e495949f190d07d63258643214a1ada0d5c5670aca2f4a098c52f02622e2c0fa864b0c86198c0d586b70ac61ed44889203063a2a0458e942b16c1244609886630b7a16d45cd8623026206ac32581f5172a1bd4a4d8b8691a31bd45c347b58c96190c0fa86b70d720e342978b8b0b8e19642da85310db62e6c9e888d10b2d06ae33181310b7a16d432187b50db62e6c31181aa91a308a413082cb15023aa458e47b582622e6446881ab0f6a2e6a468c66327a11ed629781311716480c18e8a81163a50b45b0466382620c9c487891103ea192c32c852f0a6a190c33186b70d721534116858f05120a3403f81eb02760b2c99a8b1c8cc7190c2da86db173614c45c8852f171607d432c85351732159c33181ab05120a2c54081eb062a0b2c58e41ab97321bc45ca413183560c9c098454d8c9614bc2988643221a1ada217c03d0a6a14cc04980e700610ab62ea85d9190906ae0d58131055a195c2978b0116261764217831b15862b444fa854d15fa1ed489e882b235612b47a68af08f6b0a440988305055a192c32b86590c864aec17e8af1028a137431c454d855a04c4217831b15860a444fa8ad103562c4c2978b010bb2199c2988b070d220c140fa864b0b8a195c32c85330c8612bca5e86d5231616a42d7823d103e1ed43f790cf25760bf45788145245a1dc431c8adb06d62b9c2618357222620bc6dc8da3079a08342b28772885f0ab40d58b130a5e2c042ec866702620c14538842f15fa27d4257944b15a112d611b9448885f0ab44fa82ad14e206ac589852f1602176433388cf11a204c4182853515a20a5411b9449094e12b425a8af0835704c418e9203055a07d4297853503de10bc6b8854d03551a9e0ce80f68a9b2c040ea8a70885f0ab40d582e3240607d4325852f16022b445388b112856158c89841ab855a2b0a098c2ad085e1a9c0fa8db30a9a192c32b86590c8626a4688813129820b340728193030e06740d0879d1a5e18e46a88ccf010204ac05e80ad15a22bc438b81490e8a06aa098c131158526a609881f51b66192c32c852f0a6214d432182d51b12080486d82230596377c35b8c9a826314c429a8131040a3622098c1f51b660b84150852f0a6a0b546888bcf135201e409881ed26492f3e15081f51b6614bc29885350a66039499292d503da) (ReplayFast.packedGroup 6 0x33dc325864308be0df435c89230582092c9778d14849704b4070824b08c223e4972424b8a6214cc216843526ee37820fcd20b25e9070e1258d5503864b2c12641c38496355409881470012000c67b84e706f6021424b8d33097209f40ed81f903850dee01e85c50cae04ec2418069082e053425141c382ae37220a3c52f0a6204c40a3869b0386164c6f686ed05a714bc29892e884fb245c09841f9800633dc20b8de50d4650ec6db41c383f2379c0018cf7082e37946f1850f000633dc0fc8de7082e37946f1837d0b8a16d41da81c30c1a051c34d852f0a620b4c6db860b00d20e1c9548de11a6609f466980c10f32429c1f842e781ca1e72169c00319ee07e46f384171bca1a8c0a341f98b8a16d425383b083b71bb43728a4a8387051c0ed852f0a6237b40e18de703f20b4c97684a914aa159c52e42d38a5e14c425584ad18de159c63341f983ae070e0018cf7082e37b40a3869f1bc9051e0e180b5028e000c67b864b0b7a171432b85b50c8607e4a3991ff05a609342c8858f0c464a2420b84590d72013c87a42d3838607e405a91ff0012000c67b864b0cae4b4c0c4841708b107e627580088387051c00485bd0b8a14c429984ed225e51b4a08937707b60a248fc41478262249c098814703f2000c67b852f0a6237b40e192b50dd24e520fcc009000633dc29892a703f2166c0fa8d8d05a60394224811885a736dc68a82d5140e1bbc50441f9800633dc32586570a5e14c43218de50ce61ae497791991a2a0e1c6f18de108b2143c21a8a308387192c32181c30d69051e0018cf70c96190c0a38ded0d6a070c0ed800319ee07e420b8de683f314bc29884ab095a31bc633856518e9070e2da8643082e1b620a3c1db0012000c67b852f0a624ae40fc8de5071a166c2cb912d1b6e07d410382291b4236346bb81c3028e334c13582d31a2a06540c484171a6635540ac8de685a7048416a89a905d21d7c3cb4147800633dc2178d33028e067c68a812105aa4dba0fcc009000633dc325852f0a62190c22f86b923320e1c0fc8cd304fb068c00441f98c9616f42e2865701560f6c276867325de11620edc00319ee076c6f384171bca092c6aa851303f231241258d55000633dc0ed8de7082e379409886e70dca22246f1424b831e00220fcc1db0982379a0edc1db12be28e4253800319ee17142da83b9255234cc0ac81650495076e004850d031e35520ebc5b52545002600480b58b8a16d41d840858cae190c2104083809a10ba009c003082e33da004c0091bc637ac0018cf709ee0162004c00319ee02146aa8de30c96195c0098d3301ce105c6f2837d001205f468a8457257e252404c842f010632ca009c00319ee378c6f5803d028a105c6f280b500261f2438b872d03b6345402780e503ae1e74045808126a6334a0edc0e103f2043a0ebc03d009e03940c2896c816b048c3ae4085800633dc042812d00b102166f180cb000633dc0d987490f96004c02cc4171bc9004e6f18deb000633dc1be846103f200240728d14801337ac0018cf7007a16f42e285310a6610b40fc84311a2a3784027836b016a1e72001c1db1aaa378c0018deb09fe0b4a001c0130006076c982827d196635540eb8da1019201646db8085024e065468a80dd001203fa169c1d71b42076c6aa80c900b236dc0098003260a049c0c9819b036634546f5874501ba07e439692e483b7004c00181811a6605740ed427d8026000c0b38173049735540edc3291b91075e009800303ae32cc0b38173158635520ebc32f0026000c6aa930502d209646e4401380b236dc07c8217042636846328d768007378c02c8db7024e000c68a80dd002632cc04280fb0e4e00243ab824a810b01646db852f0a6a0a8415382a51aee372412e81ee8027000c68a80dd008e378c02c8db7024e03e401a852f0a6a031c00480fb05420a9c6bb8c6525aa07bc6d08ded263a091430a90e0801303740238de300b236dc09380350a6214cc39087270e5a448c1b6931d06e237841b3842d02220b549408d8c8007378c02c8db7024e03e401a86590a62190c027837b0ad21e5c39386a70012334c02287070ea602146bb82cf054e4d2c07d8d3301b6004c0eb81db013232cc1248da113f6000c1738a811919026629a853300765322042cde30d4e00d41bd80591b6e049c0048cd3008a1c1c68685690e4e013c07c85bd0a5e16d429a8533007e31946d08085054203ec06d800d01be00c4699808d1966027412294cd21e637b43108d8d0c2a09ac4f7408580b203e46328da1008a36dc09380350a5e14d416992d503de36346f6824504f900266f186a70ad21c9c1bd804f00b236dc09380350a5e14d437d8da1001235dc01f90b51a66037c07d82a1054a0b4c96a81ef1b9236346f6824504ba02646598d0d010900262b487270df636846f186a706f6013c02c8db7024e00d4153934b01f634cc0048013216a1c1c01d8753196609240eb46fb80b236dc07c8c651aee4d2c0c88d328d4f033406586fb1b4115a66f187570ad2092e066824b1b424ffc6c64569806a378c1bd80591b6e049c89180491b1a01646db852f0ad20b4c6bb82a710a515a607c86590a62190c86d82ce86f70db41be8371190e3792042c085018a02721aac7470e464d5a02cc0590ea603e401a86570cb214d429986f91b1a0124125832b1b42)) (q (ReplayFast.packedGroup 6 0x10d468f4111861e1b5204cc35306e2004c001875f0132129c2e285b502220eda1b5c5650c3a289a088c003094e17141a985bd01560f6c1b880c1008a195c1b584a3143e127425384a90221127625c885f069e4d44103885d0a6228942978a230cae190c51083e90f761c2c24e8ce5084a049c23b8d2d1452501c2b38d42893b106469d80d300820d3c1f493510f76081c3aa870b277e04bc6848d2d25de4c4440390ed05420b046938d2b1a5234bc123921686d7034c2e283530b7a02ac1ed885f094e195c32193912552480c51584250006129c25c885f0b7a171432b8183093a287c2548a2108ee50fc51486f1144d02662e285bd01560f6c06080450a5e14c4692836b01da342c5118a2510be4aa404c8ce701b604743ae838924624ca439382070ad61ec46b483eb0c1a165a3aec4a70eb91d7e284837101821d7a36cc6230b2504462da86430db228aa009c0030222004c69287751ab603043f68d6102be339c20c8d5f0a060df44298d5907821d7a447c7170f31214e060853122020ef42cd47ed8826107421747759a4a329c8568163083a3582009c1110006004c13e841d0ee91f6696f89268eeb1dd419487d902ba056c65747d99946058467947a9808216f42e286570cb214c402991011b1625b41ee841d08a203da3bacca5000609f420e8ce502e61f6213ec5c504f912e6020865700f20194039813f0971004e05580030b7a171429880130e6744046c584eb07b9004e088818f002513c62788bef095a2ffa31ccd3d1a02347c90e90bf102112e689384b889e312bc2558bf48973195c321834f084a04dc9b381088027000c00987330eea106420e87ed0cae192c22986590c8618e42e285bd01560f6c2788def1be212e485387a889e313c46fe8dff0862121c5ef44f181821e6438f87c10f524d942788e068fdb195c32584530b8a16f405583db1a7634d469b8d3d086213c428e8be08eeb000c39980130eb61dd46728d3d02ee1f661948d2e8eeb1dd46f98dff01821e6438f87c109fa4d923bac15f19f633e406084f106e21d7e9da87988ebb190c32b84248eb70eb40014739925633a2399cd3f0e66340c0af83ad1c1d1cce69f8df71c020dc40608013083210747048e0f0a06166e9da84b981824872009c531077a44041c78531077a44040098d3701a6192c32183ad1bfe05940af8dcf19f6106409b84b91c0a0e2c2cd86fb8d721a9a25ccdfd0d3e158c6f7864b0b7a195c2da86430666062419a86bb1a32116431184b8802714c41de9101008a03041e08d35075a37cc0b2815f1b9633e420c8df10a060d3c009869b0d4e1a7c6fd46a78b7a14bc2da85310b26527431140139be20df409b80d30a5e14c40098dfb0b3636e409784630f9a1ec41f8860d0b2e081c1149123006e35e22cdc22f26ce4d7a009c64b0c86158c35a85630b7a44740094111830204422b4ce0f1be610ec68f44e98262192c32b85312202117460084e5a1de440a1c7c1c306f738041e08df686db4ab41b684310866345a1b6cdf108763472088c38f06f602ac001864b0b7a171432b85311aca0f746ad910101820f0c6ac81110826357c9858453086214945f041118a6244046ac8ce71ab635942e28657093a35840ba817709e2329c6a8825906da03b4685843b27ca14c488090f11ab2339c32b8643084a119423b811081db013c076436d8c96195c1b6893908ba03b60768098871f060c1bd8045000617142da8ce71ab603041c78413258a06546b090f11ab2342c1db809702ee0f0408e80dd1aa202a46a580ff0f7614241f440ff806a14bc29a87250e1603fc1038211054207b46a241118a622f942978be301ba04745f484e50ace1c9c3998d6901fe0444a0382e31a9913966ad852f0a621ec400283eb040e16648d2438f8156000c2de85c50a620e3c1ed84eb1b150e3e1bd838f085f195c3219278871f356c2988003220235641e0837b19ce14bc653817302ea358426084bb258e01645fc8bff0ac6176433392230da901666b48d5f1ab6192c2de85b50c864b1c02c437b800601042da841901ce10741bd842f03060e3c6ad8d5f015616f42e2804f00a6002468583db111e356225cc435185110be0c08d6486f7000c1bd84c30b8a107405585bd0a620f7488081c30832195c261864b0a62440422980e7008216d47038df3086224dc1c7c0970f390dee26180e70b8a195c253849d246a0daa1b6d10302610dae2e284a704fb16d41db41c387860f246f740038b6a000c2e283b0828f10d440e40598d6a187434f80138c221f62001c4bb000500263258657009e014c22c40038012000c67b85310a66051c24281c304fa125c69980131aaa0db4274818d03120dac6698d151bc2021c070814b00b21ce21b6c00909ce051a009c009028e139c0018cf700263454125c0e528ad004e0098de50012051c0e184e7049613946f08435146214446f1424b86da004c6f28009028e09f424b8d330a6214cc6f18511049613a41b5838e8027004c13ecde704fa3554286800319ee051c32b85c50946070c01e85350a66219c868427d828e195c2e293848387051c004800319ee14c42998de30386355405a84971a660624274818d09ce34541b58cd301c237843cc871b00b31cc49a68058838717142da83b11bc6051c004800319ee125c69981571b924b2c02c81c30006) (ReplayFast.packedGroup 6 0x5640d380030a6244046c5851f085a28e440e84871a3a114470447398c1a000c2178013034e141c39992a91a7637f42e2837107e21ee43df87170ef61e6466c80cf23f244a49c58245040e0a046d347339bfa013402992b9193233646f883c10a4e24e20a3c8891a6e37bc0a38d188e3304b408f8d1c8cc7185466583c11b4518e602580491b1d15ae0968503825636fa274c0450026000c29881ad0e8a1d2c38b921d077a44042749123006e35ec3cc8d7889d3081c7df8e5c89734fdc9a1449d81964cca1ebccbd19f233ec1bdc3c124a90cde01a803719d5070e2de85c5016e068c1eb418d9a86381469193f302ff38349a08dfa81a734ec6a186a51a59016607092be8027004c00180d300b2330a07fc22f21e903c616392d480b3013402085c50a5e16d429885350a66356c07f805907161a9c0bf914108d211f435984190826362c6a68ce7076e35648788127019e022c02580f100fe00c4896820701b6352c066932880b303fc6ad804d0082192c2de85c50b6a14d429986431ad2016430e861108320e242098ce71ac20edc28480cf011600c406d818d1a96521c6a686b70d422f4a0c6cd5b1ad20dfc29880cd07e21eec39280fd2462046c0938d0b00fe35349b582210f06296207fcd5b009a01042e285b50a6a14cc0c68d6900b20dfc30884190826339c6b083b702be05dc284808b1a4a354401890b504b2036c6858d4b023a033402380ff1ddd06366ad804d0b8a16d4298838b0d4e45040bf8419082611a423e86b319ce35841db8d8b1a9a00d40af8177019e47e46ac90f1024e34946a880f1048a012c88c8259214a35149578d4b1a8e03344c8417f8a5e0e2c353869b2282356c026864b0b7a16d429886431abe4b1c35c837d2332183431180d1109e03c41d6811b194e118c063915681a7000c32585bd0a5e16d4298864301a605fc0c6838b0d4e1ae48cc83370c4506360bf81c3031a05fc0e1864b0b7a171432b850308a60f5c27441858c224aca04cc5b50b7a18744918dff1c260264703417f871245042098419008216f42e286570a5e16d429883b7270a06140bf86a719ae338465e8cdb0c3a4284308815f17a63304169818308ca221c25441858a6211a46c584772282104c20c80410b7a171432b85b5270a0edc0bf8cd7197a336c66a83db02be13c466083bf030633720bfc5350a6605fa069c00306f612742098419008217142da83b701a60612254c1310e7233720c2c5b50b7a187429a8533097205fe026808b0062195c32c818502fe03da069c5b5082617141db80d30712010432585bd0a62190c23486b70952362c1ed804d21ad12761c485bd0b8a14c4353849d08d2362c1ed818d07ad153e3738b8486f7000c1bd854f0a5e0e2c020864b0a62190c35386b92332334464c885e8a9f000c0e1818d0a9d15a6287824c8a9f070c2da85bd0c3a248c1bd85c50262468428183d71256153c48b8c0c8a9f16d42de861d0c861b6c19a8a2714a24aca28cc2d3049913a62de81310b6a1874491914122f213a2281c64b0cae14c46c5818508ad13a629785310cc624ac6748e091c2a1a7c0d58c9286f70ef402085c50cae19642da85350a660dec20c8413076e127425484e9009a022c0c2817f243113a62da85bd0c3a12e65288ce0895316d42de861d082617141db80d3027e0e2429891010082192c32184770d6e43b40c58cd719aa338466d8cc90c2214242a78c6a893b104c20c83890a5e14c435384770d66127489685970452062c32c8643059e335c65e8cdb199a332c6638509054e4e9224ec3890d4e11dc2da84130b8a0edc069813f0082063c2ca9179009e01342748cdc86f7192c29785310c8612741bd86a70d72466419b93d086f714c41de910106f5127629883bd22020e2c1bdc37b19c238146fd83bf031a38520e1cce10b6a16f430e892319b2335c04cc6110d3e2f4a009c0030026070c04c437b8c96190ca3986b514a1070e0018531077a44040e1818f06f5117670283c11bf50dae43b82ab10ad05f699a8854813314c41de91011ab20f046ad40138026000c04c817d1ab214c46c5910100a602ac2de85c50cae190c6ad83dd258a11446af8d0b06fa0dac1d692791ac24aa428188531a490dae2e285b5194e0edc9c0841d0e2a4f54673417d8156000c2de85c50a621ccc2e285bd01560f6c297800302fa0e2c020864b0a62217c1b5859919a2238c001838b0a5e14c42cb885f0b7a16d489480d70c450dae11682231b46363c13589e282fb02ac2de85c502fa0f6c6fd85bd0a5e16d4298836a82fb16f42e285310e65026600980ab000616f42e2852f0b6a14c41a980991ab605f41ed8e0506d728941b58a2288130474a3d417d87160d4c05585bd0b8a1c641ed8cb5075a12e442f9351045a088c0be8da504d636420bec5bd0b8a0f6c4f14099802617141a985bd01560f6c04c817d0006358420984bb258e28820bec0990b8a0d4c2de80ab07b60304009800302fa0eb4204845d143a10242e28657270a06242768519093911763258657085a060c0c48459083218e2204c3530c96195c2048a1d030e1172204c1870ad105f60018013013217141a985bd01560f6c204827d0826060c325865708a605f41b68a1c8813000c1a985c50b7a02ac1ed885f008225b420483530c96195c20c80e508b2287420e849d9c0e))) (q (q (ReplayFast.packedGroup 6 0xeb465a42e781be4ca2142c285010508561d68cb683f30b9c10c821b042a36740fc8d7085cf371c10b82131b62360c0fcc41d18c9027604e80130186000c041838103f209f420e93591a0d09f6009800302ce107468341f98106004c001827d03f2059c20e8cf083f3020c04e864b0c861aec0fc427d813a192c32186bb0006020c13e82e7083a33fa173c6a5050b12ec126427d8026192c32186bb0b7a16d40b3861d14a107e625d9316813b004c2b58003070214c4984930f02364c1c0fc8dbf043602746f88d8b08a2493c68e409d8436004c0b380c3006614bc29a804b24721c1c38a8723249a04049ab800d054235fc919809c83f3004c987811b260e059c98480c3006615ac1c085111b76086c0fc821d1bde012c38387232462065468c421d8026000c2988d8b08a2493c68c41f98026059c00180832612030c04d8531267207e46f7910107a61ea20fcc0df2449046e001841d0105040e351824c81e3086410882171b064c446e34083810609f2072cca9262232b2054c19f1c01020e00980030082195c32180830172032c064849d1bfe3694026808b0f3a02a46e7817101ca1094702804d0082022c3ce864b0c86040c1a78285109e1aec52840e5885e08b408191288107195c32180830849034e0698d3d02a63402069c15902d6339204ccdff02d633ea041c0f1002616f42e28099010603b4954805300120f6c06980e519c205fc22e893681cb014c07687190702141c072811b03f21f043e783f11bfa37bc68c843508c107e6021852f03f2159c2b8884700bd07e6021852f0a62261c424857500bd046e29785310ae615b44c340e580a603b438c83810a0e03943e087cf08c637f466c8df107820fa2072c5c50b7a014c1ed8051008603b438c83810a0e16d429880e50c42361402f8843109621243318d6e81cb03b438c852f0a6a485412c8e5d0e66017c0b880371ae5034e004805300a214bc298886d10d221843ef8d6f02fe159c2b288888133046c00180f10702004c28380d3262207e497c92ef02120a1404c87750d36039410e8d4281cb0e0400980e522be1f2c2318d1d1afe011c01b82150e15026600992f90702141c0d3800300824adc04c821d8a6234ec6938d09006e0854023929b085a10d46c58d3483f3034c00982c103f21ee40ac81571bad07e62da80d32622195c00180f10702004c28380410b7a07e4310822b01aa0b9c10e8719009e449a10ec5bd0b6a000c31080d504564c4400984e905e6397410e804d069e43d210eccc7043a3322179c22b1f7d0b9e6a18d3b1a4e04b410a821d27fe34a210ec037043907e6069931101e20e0400985070a6214d40fc8d431a76349c528812d006e085417982011a520876024927283f3034c98880f10026141c07282f114a1063602782e681cb000c1c08013008214d42998e0d031a04b402780e509d200c40458ce081a7000c07883810026141c020864b0a5e14c429a85330c861aec2b581f901a60d1c3ba8a51009e03946a180310116338425c84e9242a36c410e9096868f004c2b583810b7a196429785b50a6a190c3068621242a0b2c054808b0e961d743af40d383f203c40018013008216f432c852f0b6a14d432180d30c1a188490a82cb0152007c955851f0e9605646ff88891c0d034e00980f101a602660ac809881a707e4009856b0c9603c432186bb0702141c6a18d3b1a6e34f469680d302e2086c5e98d2f0c2a0b1c6958d27015200dc0458cc1008a1c341a341f9802615ac32580f10c861aec08d80030702141c297853525de0424142877503f21ec40f7825d0f7334f40b88d2e8eeb1dd4989428580820d3c14247b1802615ac07883810a0e14bc29a81f902b2055c0f7825d1bad1dd6528818c850b009401085bd0b6a188494980d5050a01fa0c6c013000614c4691818d103a10b46c5411b800603c41c080130a0e010432b852f0a6a14cc321807900ca01cc08d9127084a040c977919125e607b4018808b03f21d746a1875f89d233823aec64b0c861aec1c0801314a218343a584e919ae336466686a511111d2e69d8d3701a622220fcc013034e000c02092b70a3e1ccc0ac8d3b1a4e07e468447339c0e36040fc8d1e8a3f034c0ac92ea81e3000c325838b085e03c403c813911c615e2078c003085e004c28381a70a621ccc09680f100a644046c592a9077a147c21690b7028e37fc69b8159103a28e468c848708a238020a3c37d07d2455423040f180261ccc0968003071610bc28380f11bde37cc1be873900ce081c11182292552363c6bc8d35009200dc0ac927281e31ccc001838b085e004c28381a70c96195c07881470e7234dc07692a908b2346421a85271291051e1b9804b025a019c1038229045a4aa46958d27006e4d1a078c73306e6012c009812d00060e2c2178507028e05640ab8dff1bae03c46c080370e72081c94b47398a5e14c42bc85970d3618344444147828a0dcc0258013025a14bc29980030716010429885350e721d2c2bc85970d3618340a3804f01ca4e9c894474b840e08a43ae8d7a8e730dcc009812d0e7218346da83f08e730dcc096852f0a62164c34d84630f96494a399c52f00060e2c21780130a0e069c2e286570a6237f470387332552128c69d81590e9637c402583710e72165c8cc8207045215ac6bf875d806e49ca3a5c0131c0e) (ReplayFast.packedGroup 6 0x33e41db80a900b603b4671811f00ba33bc0648cfb06e23404285809d22a60fc2054c003000a104c20c801300ba33bc0648cf919f60dc4680850b013a0fc43e0874f035d027602e8003000a106430b8cee80bb000c00284130b8a16d402e83b68107385494e8d2280bf1434009405d8006001420984190026017402f8d010a1633ea02fc05d0106096400180050826004c02f809d0a1613fc66d8d3d1c1e492c9628721111e4e0a04ec0130006017408d800480bf004c092805d0106096406a800300be001420983890832010432b8659009a022c9ff879d01b603dc09a936b00fe18e49c18207045a0274994837106ea381204ec0d300bb020c12c800300be001420984190026010432b865900ba032c24e8dff19f634dc026808b24961e7439580f70f4e12c424380a880bb020c12c800300be001420c8013013a33ec6728147197a069c38f87170f821d140d6805d07d2214c1e08cf8834f000c00284190a621e6490e8ca119f1051e29a852f242a000c0028419013a33ac67d808304b20cdc02f83890026010432b8659009a022c9ff94870f3a33b467880f700920824095936b19f20dc49f3409d8006017c0098041013a0134045879d01b643ea04ec08304b2035429a852f242a000c02f80050712004c020809d229a08540a381a71a1214d429792150006001420c80d500820e248a6808304b24b9c69b86590c860b3c2de85c50a6204d49b5807f07b608b410f8d291a6a350c1e08b28834f037c87d4147802604940018005071233346608cd7198e32fc109936b19aa012c1b88284813b004c092804f00a6069c0fc80131a2e32fc1b8837a8107035429a852f242a000c02f80050712106400980410b7a171432c864305a2020c04e9487229a1274027805307b6051c0d382151a2e32fc6878d1107820aa446f4215802607e6092936d2461069e009849d000600142098dff268a34620a3c5c50b7a014c1ed80510086013c009849d024a000c00284190c86196416884130a624e0c0a38d7b1b9e3464154921111d20d5c46f41478006001420980130a160dc46c08d1f1b2e0824204409d8026020c0928003000a106429a852f242a0cdc02f8413266a0404393809d01a6051c28584ff1b0237047078213258a37cc02583712245051e0098003000a027408dc4130a1a37fa072c3752245034e00180050826004c065849d1bfe13d470092c50385027600180050106017c00981250a6a14bc90a8419266a04043918747035d020e0018005083214d42979215066e035402f84130712004c0208d0119f6142c0658083009e04d49b5914d00fe33e4678820700960dc409592728107004c0018005083233ec06584131a02142c29a852f242a33ac02f8ce301064cd467893ff042633b416a91208107004c08f8003000a106467d84131a02142c06a805f07120104a43914d00a633e41b883d680bf000c00284130832004c65c805b04b2017c680817119e5017e00180050826004c0b581691bad016e0018005082610640698012800b004c0018083000a0e2c20e83ad013a08b402d805f0e7233fc0b38cb680b7000c0418005071614c4297809d225a016c00981a7258e527425d804110ce1b0204ec003000a0e2c2978531013a4f448cc409d800600141c5805a80bf32d40b38cfa80b7192c32186fa800b0274002805b1c1a083c37c8d9480b7001404e80e5000a017c107811b013a004c0a38d910a22016a0a3c6f90139016e02d8057040e14bc29a8ced1956397495881eb054209149bd405f8236001402d8057040e0274009852f0a6a4c3c683805f256207ac15082bf048a377c0b48147245e32ea0a3c09d000a039602f852f0a6a485437c8d8480bf1be472e40058006020c20e80050006020c10a800500264cac67f8dfd0196039401a8e0d1be248e43a4805f05cd039602f80130006020c0028dfd0196027416f83810a6244041de841d09760eb49958cff07d232dc07281670f762194385405fa586004a002c013034e4b1c00180830026051c0418003070202740fc821d000a0654009812d05be0bcc3ad80e500be1c1c686827d068e107467c4347883a33ec67283c1077e32f40cc8d0280bf0654009812d05be039402f87c1068d0bce0418003070202740fc821d032a004c096803500be1c2c3e0874905e60eb41a3d37519690bce00982e782ce06d213ec15526e1039601a80370066039465141958df218e2002c013025a001413e819507d21eec3e58728832b004c09680031bde012c21884351c0234640ca8d37050a107467d428582a60b9a13ec0030026051e1d69318800b04b423087c90f5e001406580c91bde36941ad93ff1075001623087cd028e00146f7421d8006020c00985312202362c1de842d083a0eb425d821d263209f210ec08300060eb420e801326121444983821d196909f60968461028e1f3c65a8cfb0066059c432805e83f3004c09680030a62381498780cb03f244046c583bd085a051a0fcc013025a020c98781f9197609f470280cb070237ec025803324e507e66fd804b0026000c0418e0501964c3c0968381083a341c01a82f2813b000c04181f9013a0a141d68cba85e74a6c383817f0e4603b49258d42850b000c04181f9013a0a141d68cac850b000c04181f9013a192c32186bb0106000c10a80830006004c35282850a22)) (q (ReplayFast.packedGroup 6 0x1c6185945480df00ec01f83250656097a00dc01b228206544e389b300e2065400d89b300de25140d3881f08b645040ca89c7007a01040d684a70966259ca3f895b0f56036a0d6d141032a06b44e341a7832a006c4d99141138e075410481a6835b235406d41a7a28206544e385d523562202037c1d5003645040ca89c71366069c453806f12fe06b48f282098de2129c46a89c0835b06540ea801b1366233c0d388a704f224cc11c9141138e0c2c01f88270eca247c8598994834f00ec020839705e501c637a897e80df45040ca81a680db0a9c7d9406b87ea124200dc01b032a01b4035806f00e206b48a8401b8412075400d9141032a24cc1918239228206544e385d9060a00ec01f85e50512098c3fc84a717f907560ca88f2803b353c214401b8036450400e401b832a27040ca88f3007600fc4048195114e45040ca89c7062a233c036806b003600fc037807103fa243c17c82e3203e40c40ea81f722a20aa44d3435986b2143c2898ef086b33cb428a8ef286ab059c0a98e3c869308e4530434783aa33f48679264867708e411b888485a707dc3684209832a233a0dac4d3241906561699141032a06d44d64201847210aa0cac2d30dd61bbc0ca88c9118a080445a4195a2820b4c30681950dd626ec104803d00821afc23b832b27390656169803b007e01040ca88a10be2098c19bc5cd07690656169860d04121bac4dd8337048a065219bc03b007e097c450827910f600f401d892f061a3c1c7308167037a3f420cac2d3066e0654477433785420c8a179c5f107690b9e3369204832b010401e81950d7d0b9630387f485a71b3c169892b041212ec46a42d38d9e06d600e81b5097644aa00ec5e300390aa62ef803f00821522151c31b10110a1633f827d85e21ada10ec03f008217a42a54215852a5122104c2090dce1ba44ba420992f61bbc4d64201897a23520fcc6950afa1ad20ecc68d21a9070e1ff84b321b106d68a081b50dca1bb44bd41b5849a1ba44dd41ad807e010433d85df0a95069e37a89c6832b196c4c7418d8a5235d20a3c03d008219fca60865b0851046e950848c821b3bd4a008f7a81fb38ac77681551db903ee0958f1481db177425a40db8de22702050c0c5049207643ac87550f5a1c541a480110141034e135827a80f301d403c92e121b902e6208841b0cb902a6533809d8556283204cc253238902163748a1881071a442bf405f80060d142e285b50769017600183450109015e997800280ab4c6406980cb093a07ec02693ff1b9e364402a805d033a015a02ec5350a5e48546bd92a919f64cb412293b680af032c06980030a6a14bc90a8d7b00ae14e4702849d009a00ec045879d0172195c32c80f7045a00ec32586570a6214cc0e181a326ee439c09d845680ab032c29a80d30a5e48546bd849d27fe3644026803b01161e7406d81fb00aa1d443ab872700ba346492882d5065636ea02ecdcf007603b40c6931b19f60aa407d405781a60cac06580d3093a4ffc6c881fb1b9e14d429792151af6015402b86590a62190c6dd82cb05462d1c9a487530f260b940fb8abe80b71a3414a859e80270cec1ac4005a7f20432001c00300b6004c002841300ba017c02d405d8a2a37fa02dc05d0006001420985c50b6a0edc07e8147032a016c7028db10106085c6e3405b832a017404c805b043608646ce4099800614c41bf8375023637bc3a480530152440202dc05b01fa02749ac801280b7051c07e85b50006001420984190b8a0edc009809d024a00d402e805b013205ac076837f1b524bdc68f821907e2011c5a441958b7a16d402e81470c4203f40018005082617141db8013013a049401a8531034e06b4100808306fe14640da846502d6362c97b819522b5020e04e8003000a104c0098e13010605ac025837103f1080602e85310a6a081c1008d8483f3004c04e8125050a10246a180ed1a4506d60d385bd0b6a01740a3862114a1020e04e8003000a104c1c480131c2637ec962936b010506b60d380050b7a16d402e81470c42000c2098419002602645288e04834f051c07e809d00ba000c00284130832004c29884691b16069c04c8da51c0a37bc10c837526b1069e2988003000a11a46c585b508ee16f402e81470c4206146108c6b12ee291c009809d024a00d402e8003000a104c020816b255636a46f9821906ae24220a3c0050006051c3599406828f03f42da8003000a104c2e283b7002602740928035071214bc29881a70b26481c2cb846903ea081c1148d8b0c7206b40a3805b02d64e3c6e08d811b2e37cc12282a706e226420a3c013013a04940da93590e8e0dc43918146835b027400180050826106400980991b7635ec1aa811a834f01749e84147813a000c0028413002637cc6bc8db902d64d5a08dc0fd002602740928003000a104c20c8099036903f602e801301a7032c0648da481531c942da8003000a104c2e283b7002602740928389008216f42988d8b258a4dac21683dd01161e7406d80fd25f61cc49728012813b01740018005082610641c480130a5e14c46808cef019202748808d8b258a4dac1de84691a06338c27a811f0152164c3068cfb036637341f340a980060014298809d1b1611a423280130826106468092c51a0613d4126805d0b7a16d4683862105a502760098003000a10642da84130b8a) (q (ReplayFast.packedGroup 6 0x9442f8831b04de0c140bd814502920e2c27483910efe1e0486788252356168c89944e9a0f623821c5c293052a234a0bdc033006a05ec39f873d0f02433c1c8838b0fca234a1c5c239115109be1828033006e00d443c892d11da0a4c1c5817b04de1d0439f85a322d61e042a082b1131a197c2a48963096e147a1c5c145071605244aa927112c50e2e149852b0d1e0e2c83d896284df00cc01a826e87171b240198035029215241fa817b0e8618f2128d0c5060a0c8c33f82f1071625e4496889f046e15644d589c504a251b435b893f120e1a5c274895484a300cc01b80390ac6161c4c685db0a7e45d412845598dde27121c5c565071608dc11a88ae87171774019803704a21d8c3b087650fba433c413838b0daa18bc2b591330ab115ae2b586e924c225aa2b5d2611325159644886e91149156648c86f512490e463348390871700dc01c85d90ac907860f0838b084111ce2ec847308a113a623088c6838712fc0e144df88de138429244bf837a11dc8c4442f89ba434a157c4e308ee46820e1c1c313160abc8c18950855f12c40e1898b055e460449e42af8bfa0d5c9be84bb22ee25842b184d107ea1f1422f81bd0a4d070e25884bf03860abc463842f138a1a2426184e109c6255449f84df299607dc48344df8fe220cc371442f938a231c4268037085e255423791f111da19ac483933f09d226aa217c8c728ea258c26986e3106a44ec48381f70ffa4e8c2178563135651b449f42af8bb215ac3f187bd096200e400184bb08ee15641578527038206fc26f833b108a20f464c884105a6210a157c03900061764333856b0fc612ec2ac87eb0f0a1ef415788bf0dce23322acc67108ee01ec1a784210846194c326867301d10abe23b8037006a156435e82df05e212e441f884105220aba25cc4b90a4d156625885630ffa2404373890c872300dc01a830b2861070e2588559118612fc4dc85d90ad61f7441284510d8614ac2ff892904721c3c1c88873095a070c4b04559897e26e4494831110e512fe0198037007245f48b8898b097e19e436f94c511d60c1444d90ab1252176c3f582370ecd150601b80390cd615022a4c62f0c5a00cc01a814902f64b6439e44b1896245044cf451f806600e401a8351216639d4792825d058e4a34013802b2902438a239c4730ad512c62ac84b10a922662258c51f0aea15cc2b68571006600dc258889704a208d445d45718ae21d82258c4a71092179414486250b22497c2e083b7014e006c0df84b08ae717642ee8983112e15cca4b899c8adb15b440f8571a19e15c22bac99d0ae71b944d2457191fe22eca0a8bbe8adb1b5422886610cd2260c4ce88e50b0e11dc92e456b806e00e42b2c6670a8115664b886e91349152637389a48a3f21ac1888bbe8a17080c102807d005e0d9200dc01b0b290e9e00d83a6881b006c20645078036189a27ac01b224d06e600d81b8853b006c14e44e980364a1a26fc01b2505053600d814c880f006c20344b98036466a25ac01b21c912c600d8898893b006c44a44918036450a1d1c01b07450e6600d83988803006c20044878036439a018c01b006101fe00d807e87cf180c1f344638c9e1ae2230c1f7085d1176090801088a3199c851442f8da24454a32442b8406474411186bc885314a433582910a6d0fbe1be83ee86c3137c1b04071852601c2204c4d11005100e18587f887e31a2c2cf43e989de43e21f3c68b10090f9636393fa845b182411641118bba04421ebc53115650f4e30194c2859b037c166401386de004a165c67f05950b4633f82d086770ff419d43b98d861c420d8c6c7036108b61cb9408803b17dc1f2401180724d82005c01b071a08b48b1400780161c5404f8007002200721c5c01b06a2100c2008399014a0ee21c4c6e712f90e06375824c86f70ff423481c886d71bd44e440d38416464c069435b86d6216a19dc053009e11a434b845885e714342849008859f0e2c1a88598859b057499042a98cfe0b3a151c1532695099e2f1927a84bf16046b642098036435a0f8c3770072032c095870683ab0ff434b916c839319c421241ad825614040d94113841a0b5417487350225066634b8671232d065621c8554828f00a4016815080df024c0a8819922f100fe00d807f229a08b435b403d8036013c0f8403b8cfe0cac16482cd044a07240f5401d80720ddc8d4401b8036007414794c10cfe0c94a0e401d835a075433385d90412007401d88ad0472512401d8209028e06b4187806f111500ee00e8209035a075433385d900760c3c25a403b807a007410481ad03aa199c2ec801b007600fc0ca86d5103e1bc48679415110a0a8c46041958412051c0d6831100de2142020c5b30b86099a01ec01d0412051c12f81ad03aa199c2ec88c504725124187806f113900760d686d3094e097c0d6801d120a1bc48958902803b097c0ca89c1094e06b4378801d094e44ac460401d84121a1c0d681d50cce14a4361801b0cfe00f40209415003a1e7a0a3c1951266006c01f803d05920c6c18281ad03aa199c2ec833b028d097e104801b007e00f417882c906360cec182898f051e06b40ea86670bb2051e0a39448843b1ff466294148413065449941d5803619fc0ca821d1329051e2538146835b45040ca89c680e319a403841a789a247ca06dc30b23fa0d243d086130ab1) (ReplayFast.packedGroup 6 0x3920f8c72303e117ae30b8e7e870318344898729070117a630b8f308b93178ca41444b8bd619bc86040d781ae1cf21c5c4cd098a2902166c5ed0bd10a961c2844b04d304d424140d7871613f43a0838b0b7e16dc277850f1c16035c91d82a5071a187206bc26901ae0e2c2878e0b027e19242e485bf0c821b2c23d803f00ce013402983dd19be37e41e089470dd22502134c38b0e6a143c70584170b7e16dc31182a50d360604194832d04d23772152c6cb09de244c3778c3684d336bc6e28d411a0a0a9410b82cd024e09a2329c6530c920e341c384528e83061c197838b0e6a16dc329864908ae105c8a487410b7e188c0c086cb09fa02a46a0815d1a091d061c5832909fa377239ac5090e690e2e0c58e030b9216fc1ee86cd0d960e2c26384cf1776317c5208311065237421c5ce0309de1b34365838b0e7f1ba4455438b8d9a2fdc5d28181071634e239ec73f0a2a1cf239fce030a02357239ec4fd1acd004e1e087990f66004a39cce5502c23de239ac4fd1c211cce02480451d311cc6398904904224082398c213042e4072395c72b0e62086410590348e631cac814820f20991cae106821b042e40ba054cc7b125602a450c472989de1bbc48947278dde0932119c0fd02da08ca385c15d02c2388207ec80b01f9001613580048e0f1c1c38541138242044a069cf291e46034c780400786ee001a392c2ab14c91c8651287fd13c51c7e2648a2e8e330b945df471585e2526a1a5c34b00611c461fa919528fd1c3e33f942080b30df402c470d825204b40978eea81ff014c1c380fe891f0714111848e87e305241f8411b8292046a385cf7d0a2a3ea2383c4fd0a023dda37dcea11f8e09ac7e946e382b2054c79946278d82189a370c293052a2c72313c62715311b7e51884d314711b7656f84d315d11b0636084c9099a2a3a360ca9f098a2a5a344c68d0d121a2c5b746a59f4a14547bc429185260a4233cc279069119b60db81428cc7034403f465f8a1e3eea31ec63d1fc2143c7ef463d8a2a144c834463788d20ff434b92ef01d2452422c84eb23fd0a461488b5a8c6b0144111807e81070a440414347860e0d1a318c17302da3bda313c4d3152117b62f684c9099a2cba2f6cb3709a62cc22f4cb451676131459a45df89a6135450e45db8a2a144c84c45d18dde431a2d8ce731e42059c7f845a98d2e45222d2c5a50c2e184c7d545a59f1e18447c9459f8c2641622cbc59720fe14047f5459789fa14547f84595898a0fd408d458182924f022bfc3250d710fa660083e8801f05240074575805200bc12140d386de034a2b9c01726ce0542272c601078e5194200868d16dd0fa627283e9189515c610d8121017e0dd4870456d96c20a4459341c1950a450455689d3155e29f41558aab0dd2070223fc1b70376006a1edc29b03d507061ed8aa0837f07040df856d003611fc283456d838206fc00d928487b72abc1ed8a9b0ad706f421745658d2607dc1ab87c70da10f6e1ed84c30992134c5508a9314fa0aac55581bd0ab311bc29243db862212b40a4870507b6474c17f87010c764b5a1d3c3a5074d15562ff941a8aa305cc727422183fa088411186b68a931e1c21d85548a8f08a411782a883a30744154453f8dea316228fc6f3187d0636149818c89d311a4232824c891f0b2c14d81fc85fb12ac24742db81c2052a007c1f3099246da006c5eb0a8d001610592430e3602b4006800f0009042e346869708d223641fe819905be158c16d810b127507ce26488370dde1ba40f982fd078e180c58584e90dda1bbc37481f317a617b4a4442fd8dda1bbc37481f317a613a43d186350d1a152433686dd05fa2d72258c6950af619bc35b42fd860a12c417e41f38aca147c0f98ace8a3f14fc2b284c9106e100430183c70d1a1a2c2ac8b8e85b3111427641f38a7e1594264883708021dbc36281f30c0608e41e386310d1a1a2c5c78b711f6223dc2e885b116d107ce2b5853f0afa159441b84c903e60f1c346855083e718042d2853f0ad61da40f9857d0d2a1594377878d0d8a1b8428f8ac907ea0a5416c863d05be197c35b456b8aca132441b84010f462e3c34683c70b520c0c52e45518d16154229fc6ed0aca1ba45cb84c9106e1bb42b286e90a7d0c0e14a8149060515962f08bcd09d3450427441ff8d2a160c0ff43db906e1e8c17e863b07b5150631d82fc89d3132441b86ed09d21ba45cb853f8d1a0f1c3018b0e89d31bbc274853f0a821ba42a485598afa15460cc8b708a931ba45c9454189d2129c26488370dde1a2c1fa83c70b4e180c37485408a7f13a425384c9106e1bbc34683c728d21ba42d386030a7e0fd42a0c8010faa1f0c3388b0b0d2a0b942be83530d6a117c21e453f8dd2147e5858ad911ee2b92274c4c9106e1004274868d078e180c3748b0489d31ba4264883708022e3a258c30502921fa44f744018bf618da1edc11b05fe18d42a8438b829228b2173c6f50dee31041738c3e856306ec0db807e84df0e5c94480d11b160f6a128c251200205947f4425182b2055c83b41c388020d0a019c033006e00e401a8efd1c460eb477d417b838612c48628305006e00d412885f1063609bc0bd885911ae19a41c591ab104a1e04158829111e90e2e2ec85d5123a525c492417b8962431412885f1063609bc0bd88630dd221fa0bdc4b1218a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214622885d907ca209a427c04f0349212e0028f04909342c490648478dd2219a0e0c5d90381168e2d191aa908b1764038484392ee26dc37489ae807f013401f479d872e1e72420c3c3077e3a7a00bc46708d6005a41fc4fd200d20f616d8ad4907728b45148a11055628123ddcf0102a63e22394c1531e25031e0898fc681731ca405c4007818e001a01dc32700750fbe28883ee8e53191c3dd45d7a3a2175a07dc12501f51b1e363940c8dc31834394456d8dc215b240ec60925b505ee34d817a85e713cc17947438e86477a2f6c1250bd9205e30494be801b1634006480b98961b9c624454f90161bbc2a7480b91a22e6a404c71d15f61b9c57e4807a2820e0238ec6ef100d09ee8a08469070102c605f80b10e3a09ea403c6f5162520168a0875e8aaf155c28542db85b6133c2648ad285b72bc42638ada810f021c16d47bb8caa19643dd480398de12b46214389955209e457e436b87120dac4c0459fa0be167c84e475f8ebe1bd43778a6a8ebf29343738a4a8d8302f40648eb48c4f189c3608aa882ef3fc480881771ded1c2e3af8fb304263f3a1adc35b11050e161c2870a8bbf200c2ef8a1f09ae28ba401ca371482134451647f9a79a1fe426a84d317d11fe65f984d7182d1f3e29985310b8a16f4a4947cda75206ca22ecfe51ff63d1422e90028e3f12bc2558aee8dbf1fe436f815902de392236fcf7d02c639621c5c6df149a0e2c51b46df8dbe0e2c38f41658f9a05947be81711f5905960ab816520211f367f88fa102b2421a3e3c8030f9a1f1c77a81571dc11f1e3e381651da91f3640187cf02d21f32401c8031dda1f1c78f48038f9e3fbc0a98f9e8c2b414c845861520fd2006095811f1ea91b8e40086e31efa057c77b46e38dc605ac77148019f5a3ccc0a990108ff33a0c7d6815520211ef605e80c31c35175e0e2820505360b2a1c2c38520fa055c7d34385870a055c844861520a10e167c886151f5d07969db838482eb049478b410d821a1ef40f28e3902ea3b520f2c16302be3882006c1e50019174e2e985d703811fd6073815087930f2484947ed85e20ce23f5c1f726c51f1605180a7053a0c8a062cbc506122d0a05dc0c501750f261e48ec48f5b1f140aa81531c511e663d68edf0f323dda3d6c7ad0f32055471647ad8f5a3bc23efc00324e6032c1b78dee8f9f05dc3e3815f1ee90d561aa901884671d4c2d287cf02a608ca3e5c41907651ef640b810d02b205bc70f40c5819203123cec5f10f3a104c1da475582b6057c0ae8e708e6b1d5439a423f847e07141314611a0ae184405f8ec48f673a4475c82d51d5d184e01c8037204517a62f487ea86c70e643d98fee853f0a7c1b146118f7a415a2f5c6110c2617aa3c6c06900ca120a3a8c74314ce1bdc52545e98bd21f2c77845e98fbe1faa068d0270f1a3cba01fc0d1007d08ce3a886150bd10436119810c8fd73e9c7978153200d1f7e0b581591dbd1f3e2d287530f9e054c3098f308fbb161403f4185a56606143098da48f9f3e3c78481531fa51d4e80587528f8f05ac0b881591db91ef67b3906b207e3b143dcc12100090cde2dd833687330e643de8e7102aa3e7a0bcc16502f238e21ccc15702e21ee212dc25b073205bc0b58e2686ab1f1c1aa81551c4d1e660a981671c850f6e3cc8e88873339940b38f0a86970f6c7fb41c387320d2c0e143db87b60b223e6c15d1ef51f2e0af8f768f930a747fb400585aa0012337c0470cdd1d7614d82a88a9307dc2a4470b8eba401a119c8171dc2055471740fd846603f4385940f1da91f1e1aa8ed88f8b38fc0b38eda8f7f0c2418b8b5e80fb01f492347bd82de056472047bb81720aec3d447b982da391a3d9ce5702c23dea3d8ce3702ce3b422fac9f914960c2c50945cf872e4f1212dcfd70bea3ba2129c25304b6173a3d7cf1b02a63e6a3acc5b923ad0e163d783850eb238840bc8ef48f5f1ebc0b6816902e238ba3d7d3e102d605bc715475982ee4f7c72b43859ca24f7c776411d8eb204721b4c38506d11eb60ad8e528f5304ec8c747a7811a4d723cec5f1076d1e660b3816b1c3917d60ba8e4c8be717d42f940d381a63a1a3c9c66b0a7651443f141c3838600c23c6c2a720d51dd63ba8ef080db3ba40368fce8f0b402475083c91ff91dfe7849047054e406a3bacfdf054e3ee2025c04b00920114756466f809619ba08ec11d1d960484775472b840e080c39547638ec6047c0958f490c2a3d5a3b7c38522891d9e14f83648ec7047c0958f50853f14cc14f4761807200dc7a3475d9fae1854809475b808e1d6a06fc0df1e690e7e1ec839f06cd032e01c80cb0eb91d5606487548e6b1cd43aa4759824a1d623afc211042e3ed239ac0cd0e691d761bb92728eb701240228e8c843f014410f807e8bb7145428990548a9714042ed40fb8e1a03ea1c4c6ef07110b1633f85b30b7e0b142a5411d824e049408e8f3c8cc70134331474f844a08ac16446119cd2184473140bb8e9e3a6c05d8e4c8eb304ac08f8ecc8eaf07ac1544755a43e0fb475847539fa618447ed47519e1e1844784474f818602f470c474b871a120a39ec73d137a1bac4e447438de21bd412647418d120f1a39ec60d12561bc44e1470985aa1c22324c1250c911cd605f8ea08cdf011474740c5817e031470b4649825204747a045ed823e04b476740e58096) (ReplayFast.packedGroup 6 0x2ae20bbc58b0b1201fa0b2c1650e8a4ef20b2c60907ba4ef42be839e81eb414c75f826b2075030e35886ab0cb902f628784f9201102ae2878f3e8127143c7bb406f8a2a415202ec5151f49010602e9161017a1414020809326d223146de838b06221f1c057806f21023e7c0a48c13086606747af406f918a0e2c6de831100de206a04bc3851499024e02080bd0a0a059404b8fa1210e420c7f8812d035e1c4c3a38e730e464ee479080ab012647e4057c24b034902ae7f892ef28b2123c48440978a0a010405e8165146229343458a1314960314489830b01263eb480890fd1e66227c1258a0713d209347b681a505e202ac83882d51045024e0b28a4d26d2249c4728904808302f4282822d00820fa44628dbd07160ef41888177059a19fc04b80af21023fbc6ec812d01260544073923f01e902be6de81ed07d1025e020822d02ee0b3428288c5071636f418883e9077a051c03790811fde04b404b82f1012624340a84093810202340498ebd018602bc6a481b282ef14141168041118a0e2c6de831107d2051405e829302ee189c11b85dd060244f441591ab03db231c9e483e682ef14141168041118a0a4c1c58dbd06220fa40a2806f2866027c11c8301227a20ac8d585d5020331b463b409f8dba2bf204bd081077a245430683ef20f901be1f4838b1b7a231ca1984ad101631b2020c22d017a141402082a1012e244c8418ff103da04b40d787471a1a1c8c0808f2101ce05440378081011a1ef404f8e72812f010411680bd0a0a05dc8438097124d05de020822d017a14140bb80978be20bd4073809702a10bd685d865b039105de126891d113e40440bb816d01ce48d47414041845a23f40a280bd0a0a03148438ddb118e01040f68a4b1462284c4e88a3913f20fd43458237052619a4a1341ed9fe2421c0b583d11e42025604687f4808303148438ddd291a17c44938671012a108c91f81c9073a0d449f887a705ea07b402040958be2039c0a88095011a48f21cec671291a108c91f81c90d764fc43d3839d00811d161c383d8891f0ef430683ef20fd0f9e3738c6c87a3421c7f8816f1ce50e1651884d7144108b68bc80bda2c21414116819b070a068c4898fef210204b47cf8ebd017a06cc3a28717243a0ef41e7d07b09d90e160d181a1033608b428288df09da0ef41c28f9f21023fbc75e812d017a06cc6a4921c870b237c276819b045a1414062892506c624a41888ba9178e2d6c5668bb30dca0f9c126815728660bc46b18f4311a63f8c5e083d1079e0b541298fcb091e0e12494c05b18f9249652694331209244e48985f58bea0c641888a828beb2a9c1868bc4818b17d406289238bea0c4418b8b20922f2bf43728afa845b141448b822d1246231a40dd1f907322462116c92509da178c116881b0bc649ec493c91d0499249646384ed2866248e482892300b731246128bc5170a052402d48c7918e31f2491c4ad289d247644f887f118e12b45d982ab16e9246672881631ee9245e0cd907a9227292c9cb89d0921f082419c490d81ce1f22484ca4b271a2932483c685184d24169c68a4a92072d0c5a286e7167d0c564828903062a45a2482cb4316420c3c53a4903954e0c1c5e24901824604bc79e40c981923f547518fe11e821ee47e4411f8256047c7a948ff84a647e247cc6e90dda30f2061c0c3017a387247bc64d084123d650c8a01060e2762479ca1514c60c3c4ea485d8ebe21720bbc17702d23cca477c935164e0c445ac47bf8f7e2c52476cb2313fa298c1858a1491d70ffc0e440c991d6032405e8eb291d73f5405f8ea284870bc448a41cd82423d020e3c1c70486073416548e98ce6193c85d48e585121fb20e0c5dd0381238618c8a7291bf0ffc0cd90bc91af0c3c18a89f6813b286404e8a6691ab1a2c3468b6c91a73d0c800843520190636364818c919b41ec0cd91788a0b14147e148c991922332468c6712375233e372824c919b233427c850120191416284850d0a0a4012464c4f3119120863668820919b427c28990108fa71f4ca3448c98a0a143480748c7989612b452648c5974e2f1a43fc87f1789230e5e986ed14c9230625584af111122fe45a91f911191c963928bd29177312c63e84ad15522f1c6258c7d15fa17740a4866122dd22d62099410915f3c340b38e668f631ec47a140059d8e41648369041000a3da2392ca150e4a2822052c0a503850f6e1ed8ea4910b1bb444248ad9cbe3c0c0b38fca8f9b4e6c06487cc915731a45de82ab16fd027604e8a6a915312bc2558c56914f50e4372887e91032f1c5a28b8718e2220457e487f90fe31f2442c6f3110922960538852914331dc5e082ab1701226644c8ef71cb2056c7be489f949a281c1558a12907f140441f484b9da63a2c4258f18913b2c442ff8c949137059c0a98e33022638ea44cc8991dc60554718489982ce054c72448918c0e224244bd42b142d076e0ed8a4c912b225437986ed14d5225653386e914d1224644394a48d4f16f42da86a70c39223e1c68620911718241f0488998b652c462f4887871a1892442cbdd16b22c4c5cd8c9711030b8c245487f85562e1243dc9171225214e2f1885290f300fc311486b8ed20d244b94863908e21f242ed21314c9216e5da8aeb282a2dda42cc6af0c49215e2dc88558b82188a40ec81d0b723be2429c3bb0c45)) (q (ReplayFast.packedGroup 6 0x40411084ed036611f48978c9927c60e5ca3680d5271506ce45a847d036644ba19fd31b1aa108c642488128203450401f84c3044224a408082258dce2f02080c31102010886101907a839f073c5e04101820208943458221039d036e06d9464844b1b9c612422190164324404421f982612b46124203833600fa0e7c6e7178906ce06a8c99003651b2077c1671cf1039e7758e4f02b63dca057c0af0b61036e85886288167039c808812b20e100fe8a0803f01660a24489828d04e611f423d8491043e23ec45b886b123502ce01481b301b602cc52689e91426281c077868d0c061e94a0a41b3a2820c143f680c481df025c9bc838a8167036c01f802901664da489781b2816700a401f80db08fa0894059831b0046103c20b81cf117e178c1f4889928b2046431286230b7a03ba0e7c88704424de45c1839d28c21aa41d340b3805200fc1129141064619c423e80db007e221c01485e501664da40d98609103a5134354801b10f2213a0d9c3e90dc61b7c12594588167179472d847d016644bc1ce801b0c49039e82e90710f9a404206dc145007e221c01481b30fda0c6c18280db149a28c44f48a13140e1a34301862913961e8489e8aa5227620e451c83c707fe08842a48a4481b700fc23e888701b623342b985910c49036e014803f03661fb40cb888700ea018c06d841701ce104416382bb0442080c0e78151011a03620e7c40d219a17340e740db807e207401481b30fda0c6c17881970326008c8a088cd291a051c1f4833f01b6018c03a84130a8a03643e28756844319c423e80230ed21a5491b81cb044106ce01f80290366089619c86b30c4906ce8a080c5028a00fc19185e51cb606cc5268a4b146227a450989f9140e2914362868d0472443c14886690a5607dc3cf8d570f0e10dc1e941b3807e450419185e51cb60914945819300520c9408e847d032e221c3068225119a52340a38573040a524410385910462518412e888b01760fa43f9841308ba06cc9d588ae844b00fc8a08323064a4a2c0cb8193004600a440e88cd07d20cfc05980db8fe603cc3d388588167104c45240af8c6239640b48e30807f02cc193832b228200a423e847b0ce2036c1a08909071202bc331803f044a14f21c4c0fd0e9e0b2406a8257296d0d0606291790681036e23d847d0166450406d8913073e12d206dc0b308fa11ec06d82730712106420b8411076625dc57b8b81178204041a486cd029e4f1c635829d246d0ece8a0847d08f60dac25a93b707650e261a3832b22820dac25a83d7096200ea06dd141121219c423d847d01660cac1938029018a4a2c06d8347919a040206dd14106d6202425a81e507ae129c25886950ba6036c5e28b431afa2a9c1a38c6681b71b9c06d40b3805202cc3598339119a0c14080914106820c6c48489290baa202c1eb88090dce12b42588bc7077a123a1a0c101121224a42ea880b10121b9c25680db978e01c45a240b387120d04014847b01b60f44057804d0166243a1e8c0db07120d049bc914100521fb406289090466040206dc38906824de48a0832513421a54182810101b60c6c1eb40db8202242406d89288713450401483890fda031419c86ad12120d04466948d12520404166855b01b50e268a08909064a268434a830522820f4418d88cd12520e2408043d79012153c1c48bc518de19e455343899012153c3738bc718e20e241a443d1864a268434a83052282233449480db02010d061a0832522820bc406288cd09f10d068a0802907ae0f44a2c833907ce0c8c484867f0d6e1a541a084238b4a1d4c0aa85ea87cf108c484841707ce16161f486de87cf105c9b443d187ae450434d8029032e1cd419c830507a20c8c150867f0d6e1a5439583410b3e1d4c9c483e70ec606cc3a4879505d620242a786e7091631c21e8c33922820c6c1e8869513410f461a083d10b3d13e61f4861502010f5e8a080290326092c19c84230646242433f823307ae1ada211c305063624241198c2118ee2bdc59f8bc117f64b74a3243e797520f9c5e34101948e308463b810109f10f76312891480530cb401443d78d2a0d066108c7717022bdc5fd8461218d0cfe6e18cdd1b5a34842c483d680530cbc09f80290e9618940b2d141122900a6014818f03160594312857d073a11fa041cebf20ca3d848298589207500a68a08329037606040c7818b027e11ec041859d07b24de43e7839707ba16fc2e1948f067e00a41a090df18f2108c2c5408388f60e7c03f88cd07d2162c2b186350b0a08a42c6836901060b2416584170832041414d83b3014a244c83f80f520f22b541e08ebe8107031404180f51011162e2cf890918ea2f045c08c45052a47ca2c4c0bf0f71152e2dc85c10c39020e47e8c2118ea318c8638c4517022cfc57b83f50cce020a27ccbc1188a451c57b43d1a712036c1e8448fa7fa31a2211d22d118a0e2c08085a50292202a1f7c67f1fee193c35b43e789ae2e721e8cc771842135c5fd40db90121b9c2a78bc718e2036c5a243bd989605245e3439f86d625da1cec973129223ec4c0893908c222da1c2d1a30c6a268217ac5151d850b3663987fe845b17b43248ef2844f0a24a2641ed9fc63bd41538fbc83d3089c0f440bd817a07b2049c513012502f62a580bc83db152c80784fd200906be0d78abd0de62aea0d7c6ed0dd2) (ReplayFast.packedGroup 6 0xfc40de892b0dce10dca328831215e10bc42d4437885e2fc20edc1bd03b62e4c5af8b6909ae5194418911700b62dec375842f172d076e21b81da889719fc8f491b10fda120425a443785ee24aa0edc68b03b62d7c5b48ac91636135c1ec41db83b610dc3738b5c886f1b9c3458b1916ca2b1c26b8230881b207c22d88250d860fd425693ea88030fd40a484d101ce016a0ecc69307ea12b40a481d887ff0fdc3758b5111da08c458543f796aa2c3c1ecc30904610f5e60486eb18190f463758bd8878b302c3788c0e877331643788c5c868f14a4428426d8ada1a4c1368b2717960d1c5dd426d8d260c441dc84ad029209b433481d9013e1684035426d965a2d2c268866704d90ee659d8c4d12d214a42ec83b9094e12e21a3c5290bb212b41dc431f837a10bc5be86e716ed0bde34a871485bf2df45b58b8b095a06ce0d9913884db06c4228421f862e0c4458f41db86221efa0c1c54127e9025e25683f50d0a13441ab910700e31c443eb913b0d3e20ba014c52d07ee355a006d141043e00a450981831226025c525800d03b601c412641cf869e0ec20c1c029012e292c006821f10ce293418d8289119e0bc40e74097805229345188a4b13f2284c491868b012e0e2c1364097805229345188a4b13f2284c49181830d164de404b826d846227a20c1c1450052292c4fc8669149a1b145188867001a284c491829304da274419182370602076c3af879f227a0934523882b04ce479452284a727d201041fa818322f228e2136c029149627e45098923043e27a45268a310d1608c4a198096843f00a448441d98cd20c5c36a83b9103e16ac9f741c9a19610020dac395222251fa0cac0c10b35039e1498665013f1b24a29405b82920f12014d141001a016c014809f062225f4136887f0499027ea1c891b04da0932014c05b001a00a4a1c824d178e19c40fc8bbf0bf62d6c5d4868b159a11845ce809f118a0f1c41a913b296a1ff204fcb5b0ce207e45df846128162e72014c029049a21fc014824d07a21b943308c2715fa2e1c14a88cd0d920ef462588c726020fd43cf87a31aae1c042d5806a8053016c0068671005207e46378afb170a122ca0a82df0f421af489d91ec8053016c006802900e319c40fc926905e219cc9ce86bd0d02158c33880e70bb207243f7883100e231c457e87fd170d01c60ca8071036a100404f84d30ffa2dd20dacaf5036a310a038c2f700e106565b68adf0ffa307a038c7e3103e01c2073caf316fe087463040718bb2199c228853b094e0d144684029801a016c33881f90052309c5a28c710cd22e1c349856d0d922bf411c83470bfe07dc3d0879f0f0e44ec0ca93e88053016c930800d11aa19c40fc86c900522db456f8c1f16623074a0a823903ee176437f807117c2129c978821e8053039c00688d50ce207e40148af3167a2dfc6308239046214ac0fb81d9086e1e1a014c0e7001a19c40fc85d9063e0f5c40f86d5095a200c5748b7500521184139912f09e10f5e41690cf068e027c2008af4868f50544098b16863f176407382f70fc6207c36a84a711a223ac1a2853b0ac61af4874907a85ef20b4867946505ee4de40a2862923aa2b1217bcad5282a2d8a136c3050bea03141788289039f1fb423f86bc81d30a5458b405b801a016c5e38c7d18ee0c4448a8b8715fa505411c86710f42442489d826d18e21a548df80e880b7073c48a800d068e30945c2805b15f60c7c17b910f018a05148f4867318de193423091c0863f08e402d8b8518ea25f448a87a1221244ec1368c6f063e0cb419284b700810d1e3738311068d0bde57d94151709072633387e10dfa14ec8e186d481d32e1c8f48b450d2a04c46138c690a5219c41eb86b90d9a0ffc17b80e9096e07221ebcc7d0baa1a4c40588c707ea0ee21d9c077090e0f621c1c1ff04110c7e34a949884430e0c22540e78cd2199c59e40b38f5a039a014cae916ea0d24621400d8052003401fc89f049900a601f831f28d60034059824d07ae00a4006803f04420c7e01f83b3063e02cc00683e7849a0f5e45388ba816702cc83d43d18d06241a059c03f01660ece33b84c128450c7e18f803f001a093422f8305063650e4453887f170e22045a28afd0cc21a1c171860723fa089c3f3879e8713224431140b3801a02cc2fa8145049a50e443f88a70cc22aa45c382370fca44f44158a49119a2472059c389007e1834006824d005209141448887090605040cd9433119a24741f480b287130e2400684a7028a0934a1c88a718fa2aa43308111103e433c5a04389801a00fc0148221001a12dc01f824d28720c6ca1983e910fe229c2b68341a3e6312a110c289110e467419c403fa28200fa101c13b0edd00fe006887b049900368a0803f001a11f4484847b044213b44338491225d00368a0800c82031a4c14a8d56801b04046138203007e130c0068aa920f631f462588c7071100361a08101184e080c01f8029001a043420c907b0b9e13b21cfd0071f4e055473e400d88f611f463e84c320f6231c006439da25e0f3a1a0c341020231f455484a7184e080c01f84c320f6312c1c4c3f518962f1c1de91b729a90d06101803f068241ec3ce84ec8683040463e84a708f611f46138203007e130c006cbc70622260483d80a7077a312c03f83f5001a123463481b38e0220a42284101807e))) (q (q (ReplayFast.packedGroup 6 0xc3454e81bd11c901c6345920d106242bc11c913516f501ae006801d28ea069c035807115a22eec5d88ba517b612b4a3f86610fae1c0489d882914922a2c04b8317164e2d8492f81e70c0e2f2c9d88bbe812f12b4a3f8701105211445e589dd012e2efa038c07102e212b434583f50dca0f7c5d040718dca2eda035d475062201c406084ad00d62b9c5f68c3f0c0a0e541a38c2d0cc212b44ee8c350a561fec2ee81b1152d01ae0a484ad062201aca3f84d10fae1c04382913b29aa039c0e48685080227740ec81e715620d5c417869f0e21076653c8b4f0512516c41741c996222aec98081e705262d5a073c311095a51fc380882908a2052426887051602443c16f406b87ea05242568311181e1a1433081c908a2044436a8c03151a16840f3806b01ce2cb20e4c1bd07ea0524256881f08b612342618af8818301c4a3a8c5d0cc225a45fb8c1b037a0304253918907f611e4248850728fa215c2b1860727ae45fc6298345189a20bc2ec933d0a75030662e8661062203042288111189a2a7c0d8c28928fa170488f40c198363174330840d16f901c6188947511fa01c42568149018213542c086e50e0a1f54380862910525354571845114da0fd457f828903ce50a45608b030cd20a4c9f440c181820c4434584d30dca432456b4071a8ea06c403886e5182d01c603886e515d901c626b868b062248344189117215e5054372807083631b945f941a7897e00320b8c6e5175903063728be8815b01fc248825e80e32de489c8b66803b00340d3801d00e230ec6208bb117da30d42ea831128ea306c0a4839516e60a542f78ae680e300740d3800d00e22fac61c8c3311ba51d467481db18322ebca348c19072a052441a883122d6445c2c08493094e0fcc316867108ee10841a28351241e30aa038c01d034e003449580710ad61b9c60a8be7185e12b426a81c90b0101c63738baa803b069c006817100e2325c60889c517ba327400e947518bd00761ab85fd0d1e14ac1fa84d1072a016c3eb87d50f6e44ec3e183cd07960074417843d087e183c1f1856f277e0f94363871b047a02b2038c171034e00340d88c0b19221a3c1ab80c117a6076462c84ad09a201c489c41d9a8ea0032060cbd70622302c64883570bfa1a3c4d889b50d3651d462c83f5095a13441ca913908121c443eb87d50e021edc89d87c310520f2c41786d1087e11441bf80c1041e048c2bb41b18be606c45d28bbf036a51d45dd41b586ae1a3c29585d50d8607620d8c5d50be61b0c0d883c528ea0c7c295868f06ae1bc41dc87f9095a06d218fc6f1192906c62f9856b07ae06c41ff41d9895a10a20d8c31108ee06c417886bd0ac620bc3f79117215e016c201831e83630d5c347852b0baa1b0c2b681b103b22ceca02842989a206d689c81b5273e1f5a0ecc4770ce21a3c29585d50d8619a40ec84290fde1f8437e853723560fcc2538421068a0d449078c4c8853528c4178c4d0ac645da0d8cb7d163a0fd425684d10cd206c48d543ff86224f2c62984ad02921c145c89415160d0f5e2ea8c0517ee0c4423b8b6b03b22cb417886bd0ac6087456d43d1a0f241d42198f5882e3069c21481711812323c5c98461161505c621481a7001a0ffc1e8800d034e10a41ff85f302e233a41eb848106ae1bac2478c5a82e300340d3842907fe0f5c240835709ae06f43758171085e2e5a240c6eb19250ffe1ff8ba3177e2d7c2308ace87ff17cc345856b19d20ffc18484f909020d5c29682f128ca45ec1fa8b7b08c22bba296cb391afa0fc227ccbf502922b645b4829518450ffe67483ff09020d5c2178b7b091f0e5402d87d70f6e44ec93b448198a210de02d8701106e51921ffc68b17ea432456c417189ba0ffc801817102d2425479584170a4910be1ab84d70d16519441a8831273e42bc89a442992561a2c214842f0dce2ed45cf83f5095a0f7a217c56b001910a60d3800d0ad61b9c21783110852313c5bb846115d510be1888bf1085312b48f543ff86d214920d3c00d034e51d42148c3b18820ffca3a84291762306c6208311095a1a543388477085e207c22891bf185910be0a4845b219e060a214c429183230e467481db17d618045d78b710d1a0f1c41890af17860bdc59944298dce30545d58be7095a052426a83110e0a18a457042218af608842af43ff8de230fa0edc6eb1879069e00681db034e2e6c6088bdd162608e44668c5f060644fc02d426d919a317a02dc4d100b5069e0ed81a717ae09b437882f717b509b65b086f117b61a540de8671085e11dca4d81ff17761ad41fa857b04d9069e0ed83ff052a10a417b81a68853076c1ff82950852069e1e281a7119a0ee2214c695062206f4338842f08ee526c0ff86b50ac615ec156826d07e618b41fa840d16762bc4626845123861e4a206c2950d260c4440f840d219e100ea0a8af087ff2b2c5ca83ff163a1bc417b8b9887ff2e542ea823908061bc4256831f1731076e0ed843707fe2f5421486eb05ee2f62214cba328ca20c434586c5037a2c943758bd90d2a19c4217847717721ad41fa857b08522f221ffc3ff05560a541f8868b05ee30345878c5b09ae51c40a28c2287ff0a541f882ab0d1606f41ff842f08bb33a459c83d915dd0ffe34583ff09ae303221bc1bd086e24ac3738b9f28ca20c488b9139085e2ed221bc311052a) (ReplayFast.packedGroup 6 0x39dc0b38f2687830f0472543998c7e191422b415b9ce2056c7cf43639e723a5c7c885891f1502c675280b11f9505e61b1839902f224621dfc3bf07910f0e7528fcb1e863f8c2c48fd6806b00d401b8ee4877f0efc1e18ec0879b21043c2422d9e8a3f647f28fcd0b123a9a091c1a90c9208b40918eca87830f0471281551dad0f060b381531c750ee61058efe82d305a41dc437d86fa0ddc7fc43b79f46054c79443479f2e1ca47ef40fb81f61c341e042e78eea0b9a16fc3b71fd9030606082df068d0f2e0968900862f3fb418b8f9c878b1f4434c947906ca01ec8754151811a05421e0cfe1024e04ac779437386e60de48464151a91a101c08b81508253160c3ee4125824a3bb40948fec809301240228eaa824b04b40928f1c87731ebc7f543b7a83e3e721d4c24d168a2c5c1558b2086ff34c46a9815519610d4e9938d5084df41847ad904f04de3aea19bc5511dd50c7e033806505f10c5e0aa8e6e85cf3bc479f8811200a1cbc3919258853f058472940139eea3a747f380131fd109be2c4903682d309bc0ab81691dbd09be7bb815d1de109b6977841708ad083e1be929a84033e5478881531fb906d61c387668367420c21a8f608133035404c925682b7056c78f411b884a0ea4213409fa27e4a7a038d14101ce027c0388b330dd22cd2038c09f00e2039c08d8b5916561a2c266860106021bbc5a88267169a0d5c466837f04de2ce208dc0e70dd201c4073809f0602039c08d84af0dea2d4c47788cd167644e4380882908a249845a5411b8dd22cb204fc0e7013e0c4c04f80e7066e046c04f8071193e2f74477868518221004136411b81ce1ba418b807101ce12bc04f811b09961bcc5ed8293036631740a48201227106ce07386f316221bcc5ed8293062e12bc83d91b3028a3224980913708a1046e3798c0e813f01c407384ef0236027c0d988b1175e0c245d78ae504621a345b841b3832a046a04fc11b00e2039c34584cd0dd223340d9809f036a0f6414f8601099a1a2c577945d0e3e09ba0dac601099a1a2c5dc84ab04de0d4c1ab8718813f06cc34582e7036a0c248b986ef18ae320c335809e836b1bbc5ea41b389de2e8c5fa84f1063d046e03880e709de23bc08d8c4117622fb42578293119a0fa460d814904024a7a08dc8ef00e2039c27788cd07d205ac0d98bdd18be0a4c1fa811a836701c407388cd02d613bc1f488ef0cd20edc1e081b5077249840d9868f013e3134228881f219e083a0d9cc53036631fa1dccbbf17761a3c1ab85fd04dd06d64778669078213bc0da86f518b20ee486341b597ae2efc5dd85f703690f065d28bf7180a0ee6347809e876f0edc14fc2e5004607fca09829e876f19a40b588ef22e60ab436a881f08b60edc89c853e876f2e949688bf6853f19c434a82e503fe0a7a173c601099a1a2c17383570dde315c454826e85cf13bc2e8426f872a51fc38887d70a1e49aa038c07104de4504173409f8956027a18fc30923d50b9e073830105ce0c4e47c851f18810c0618f86e90dda2d52173c0e7035e0c4ca05833702d60b9c379830118bd0dfe25784ab16710d1e18888e085cf31745ed82e71575027e1fa82930292027a137d43304dd0cde37486ed187a2f6434584cd07ed0c7e5ac86f316ad09be03880e709de430c48a407181ce01c418f86091932178c19b86e9225e51b493d826f0036450423f8323018211f44c24337a8660c7e03880e703c2039c03884cd0d16450437486ef16a22c2c1ec8bd483c345040f040b184d602c2060c2df01822c9216fc31306120c5c54441e18dde1ba461c41a78dd22d420cac6e901cd01c609881e1032a182401183971932178c897946d2742018493d828d092211fc1048071238a50449f18d8b116a4e4c20e819f028506560f0914101ce502c16f914102d606540d38b2716b20c7c53c41a7a28206540d3816b06021bd45eb8ab7063f53540a48701259d0c065ee8abd05cf0a4c11b8149060244fc96741a7834e50bc18b8a7885bf310437a8c3a84bf10c421d8f5c83c34504a1980e703c2039ca05825e813f027c967425f82d623bc2b6825f0dea2f5c62c8b0d172a50540a484c50e09097e0b58bdd18be05245ee859518bd083e5dd840316f908063828701060220a42d141e185ce30ea0cac53f18bd05be5788c5303ee2df20b5c4af0956317a0b1c3c1032905660b1816b02de056471e416b9f22055473241639ee23f5c0b18e4c82bf057c0f0816b02b23b6a0f0d3ed1e2d057e7b98fe302be3baa0edc1db1e2e3f8c0b38e6c83b752140b5816f1c51076673593c31fb907262f183b6836319c423b84bb21660d440f041a796b20c4c55e4171a57a5192073d14100390306184830d14ed025e326842680e3205c1cb888d274244bc6c588ff066d01ae11b9416803b007400681bd00b7138c57c401d801a0074a3a806b00b62f745dc8baf159e2e8c0de8b5f08c22efca3286071062445ca3e893128fe129c29383fb08f2124202dc06b001a51d40388b131882304462f814900b61f6c89e910f173501c600e800d19d201c40a480c1012e2fac5728c3d072a0f4c34187d2812f33a404b40c1829233a404b8beb12b22b941ca83d30402124c1828309061a1c045998a95106e06f422584e4812f1a2c21b84f880e333a40068c1915de1a2c22e8071295e316a038c071060a)) (q (ReplayFast.packedGroup 6 0x8b2053c501115e059c425801101dd02561fe83e50805020e0c9819b00e243ac94583fd00f6115422b8699225e005e8bc814706c90016000818106720c8c053800103020ce400b832304ba17940cb8193033601c42009179246a0084002835d0159001646c811d01a61cd41808005045a13f43ba40058a0214540024017833645e404a40018002005c14491f900e2062c19381a302f203f413683f7082e18fc34c91250182236c05e83b8802f0004197800100e2005c27081a5009e06e200bd14100020c9c1468289051601c4060808301fa080446c90dd002e0b7c4c28102810700041938289051601c497781a50986020c20b813b02f2119ca63408380020a24060832700e249c446c898503690006000808302470ca4a35411797362e643798b8681f716ec8b240eb8c12167431140838002020c0389271225e178c0258329030e062c0c781bd00e216a419b836301d60314477821f0dda1ba40a48bd881d7421c81c82da81a3511c126403781a200dc58740d18dda1bcc58940b195521b9455340ab8e7e31742638c0e810702c400081bd00e223640c58187065202ac20988870bc6188c312804b0776181c06980d10aba4dfc11493ad0182020a069c24d018a0dca068c0d1010709bc27e808281a30c2418040b1831e0002055c3fd08ae1a641cc8455225e0f8c21383ff070e189201bc6e91621000601b812306720c8c0368000806b50cca2c400186720c8c1228071006e03ac00083050c1a497c29186090c0e00d423483370156516412e80b7022e4bbc94c873127a6057c0ba86e3077e20fc3e680b08157148c36f883f077100d6122833900e2232405592ef033a4f4c0af80fb021a17a439a82170f9a0974399803521c23ffc880837c815711541cc9101235d00de01b8339228202aa025c04b0c4502ae191806da4be012e3128607286900de8a0803700e2119419c83230bca091401b8417110e129c00083050c1a01c446c846b082603440278117054a0674055912f048222940e1807f015a0774103803307721cd4025870700da0a043be87c1035a06a497181530792034a0d6c7351fea06b416d83cd07d61bea0d6c79b060101b6180877f0a2a01b2068c1a524be182405b948e806f450403888d900020ce419180ab0a4a00da055c5e500e221543b8403780e2000419c8323006e067497782450c1a44bc05580bb06aa02cc1e08899042e0a0416d877b04d61d340d682fa81570c8c253825d017a42cc12683a9036a50e4455887f108a0b6a01bc1a508aa0ff422b869924be182405b91010775000619c80710986139c27084eb0342068c00080ab088e0b64234866f039624440e281230c1a0c8c19b81b5048a1cc40f681a90602145406880b9083236ac6f48df5006e0dbc97141ed9ac60c0405c81ec8397000409181a300e21384055846909ce0cdc00081a10786130c0da85150c2102ae00081a100e213ac055822303964e6421542238bc2508c31f864508b2155c6b6850a8397000403884e109ce130c28281b4815701c446c80010346068403884e109ce130c05581238cee508a089c1551d0102ae19b81b50786144c82d906f1ed63b242c49042800301c427584e109ce0ce446c80ab088e0b6422080011222044c36586d70cba072c94782048227221c191846b0826229431a86248003450403888d90156104c429807109c2139c19c8323048a2364055841508260c1426181b50346068427582d90cde105c08e860d085a097492f87352396181c4488301110a081c0008515068e1eec1db811300223d8a000c11d00da3fd400040c79a36162417d40aba282068c06380bb034201c427084e709860ce4182860d064609142f281b505ce0d54059821705021ddc3ca81230446068403884c309ce13840da82e7034610b4055412386aa085c09185e500e210b41138c810c0e098c44281c505d20f0416a8d1b1136144c76742e7818e0a9e20e8852836b09341d4887f0522229c1a09438818f45040da40ab86b202ac28a851302a63e92055c63d0192143c35180c7015506d603881b509c20ce4182860d064609741d6925f0c4a181ca1a83b906720c8c12281a3034201c4216863d06020d6415382e70a2a054c7bf42e7823a0b9c1be8420836b45040d0807109d60ce4306832307fa107420f825d24be18942df8607286a0bd40da845885eb0ce419182450346068403884e1060a10b422782f5077309341b9c8a711010bd631e83b907ae3ffc1e9837300df01bc17a903d0b123d921ebc75b08421454289861300de0f5c97144218eb61cd4064870b0a1e00047e9426d87fa09b2206c67124f110266988d131baa01646e84037807200dc81242e385c60932203c4470f510b6e41e82db15d2135457e4175880e04ac0ba44079fc6049c77a440387324732200c46b0cd90fde97785a886c70d8c7cc43379182249a0bbc17722ed087e10f888883b307649ec833687e70fdc1f98e4e87ff4bbc20b9291233e11521fbc15702da38fa19bc3371fb90fce0b08f7287cb0f8c1cc842687c7104c58443df80ae109c320808e8417084410b820b20290f6609c94ce81433f9c0508ff280030a0487087770002489c3b043b9879606a4064423f842e0ee2111c223047d0f5e105821720650f4e288837706e2423a050cfc51f6e028472843c989fe0dc41bb909082cf) (ReplayFast.packedGroup 6 0xc740b4867f0032141400ec01d09ce0f9a037c6190c3500ce31e80a10066034c28986fa806718f4064851500dd006609d888721ee120a002c32700260c7448a8075016600641d781690c4616fc89783ad0c1a47e439a84a700260c7433f82a103420c94025875b023a0f3c27388b9088e0ff4222870f006642cc00280b10712045c10381ad0a2a020c7fa81a901ba037a0d6c11d0e6a0d1c37d87b30f760edc16a826b00223d2a00cc0b302d201d49c783ad0032044e2df947c80eb06d41938169016601d42f191f900260c7419285e910ae0ec431286230c0e150c154865b09460cdc0d640758bc64e3ca3e807510ae0ec40898624835b004c18e81a1064a070c1e183630a2a093445383bc8353471c89193550ed901f603e81fc818f0d3c21340b3802606b40d481a10346066c192832720f6004c18e84a702d202c41aa80b30c4a1e640e18515018e0f020e1c1c50eba46b200cc0130cfe125c91a80f3003243dc92241b5802606b618e89148163093443f94390162245c37285dd0cc20ef48b74117822e1ba43768b968353066c08641478892051a0c8c7970ef209fa0c4c6f317b505a618d801282cf104485e4153a1ee22e20a8c3f328c5051e4478268827b1ba46064133a61a329c6a8817319cd024e04986a4824b047c3519066823f1a8434f906280bb025c4c2805d0126143c14f41138c0e0b3a07fc1132019034e3518568818b1bb45ec40bb8c4618943038598814f0f2c08f81cd1fc1025e18b873902da055c7224095865e034a03dd4a700ad01c66af8d3b02aa32da036c63f012d012602b9256804b00948c883de807b16a40cc81d5070e00f201ac88700da1152009c013065a0002009d141006a01c42348012806b00040098071065611940008013269e0f72009c0130a4a01240cb804900e2004c05d80490326004c0008035064a0cac03884550732456448a888d0bc6214c19e8146809301c400b803500e2004c000804907ee04f2024c035000204f401a8013000204e417c832b045e108c31280bd11422f4a01ac0130a4a00d40098071009201ec0c8809480f701c401a80ff00e200d40098001017a025408a91bd049a0004038811505f208bc1198625114101260388035000201ec024938f01fe517a024c071006a0004053832506561cd402483ad0f55012600980bd2282012203dc07b00e200d407f40bb832616a203dc0710002004c01a831f00f645e491f8151014f0c943e3407b8002004c05e832506561cd4861804980e2004c00083fd094e093401a842d018a21fc04a80bb024a04540c9813311560be40b482df009211cc103820e806b004c000807125de43a41fb81a523f2450401a8af9122901e67ea850f1fa5004e0cd807900e211a40538079002601ec03884eb0002450419180fd031206ec0b340a780e201e434b801300f60004977919102720ff4010819908b208bc31b83870d960c8c06082b106fd01e60c7800100f2004c053813d864a03f2053c01300f601c40538417064605e203cc18f00f1028601b8917049901e6009807901fa0c940004079a28201ec0009191005607a4038801309c2139c2618323018205e418b841d122a0f640a981b5059a08ac28980a11f19004e0c78071002611a4009807901fe01c2009d14100f201ec8fc807109d6138427384c3085a0c8c06087c7075a05a40da89850a2a0b64009407980f601c4000842d25de464409c914100f200949b982f908d2066431b83230182261420440ff87fa103203dc19b00e213ac000807b031206ec07f813d02cf0cec1c18166827b01ec000833323f601c4000813d00f503fe0008071037606241fe81a90d2e11a40cc80ff08b106a60388001218604f62708333027a0be4960891480f7430c0d0807a82cf1a5c1fe87ab08d24eba03dc07109c20004195832500f6059c07e87c7075a1eac48a416780e213840b384691229059e0009191005600b403883fd027213ac0b386970332116431b838706ca16dc2e5889304c1059e03884e1122901ee0008325065601c4960815301fa1f1c1fe83ad24be18943d58607269e0be405d807b0c15054e09c82f90332008c31b41478c4a188c1c3860706c9005e270801681df1bac39340d986d6210a069c32701f902ee1a8867b084d02b64548c75095a311204ac3fd073249e2000d14100e2000446c81bd0129017628a85131cf6055402e4001a2820002053c6cb0836105c0eb8406800301c400080a7002d02ae25d85208003000403888d91229029e03888d900e2138404ac001122901b60dd81b7090e1892002c03715f62bf437284e880034504002800103360604038801788ca1492002c0050512030400093b7064e066c0c08071002e07940ec84a70b2e236403683a9049a0a44a1c887f0d3a03b2036c1af07520b8c53d40178002065c0c9819b00e243ac94583fd00f6115422b8699111a005a002c0010326066c0c0807106720c8c2f2806d000a3be4a3c928b0a42115425981470789020e7748eeb1dce3a142c48eca800b01c4000819303020ce41918005010610042f2819701b2025434c835d0c0e15840564095800206040c98197000a020c03888d9033645e419b80ab028e03648978401012a0f8c443857306ca081c05340ab87b61ec40ed88ad0b12096a053c07111b20ce418283b9023a02ec44280a70156)))) (q (q (q (ReplayFast.packedGroup 6 0x41978033000201c425d80070132105c00f853125be093452d93ff13e2535c0fb8a0a8067000401986590a5e14d40098099059648540cd805c81330cac0004071806616d432186db097600040198045000e015e00f85bd0b6a18743a88a51148e4b246b440458cb214bc29a8013026648541684033864e0002001c00303f6096412a801f14a20cc46838d691c0a350c6c18ce11b8e0a8c022821303e1001e000832f0a6214bc000801f0b6a190c00386db293a0e1ca5381130b2612ec963805700660a244898dcf1b9634bc02f91f902c6333a003c4c1000212ec00f8335294e001429792c700ae0cc405b824d14860c142b18273094e000c0198a4b0bb21144413916b0eca128404c89d103a602d4127809b000e01c43518dba816b08d44f44099803e14c429782890b25000600084bb0b6a190c04980990db502c62da85bd0c42007c0018a511b623814706930f01e204b443280ca8133007c2de85b5000a187c5288099065235a204cc01f0b6a16f430f8a51030a4b245234001831e0002019d2a900bd009600f933726461462000c033000212ec20b809301320ce498885c70b6a09842de861f0a5e06149638c6318ea2a8c18c8024806712ec9e8801f000a02c2000d1410066015c25d85bd0b6a02d44478621003e196429785310af2182c2a38229266a000418089f8816b12ec05240b18a5e14c42c98098814b007c48a40918132066c0484033806612ec00f80050133007c2de85b50ea2187c8e74033803e015c1c68579045219642a384bb0a6214bc2c98033258a195c0cd80f70646171c2da8535014a098a049c01f0b7a14bc2da85310db101c600180711bfa001c65b4039864a007c2de852f0b6a14c43118593030a442a00fc01f00a9008618780ec803f008400f851b00720344433914110fa1ba40984039803e008432586430126026400f80390b7a16d43118469016900e600f80210c96190c04980390133002c35b40398072007c8a080210a36024c06885bd0cb216d405886230596105c99a875f13f9024e19680208073192c321809300721ada049c09308d200842de85b50016188c04c80b58b6a5224068847701aa003204cc4690042034428d8127001900e61998020804b000c6b985391bbd008601c80250a5e14d405a865900420b2c90a85c70a9a09948e44021813201940108109004a30c405a8099007203440be4099803e11f4012864b0c8602d435b801f071a026205ac32b004b000c1a280b50072007c20b865700060d1435f85310a661eaca488025067102c632585bd0a5e16d429886430c46037c35b4039807201560018345016900e600f8417064a192c32186b7003e0c941c68039025e15340989141028e007a01cc5bd0b6a188c066801f064a16f42da862303ea4ae402a81570162037406885310a6613bc237851729221f3c31c8039029a177a0abc5bd0a5e16d42988c650452188c85441539196268c1a4890a81bb0c9c06e414781a211f44318490825f11dc00f40dd864a16f42da86230162015406e80cd81a20334093d14101a9037619281f5003e03442e286570a6214cc277846f0a2e524425287cf0c72177c01cc003007235946e18d03024e1f7a06ac1310ebe484a066c0d1100a291a012c01f0d6616f42da861d01a214c40c28a4714b21be406e401fa79e000c1a285c50b6a0ed402b864b0c861ad400f9311064a0cac00183450b7a195c2e385b521be0bc4012405580aa356c0668d4a803f16f42da80d5003d02c605893dd042235c205bc0b70a06357a089c00306ee0de46fe40dd81ba35ba068c01301a2192c321827c81bb14543c140d181a203740018345082e02d206fc2292151037606886b30b7a196429785b50a62004c2a382a92152319431140d384520b2a068c64b0ce6004a062c4cd099e24da05bc12f025a3532058d3dd1b390266248854c8127190c325857e81230cfc98d8d2502ba339a02ed32706a6329c0b08d24809713bc27080e6803f188c903401d8342004602e80050026004432a811305124a4c00f832b01aa0b2c7fb8257020e4a4c0bb80272429004602e8005002619fc00884a7003a02642d986190db6012c2739177051200ec20b80b1130a06bc18c94d1061a0312025c19b003a017400880990c120f3a00ec05d0336178c00291b50022004c06880d309d60eb405b86230096189430380dd082e0b0c9d6801d012626140ab809081bb19fc0a988b9056a4922068c19b073902460508079035e1bec123865e802300140cd87c700ba004c083801105124a4c2f1801f0122073c24840118346066c00980d109ce00148da83370f8e00441a7835106721894603860a8023004c0cd80d1000a1f1c33f91af040643dc223829b057a0adc94787310bae0d8c1e1825102ae1b04400801120e5034600287c701a2010420c81670b9213b2068cc99079d032644384828107034404186f30dd2270a041c9c90dda26f202ec005010603240cd81790656054420b80970d46017412640d3800a0ce2064c005033605e41538082816709344b7856712e5020e002819b01f900ce2de85b5028d006603480670af100160da80050b6a16f48a5400586520014009831d122a16fc2db914a800b004c00282c1063a05a419380190342068c00e8915082e178c025803280eb178c1da4019836a0c9c00980050576) (ReplayFast.packedGroup 6 0x4b43cb4091851a006a034c4770d2a07fc034949a80931a5c0cc83fd0ce22364024837a8023004404840e58022044a06fc01101e1036600880de8063004401840cd80220332068c0110251032e00882b0804b004401240c58022112a020c011008102de00887c8810700440df407f802211fa034c0110971002e008800a8037004400d4067802213d2004c01100110196008829c80c700448944053802212d2028c0110939013e0088490809b004403f4043841200460218011016e03640064043808613840ab4043867600440ae8043000a03b413d897717a61bb44db4043802246d448a4011808606f4008404380861b3c041815d009a0cec073404d80220ca402186cf010600440c0815d008601341888920809b03140088067065e0cec0298051009a013c065806912ba22cc032806301e903160ae806700861574188907b00d30044197833b008601440268c9907d203d48a74067831e0042032c053009a18241d083e080c70314006401180220194031806700d215cc1cd8011096e066c86640b789de0574025815701cd004664c815d009e01340d2804b002202dc242816c816f32640ae804b016e05b40ae804309ce065205bd07b12d1010e0ae805302ee1a6c8a082e5109a24c446589a30472010c45180d102fe0a8448581671b26054c4e4944302d21e1c13b82750f420484175913b0f2e15540728818808705dc8a0893100a60b940ae804d008605140a489650026030c0c79271023e4ecc05b4043851209140bb91411196014c17289a312622134306815d00a2010c026804f00260bc406181811216059ca1e8f871e6e3a547c185711f0905de0be8177139105fe009815c82fb0574a3b801282ef242c49882ab137905b619d84ec82d324c424589a282cf059c46540d989de450406c4167934607dc485416389a20fd421e415d82ba450443e415d9106211c25f835a82af1194076414d8d2215520a3c01301b9024633f829d0121050e5ea8b51060e2ad207bc4c501ed04e61b492410d6904ce00989fe8263122417f412f8c7e23da02cc43309ee0162096c21b01c9000e0a4800303e618cc31d870105fa16bc2d39440824f1a340f9870105fa16bc2d387a5060503de0a484ab259902e634880f6811f178c1cb8609225e023c05c9292824b28345358a351456118452e411f92b2232c4e48943134611844854113871a506403f40f78bfe07dc3b540c19ed241b416a904080bf030402f40f188f211d424840ed809e239a074c29101d22c8206fc405074e1dc206ec9f501ba27a4374914113e5037693780dd13ca037c93f89f481bf06f426f40dd93ea1a2c4f086c90bce277c14a82ab13e2037426184dd09c6279c4f183f528d220cc3e18d5727d214a44f691b913d503760de89e113be0aac4f884bb217103565ec86ed17b90346188830d1145030e17880c2807b00f451b868514d1017e02f88f4819b11b4238849080630e8ca55803081970f4412f81b281870a249dd406f946e283c51682d314bd00ce0cc88d9045e00ca000c00100dd00460008010803b000400e40b98002094a05bc001104102d600080b88167000492d40b180020b12052c0012915026600093a0811f0004047409380021aba048c0010cb901ee08a810705de19b2038c34d03d5017e46b89cf0616273202ec11f024a421202bc107028501560a481828093000409c91a70185011627780e6807b1a0c3458a328073191c2314033807a2362012c5f10361007e4718384803313cc41f400f89961592004c1bd0371001e0f287c6800712ac007400180aa007c3258657000201a400380030a3648ec0c78c548007000c00085b5001247dc0094003800201a400f8002800f13040008007004a007c00c805300a2013c32586570a5e14c462a878d06da254c4a4894b129a159c27d87828013002400f801900a6013c297853110c221dc434886d0ace05fa012c007003e000400c8057000a009420b80450121009600f801900a6013c297853100124b1c4a480b302fd001e25e85bd000201342e28053000e0f8432b864b18aa13bc034801f0d4e12cc254838f01ce217a003c01f000201a428b80038d4e000c00f873c8007002400f801900a6013c2978531129e26244cd81ab02fd00060018001097601ea001c327000500060248003000212ec00f949d070e001c197930a800f192c32b84530019000e2da8643000e1b6c0198003009212ec00f85bd0b6a187c09883330fb1000e02480330006000425d801f0b7a16d4310930b0a3235a401c8ddf016200940b692a9197500e601c8049882e000a019c0070262158c90184bb0b6a47dc0194003809216d432180030db5012602f84bb00e2017400f85bd0b8e1944a53804880bb16d432180030db6001a001c3290005001e25d801f0b7a16d404986211229000e2da864301321b6c00180990976001c099805d00ad0266193800680e316f42da8070800712ec003800300ba01ee2de85b50c3a46d405240718c3a0292001c0070b7a16d402e861d000e196402e852f0a6a485419880030552004a02ec01f00f5001e25d80068067004c29780330dda290c4e889f9285a284a019c01f0a5e294c4eb889713fd001e00f85bd0a5e16d429886230b26061429a80a5240614bc2da91f703de14c4863801f17a6164c09887b50dda06ac9048d828003)) (q (ReplayFast.packedGroup 6 0x1fc0cc4035837a059401a8329037a0cbc0db81bb024604a42eb835d0c0e18d4a374035865206f419780370116004c1908915031e00d40f193ac806f0ca40de803700d601ec37686e928d6225408280d5024e316a03dc24d28d60552035c0ef17a61bb44504037830206f4194808b002600dc9318914806f06f4194808b002651dca69806b28ee0ca4197803700f6062c0c780f480f751dc0de84c3031601ea045c03f011651ac44a4091849a29ec1558a82806b061c1978035019502162538675066d01ae126887f0cc20414a1c815524e22aa41de833700d6292203dc915111a045c26784c718be1bcc62e4067810a133456e405d845e034a027c0ab017a003200dc01b0c4901060098054805f3db482282d520e1001e61d8c390dd23082000c327005e0004144832f000e04ec1fd804e805f0cbc021802f00960072017c32700260004197852100820ff4145828d00cd0006000809700ba0cbc021808f00f613bc04888b5005e0252048c09100f502561f48327015d01ee02e84bb001a004c1fe807b005e19fc063804e8003025c02e8095064e0002017c46b08ce013a000c32b0d9a004c0a7849b0cfe0174144828b038e0b241a580b7000200bca12409785120eb41d5828d238a0174009867f064e0cac01d8ff7284a1954000405d802612eca3b8107082e02d41978043011e01741978327065602f40a88103012d0176144828d00860cbc8e283ab000202f4193832b049a244c02e4107865e010c04785b70b7e041c02780d7001a194c30e40b586560cbc25d80b500260034021808f064e51dc20b84bb0086093403d828905160a34489819300ba121c22a40b5882e02461978043017a023e25d801c806749c420284e70065021657884c515cd020e041918880af233402b406d8046023a02bc05700b7450451f405794821ba4372803f097e28f202ac05500ae280202ad26d00a9015e50186e90dca00fc25f813280ab00fc50186e922822802019c4690d2e064c22b400380060bc4021833900fe1892001c0430c4a49f41829141000600cc25f812a8067158c2be807f00aa054c2c3914100662efc0368461007e016c50840338c0650543d0913d227620ac41c87fd0e82519452e8a4f099a1c842288033094e203a02aca1b141e087452f400385e215f42c3856324fa0c6c18280232282039c001808517222e2c5b08b9b16e617643338239095e11443479449104e0154147916b0c9a4e7425080b503a1000e8a0927d01ce0c1400186e90afa1a24301856301221ff402b8c33282a13343d240918c061fbc3f890af10665054a598740800715f4048860324fa450400187f110661d0437484cd16e1024693e80e68007180c93e831b0dd2024400191410afa23742b18b8f16e229fc5bd84cd105e0f1c5b48831215e4de40a28b40812345045af40558b0e158c8a0808516c22e6c5c88b8b16e6039c25781c108a217fc3338827103e44ec22d90cf00aa45bc2a9882f02de05149168b6a810b161c2b180850fde1ff402b8c7f192e08e414a80e70bb2199ca5d4085a15e1bf4a0a8bdd1796039c257845080db021450d406188160d0a02bc5630afa311a021c061051a0a2c026832f051a0a2c19580510086003409e86bd23d219cc9ce8091017a19fc08384b700da015c08d84ed1b16067c9c941018d9204020adc4ef10b9016602c88f28007132400141278992049a03dc46b00f5056695283b282ab1bb445340c586360312030c043051205540d181590046099c2f18099072e01849c9857506cd05660aa832f027a0a341458051008612dc2764155865e0a341458155009a02f20aac013065e0a341458051007d050e0a1850d0a123faa0a1cfef0a2a41f209ec28d051604f4026c47b08fa013209ec32f051a0a2c0288043064e0102028c0512311010e14688d90086163c0cc412b941e281c3748a0c8253004c08fc895007d045e09486ed0279035606a86e9031104360d38b52811700fc04588c2820b045c5c288cf170d01c602c89130dde01c207fc8d90495022e045803e81f3205418a86e90dde050a074c0e918e21b9c63740e98dde1bd464b40cf8dea1bbc8a08bdc811703bc08f400b80161472038d4d115160c4455e405980b20c441868ab480b32a1c18c8bd48063004c02c91f90636062c0d1819d28b21f1c1cb8071295247bc2eb81df019e022c1ea81050061033e20c845480e306740d1818b28b20e5c8fc831b0f8e022c06780e709de010420c938680b3062c0bc801306360c7402c8f7b00e20b047cc812b058e3e047238327034605647d682490a021f342918aa90dce2a9a02cc18b01f203fc0ce81a3073e03a402c86de81f31f2c03840e99c6e05547a1409b8d2e22f2038c10d00e20ca40ad875502c238ba038cee11c8e03e404d817302b60ca4086402f805e01c201fd141121200ce006803f0d2e11a43398a0701d200cc526800d09d6288430084c30d1a0f1c4198789007e04540858a44822b15f40cc4033801a227c1268697004619c41fe84e90b5207540cc803303f2479c08a858f012220743b341578d2a15f44d0407789c24682031c2f108ee526c17b84bb11d21af429e812f020e01dc114806282a728dc8a08a350dca1ba451984bf146104b6303947c8253303c3798c10823f1bdc534411389de31b462c84c5187503c6304880c81db) (ReplayFast.packedGroup 6 0x2bc0148a690cc210b401e8021008e0a2453780dd004a29041fa8a0f0d920a540968a2d0c0a297c05987ea804b009426e84b300162f42014c4bf004b00fc00a80f5015d005601680a902b600fc157802d02b600fc054868b0042011c364803300aa0a4c01286e723ea19a4504886f10e2289c04494650b5a08f411d81711066040401483f907ea0052012c68b085a050405a9465106a20cc89d8025029a088405f818d07ea51d402d4025a946009405f403381ba008401680a902b600fc21681bd018a04943738a09144e118452c402d80420a240168a6f01ba12fc04e883b0dca282c2308a5b0c0e497a016c03f033a1ba40194021805a02bc02b8a690cc2067401f80a9008e283c14a89db046e067c899879f037a0a5405785dd046e44cc01087a1094e203c02c84dd0a4501665168a4107ea1b1c0808a5f0a52277452b4057808e00b4507829513b608dc0cf842d00ae44cc3d0913b08ee06f425d80ab01ba138c034806e80af011c01680af015a00fa016c02d007e1ba40ad8033033900b6023802d00ae020c03186e7144e275402c823701122822031c083008e058405a823702ba0224182805f05e211dc25d949900c60d4409740898c5644d202bc0a9005a011c36480dd1396180c02b86e510ea21cc4eb8a29061e1774a3280db106242bca019133072a02241c98299052e005600a873b0295015e06e868b02c202d4a32883510661f0c02b86c9072a3dbc05f81bd13ba46240a6845f06ae058a016c02d016e020c04e40b7855e02a2016c0dd0dce136ca1b8603008e08e434586c913aa016451d85dd09a6483441890af0dfa500c3f480b70059020e0418109006702bc0ae868d008600fc02380dd000601540198153099a08c4906805f106a179489d8e5b029a049407887fc806702bc0ae868d052a00cc02d84c9241a20cc08a878902160532084c083007e03d602380ad800e0372041c4770105011e023803f097e02b2068c69501a21ada056ca1702a21b9450d404794361ba40a8402f841a011a016c62f0221006e0dd81bd0035007e0ad803e80370ca4196801b031e062c0c08411082e127c1c5801b01ba00340c3832f026e0674095815b00fe000ca30810902ae00b40158205292203d4017888b0da6049200dc13708220cbc0de800d0026061c20b832d031e062c0c0849f003e006c03e80c9015a0d8c08986ef019e05240714113822600bc09040c98dd21bd40038bd680fb05dc08386e91619007e0e283290a7a0b2c14d801f00f9006e00d80c8815b05ac37780ac834303b414a8120812b450404a40e9a28203a208fd141023d03e68a080f8821b45040864071a28201c20cfd14105ad03568a080d4833b450444a412ba28204aa0ccd1411205056e8a0815a822f450408b4125a282049204ed1410139017e8a0805e832b4504a564193a2822222054d141015102868a080a0820b45040824191a2820cda056d141015905ae8a0816a831345041894185a28206ba0c1d14110fd01668a0805882ff4504a1c4155a28205520bed141101105de8a0871c82e745042a7416fa28235f20b6d14118cd05a68a08c8a82cf450463a4161a28227620aed141141905468a08a18829b450452e4141a282298a09ed14118dd04d68a08ac8826745045e24131a2823102094d141192d048e8a08c38824345045c9411ba282320a087d1411811041e8a08b0a8207450464e40efa2822af2076d14117a9038e8a08c5e81c3450462b40d9a282323a069d14116b1032e8a08aa6818f450455a40bfa2822952042d1410109014e23c847500a5011e02381210e1102de2d78130816728b452f8357146d022e34b808a810f0644175400f826a02ca003c6f30dd213bc3678087020a26fc0038c95113a29a434881f70de608e41888013282a122c1a4878705421e8410b8121001e442489d80be800f1b3c2778087020a0a5400386f30dd208e44ee8c890bb2199c05b4087800e010c04386070afa51ba043c00700061ba404380c70cd2004c2b686c30fd21e843cf910922761e041c880cb01b2283a065c6e9000e000c0098a5e818f1bcc3748239163a23c45a794150bfe07dc348800f09160d243d087870432442489d8121017f09c40a682eb017e03b2043c0030d9e265a003c6f50dd2001c0658c58800f1ba437a808709de1b3c1218b95052a478411c8007192212c464282ad0cce031a003c6e90dea2e5427786cf010e034c15091e1001e158c1428697000e03dc0ad40d38dd21bd43678b9504721f6c89e830302b5032e0658b95052a299418887e9227a20ac22880d31909032e36784af02b5021e36780ca801f0a5437982390bfe1e3c3c5943d017207dc3fe8121042e0bac07087ef0fee1e4485787030e2e1cb439b941504e2043c18880bf243a003c04340d98f120a4c2ff823903ee1a44245834923c61ff40a6878704e20b7410b82e101c602fc21c83752309034e25b911a8197004c0ad40c7a97a056a05bd4bd14d1002e29188570016152a05ad141145502be8a08a6a812f45041c081bd2282183405483810096025c8a0860d01521b841c080e709d202aa04bc807037a005c37886eb22821bdc0738a6a812b52b464e408b89d649d41af8405216e053c008407b8d2e0362035c2f102c900de0a086b30e9500d601a818124e100d60de8035228249f4009803f02b6))) (q (q (ReplayFast.packedGroup 6 0x4020802300ee0bc40018005005a0ca415091f90d360aa4a668027005643740398119034a0474276801d092a024a018c03100770ca40164031802e020c016c031005a004c0028035007e23a40034031805a004c0148006805b004c0028021097e012c0228001006a1f1c07e803b005a02aca2c82ed08da011c1d68071089a110c058809e801700840008088800b001425d801300160bc4003400b8042001420b800b0062001420b8007002649f4027403180260a840028021031e023c34d800105e2000c93e80ff0346003420b80a7003b18f403c8735010d002e0198006800b0014005801b806a00fc021400b837a0016002804b01560014277846501cd001600280210016092c00d801d034a41ec03684ec803b00148fc800b0496006c010809d0025006e010801d034a4da400d400b8016001a00dc1910061002e01080230091001600d8013001605e4160802100c2014c0289369217a01ac0024053802619fc04d800680a313b42c2401b8016012c291400b8042006c04c804b0015006e01a801b00870084003832d006701ec35e4017802e0112010c021009600840de80210156025c23780448043025c009803300c60082007c64f0caa11a4007403380860cb401980ff065e004c01a81bb0302062c0c780210036014421580390d7a4e7433e805d00fe01a402983e8808700b417880148067004c93e80130066015c47440338052004a003c0970002041402085630142001c126817f119a055402383bd008650f402a8094800f02840008105000e035411c809700b6045c01988cd0325020e0318005060a00040508083046a02b4082824d030600340bf86610bba021410a40ad814208d40828007015e035404b8033015902be8bc8192815b016c08b40a9857e492204ac15518e100be00087350cde00241d690dd010200bc11f80870ee646341b88eb6805f14547fa8fcf1f8200bc79d406980d240b48258f4f05aa05ca03cc5db00f10246910820b2055021e10b808680d305cc30b80c080c70c6c00a404d809a000418d8069005a018c04a91888107031c0c2809080d710449ce4053894a127c1d58758802b004c004c0bf002a014c0048017023d014e00b88048043025c041802109de1bbc03580ef24fa05dc0678173016e09e411a805300ae00b41829415002a1e8c38080f7119a038a041c6f50043025c17884bf0041014e30680528013020c004409f81760022035c60d00d5002e005800880eb01d4004408f811e0022036c06d0011000e0018008813b030c00440998392002200ec01d001102561c48008811703ac004408981f6002203fc60d02b101f642b800880f701fc0044077a92a0022038d47d001101a60f38008807700ec0044063a5820022030d3e30011017e04c800880b744bc00440238046002202cc57d001101563038008809b179400440478bc60022021c623001101063128008807700041b04025874a0182004c009037a13bc00b8024801300ec02080088077003401d8008808301a43a1806b11b100ee37480c9016900b60008338805300043f6401f89da2262004c1410012059c00f80e1024203b409381028013002423280770011007e0a0801f0012004c0908103032a1a3407681a117a601ec0a28c23020d007e00486cd0206007c0b384cf021e0504009809517a611a4045401f80520502004c123020603b40d088cd01c20fc40a040078142001c06a4001865e002400080df2311000600480010086047a004c009064e0cac1978273008201340b2805b00fa00b411c80530076236420b800d003e01c40a1403b809a01f402d8239005a05940208009064e0cac139803b07de12c4023405382ca1af48f480478ac6011a026c009009a47c4029404d865e01348c4405389de0092026c09709de11940738724808301040298041065e4622020c009065609cc0b2807d009a1af48f4802d0ac6010405c823900b501361418165050e0132016c02d00c5014633f91e902760342010c8d900190026004805900aa00840288068808f02e4020c0e9218d0086009804700be0104004805900aa004c010815c80ab025c04a8bd2804309cc197832b001201640a3834902de1fa43d0876504720084009809d0d1a08c4261855900290086010805500b603e4044807d80fa0312044c165282a08e41a487a10eca027404f8089123e02bc09e409d81de04a448f84b102d1022604f86ef123e02b406c405980260024021809c801302a406580430142022402c80070011016e02d80b2819701a4054c013065e032c05484bb0a4e11bc00a405185060a1c02840a9802602a2065c0130196138400a40cb80260cbc05580cd0029031e0c28aa8818b05f457b4051865e014205fc035002902de09881e10006062205ac07d15f902ce5e380cf17ad016e02d86ef0dd203b2057c4b102d902b6258811a813f032c37780c681131b942fc406fa4fa0032034c013003d00b60b98b950dd2015200cc0190059018e0b98b8080b70894099405981aa2f1a02bc015007f06f401f923b065e221c0b2405582e6048201fc1bb0026006c196813f065203941f7403d95961ba409a402180420662019c09f060500b617990110a2a426a014c4ef09b2039a012c0e70029008608686f50dde034a00ac01502a50026000803f002a00240a94015802a00a40544015802a) (ReplayFast.packedGroup 3 0x1c1788032800b005c0034003802600140018021001600ec026400b897e001600d80030026008404e80068007004c018802124fa0bc4001803f0065000e83d8021000200c402d8013097e49f4006800300160014033801e801700b419480010026008401880030016004c1508031097e47e400282f124fa00342f4800527a60fb434d80050042057c043850902e9002e253802d00620084000804100b205ec00982f1000a0ca40e184bf24fa0034011807d000619fc15091f90d36002c1d6805f24820074327865b057200e400783430022047404080a3005e024401e87b30ee63a4a00ec021006212fc009927d001a)) (q (ReplayFast.packedGroup 2 0x19fc15980410032029401b84130d3202a2009c00b002e004400980110016003c0068017000a018c00080d70006008403e80410032104c2078075011a03cc86e80932489004e23480068023002c00780bd0019003e0cd8002801b002c00b801500de001a002c00b002a00a4002400b804200540de8035007e) (q (ReplayFast.packedGroup 1 0x5c01080010cfe010400c81970932022c029800701261aa402c80650272104c01240058006002c009814f0d9a004400a800f001a005c00280210002) (ReplayFast.packedGroup 0 0x480050006002c009814f0d9a004400a800f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29531 : (runProg 6 (evenMask 217) (s29531,get4 s29531 0) p29531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h64 h78 h79 h95 h96 h102 h104 h106
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29531 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,Z7470,(R u1 Z5 1)⟩,⟨(R Z967 u91 91),(R Z4797 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5737 u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2820 53),(R Z6662 u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z175,(R (R Z4046 u78 78) u127 127),Z7759,Z175⟩,⟨(R Z1208 u32 32),(R (R Z5101 u91 91) u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2287,Z5857,Z2287,Z2287⟩,⟨Z2999,Z6874,Z2999,Z2999⟩⟩,⟨⟨(R Z466 u42 42),(R Z4353 u91 91),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1472,(R (R Z5302 u87 87) u127 127),Z1472,Z1472⟩,⟨(R u64 Z2464 64),Z6154,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3337,(R Z7101 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R Z4672 u127 127),(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨(R u4 Z1838 4),(R Z5490 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2699,Z6386,Z2699,Z2699⟩,⟨Z3566,Z7316,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3874,Z7518,(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z4852 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2183 106),Z5798,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2908 u104 104),Z6733,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z251 u38 38),Z4182,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1288,Z5172,Z1288,Z1288⟩,⟨Z2345,Z5927,Z2345,Z2345⟩,⟨(R u64 Z3070 64),(R Z6940 u104 104),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4400 u93 93),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1544,(R Z5333 u93 93),Z1544,Z1544⟩,⟨(R Z2503 u128 128),Z6222,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3412,Z7134,Z3412,Z3412⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),Z4702,(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,⟨(R u117 Z1911 117),(R Z5539 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2724 53),Z6462,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3594,Z7359,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3914 u91 91),(R Z7620 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4882 u78 78) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2216,(R Z5816 u127 127),Z2216,Z2216⟩,⟨(R u121 Z2931 121),Z6769,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4238 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1326,(R Z5205 u87 87),Z1326,Z1326⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6038,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3105,Z7018,Z3105,Z3105⟩⟩,⟨⟨(R u68 Z592 68),Z4546,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1700 65),Z5400,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,Z6284,Z2585,Z2585⟩,⟨Z3455,Z7197,Z3455,Z3455⟩⟩,⟨⟨(R u96 Z804 96),(R Z4726 u127 127),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1984,(R Z5568 u93 93),Z1984,Z1984⟩,⟨(R u117 Z2744 117),Z6518,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3696,Z7411,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4016 u78 78),(R Z7691 u104 104),(R u68 Z159 68)⟩,⟨Z1124,(R Z4898 u78 78),Z1124,Z1124⟩,⟨(R Z2264 u42 42),Z5838,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2947 57),Z6819,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4281,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1397,(R Z5281 u87 87),Z1397,Z1397⟩,⟨(R u79 Z2434 79),Z6094,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u64 Z3216 64),Z7064,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z660,Z4637,Z660,Z660⟩,⟨Z1808,(R (R (R Z5430 u91 91) u93 93) u127 127),Z1808,Z1808⟩,⟨Z2665,Z6334,Z2665,Z2665⟩,⟨Z3527,Z7254,Z3527,Z3527⟩⟩,⟨⟨Z897,(R (R (R Z4770 u78 78) u87 87) u93 93),Z897,Z897⟩,⟨Z2029,Z5718,Z2029,Z2029⟩,⟨(R u117 Z2781 117),Z6602,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3763,Z7439,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R Z7476 u104 104),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R (R Z4809 u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2125 121),Z5748,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2835 117),Z6678,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z193 1),Z4128,Z7764,(R u1 Z193 1)⟩,⟨(R u96 Z1223 96),(R Z5113 u93 93),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2304,(R Z5861 u127 127),Z2304,Z2304⟩,⟨(R u57 Z3010 57),Z6897,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4362 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1506,(R Z5307 u87 87),Z1506,Z1506⟩,⟨(R u64 Z2468 64),Z6170,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3352,(R Z7112 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z738 79),Z4680,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u68 Z1859 68),(R Z5496 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2704,Z6410,Z2704,Z2704⟩,⟨Z3575,(R Z7326 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,Z7567,(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R Z4856 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2187 106),Z5804,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2914 57),Z6737,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4189 u87 87),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1305,(R Z5177 u127 127),Z1305,Z1305⟩,⟨Z2351,Z5974,Z2351,Z2351⟩,⟨Z3086,Z6946,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z561 4),(R Z4409 u93 93),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5368,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6242,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3418,(R Z7152 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z771,(R Z4708 u127 127),Z771,Z771⟩,⟨(R u102 Z1955 102),(R Z5552 u93 93),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u53 Z2729 53),Z6478,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3620,(R Z7385 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3954,Z7639,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R Z4886 u78 78),Z1088,Z1088⟩,⟨Z2222,Z5821,Z2222,Z2222⟩,⟨(R u121 Z2935 121),Z6776,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4246 u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1335,(R (R Z5220 u87 87) u91 91),Z1335,Z1335⟩,⟨Z2404,Z6050,Z2404,Z2404⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7027,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z609,Z4596,Z609,Z609⟩,⟨(R Z1736 u42 42),Z5406,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2609,Z6300,Z2609,Z2609⟩,⟨Z3471,Z7227,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z845 65),(R Z4732 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1995,(R Z5575 u93 93),Z1995,Z1995⟩,⟨(R u117 Z2749 117),Z6538,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3725,Z7418,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4028 u78 78),(R Z7718 u104 104),(R u68 Z163 68)⟩,⟨Z1128,(R (R Z4902 u78 78) u127 127),Z1128,Z1128⟩,⟨(R u106 Z2271 106),(R Z5842 u127 127),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z2953 57),Z6827,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4296,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1419 u32 32),(R Z5285 u87 87),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u79 Z2442 79),Z6112,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R u64 Z3267 64),Z7070,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z664,(R Z4648 u127 127),Z664,Z664⟩,⟨Z1816,(R Z5462 u91 91),Z1816,Z1816⟩,⟨Z2669,Z6342,Z2669,Z2669⟩,⟨Z3538,(R Z7280 u104 104),Z3538,Z3538⟩⟩,⟨⟨Z911,(R (R Z4777 u78 78) u87 87),Z911,Z911⟩,⟨(R Z2052 u38 38),Z5722,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6616,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,⟨Z3780,Z7446,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,Z7483,(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R (R Z4815 u78 78) u93 93),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2166 106),(R Z5752 u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u64 Z2876 64),Z6692,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u65 Z208 65),Z4161,Z7800,(R u65 Z208 65)⟩,⟨(R u57 Z1239 57),Z5158,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2320,(R Z5865 u127 127),Z2320,Z2320⟩,⟨(R u57 Z3014 57),(R Z6911 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z517,(R (R Z4368 u91 91) u127 127),Z517,Z517⟩,⟨Z1510,(R (R Z5311 u87 87) u127 127),Z1510,Z1510⟩,⟨Z2472,Z6194,Z2472,Z2472⟩,⟨Z3359,Z7118,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),Z4688,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R (R Z5502 u91 91) u127 127),Z1871,Z1871⟩,⟨Z2710,(R Z6426 u104 104),Z2710,Z2710⟩,⟨Z3581,Z7339,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,Z7578,(R u65 Z34 65)⟩,⟨Z1018,(R Z4869 u78 78),Z1018,Z1018⟩,⟨Z2194,Z5808,Z2194,Z2194⟩,⟨(R u57 Z2920 57),Z6745,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4198 u87 87) u93 93),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1313,(R Z5186 u127 127),Z1313,Z1313⟩,⟨(R (R Z2370 u38 38) u42 42),Z5992,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3093,(R Z6976 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z574 68),(R Z4416 u93 93),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1643 96),Z5383,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6256,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,(R Z7161 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4717 u127 127),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5558 u93 93) u127 127),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u53 Z2736 53),Z6486,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3647,Z7398,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3978 u78 78),Z7648,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,(R Z4890 u78 78),Z1101,Z1101⟩,⟨Z2233,Z5830,Z2233,Z2233⟩,⟨(R u121 Z2939 121),Z6783,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4252 u87 87) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1339,(R (R (R Z5234 u87 87) u93 93) u127 127),Z1339,Z1339⟩,⟨Z2412,Z6064,Z2412,Z2412⟩,⟨(R u64 Z3169 64),Z7049,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4609,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5413,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2634,Z6310,Z2634,Z2634⟩,⟨Z3488,(R Z7242 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z864,(R Z4761 u78 78),Z864,Z864⟩,⟨Z2020,(R (R Z5580 u93 93) u127 127),Z2020,Z2020⟩,⟨Z2753,(R Z6548 u104 104),Z2753,Z2753⟩,⟨Z3733,Z7424,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4035 u78 78),Z7727,(R u68 Z167 68)⟩,⟨(R Z1155 u31 31),(R (R Z5072 u87 87) u127 127),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2275,(R Z5846 u127 127),Z2275,Z2275⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6844,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4309 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1433 96),(R (R Z5291 u87 87) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2456,Z6126,Z2456,Z2456⟩,⟨(R u64 Z3275 64),(R Z7076 u104 104),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z668,Z4653,Z668,Z668⟩,⟨(R u4 Z1825 4),(R Z5479 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2675,Z6358,Z2675,Z2675⟩,⟨Z3543,Z7295,Z3543,Z3543⟩⟩,⟨⟨Z916,(R (R Z4781 u78 78) u87 87),Z916,Z916⟩,⟨(R Z2056 u38 38),Z5728,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6634,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,⟨Z3787,Z7450,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,Z7494,(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R (R Z4824 u78 78) u93 93),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2177 106),Z5794,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2892,Z6719,Z2892,Z2892⟩⟩,⟨⟨Z225,Z4170,(R Z7834 u104 104),Z225⟩,⟨(R u57 Z1254 57),Z5165,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2328,Z5869,Z2328,Z2328⟩,⟨(R u121 Z3039 121),Z6933,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4393 u93 93),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1520,(R Z5323 u91 91),Z1520,Z1520⟩,⟨Z2487,(R Z6210 u104 104),Z2487,Z2487⟩,⟨Z3384,Z7125,Z3384,Z3384⟩⟩,⟨⟨(R u79 Z746 79),Z4693,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z5507 u91 91) u127 127),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2716,Z6438,Z2716,Z2716⟩,⟨Z3586,Z7349,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3886,Z7593,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4876 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2204,Z5812,Z2204,Z2204⟩,⟨(R u57 Z2927 57),Z6764,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z334,(R Z4230 u87 87),Z334,Z334⟩,⟨Z1319,Z5190,Z1319,Z1319⟩,⟨(R u106 Z2380 106),Z6014,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3101 u128 128),(R Z6986 u104 104),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4528,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5395,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2576,(R Z6272 u104 104),Z2576,Z2576⟩,⟨Z3445,Z7184,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z791 79),Z4721,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1975 102),(R Z5564 u93 93),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u117 Z2740 117),Z6506,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3689,(R Z7405 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z3993 u78 78) u93 93),(R Z7675 u104 104),(R u4 Z154 4)⟩,⟨Z1116,(R Z4894 u78 78),Z1116,Z1116⟩,⟨Z2239,(R Z5834 u127 127),Z2239,Z2239⟩,⟨(R u121 Z2943 121),Z6790,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4258 u93 93),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R Z1363 u31 31),(R Z5266 u87 87),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2428,Z6082,Z2428,Z2428⟩,⟨(R Z3205 u128 128),Z7056,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z656,Z4616,Z656,Z656⟩,⟨Z1787,(R Z5417 u127 127),Z1787,Z1787⟩,⟨Z2660,Z6322,Z2660,Z2660⟩,⟨Z3496,Z7250,Z3496,Z3496⟩⟩,⟨⟨Z887,(R Z4766 u78 78),Z887,Z887⟩,⟨(R Z2025 u104 104),(R Z5584 u93 93),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u53 Z2758 53),Z6556,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3739,Z7431,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4041 u78 78),Z7751,(R u68 Z171 68)⟩,⟨Z1186,(R Z5087 u127 127),Z1186,Z1186⟩,⟨(R u106 Z2281 106),Z5850,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z2979 121),Z6866,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z440,(R Z4328 u91 91),Z440,Z440⟩,⟨(R Z1444 u91 91),(R Z5295 u87 87),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u64 Z2460 64),Z6142,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R u64 Z3285 64),Z7082,(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩,⟨⟨Z672,Z4665,Z672,Z672⟩,⟨(R u4 Z1833 4),(R Z5485 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2693,Z6374,Z2693,Z2693⟩,⟨Z3548,Z7302,Z3548,Z3548⟩⟩,⟨⟨Z938,(R Z4792 u78 78),Z938,Z938⟩,⟨(R u57 Z2099 57),Z5732,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2810 53),Z6644,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3799,Z7463,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,Z7471,(R u1 Z6 1)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z4798 u78 78) u127 127),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5742 u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2821 53),(R Z6664 u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4048 u78 78) u127 127),Z7760,(R u1 Z176 1)⟩,⟨(R u96 Z1219 96),(R Z5108 u93 93),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2293,Z5858,Z2293,Z2293⟩,⟨(R u57 Z3000 57),Z6878,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4354 u91 91),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1473 u31 31),(R Z5304 u87 87),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2465,Z6158,Z2465,Z2465⟩,⟨Z3339,Z7103,Z3339,Z3339⟩⟩,⟨⟨(R u79 Z735 79),Z4673,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u68 Z1848 68),(R Z5491 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2700,Z6394,Z2700,Z2700⟩,⟨Z3568,Z7320,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R Z7540 u104 104),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R Z4853 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2184 106),Z5799,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R Z2909 u104 104) u128 128),Z6734,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u102 Z258 102),Z4184,(R u102 Z258 102),(R u102 Z258 102)⟩,⟨Z1299,Z5174,Z1299,Z1299⟩,⟨Z2346,Z5958,Z2346,Z2346⟩,⟨(R u64 Z3071 64),Z6941,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4402 u93 93),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1551 u78 78) u93 93),(R Z5336 u93 93),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6226,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3413,(R Z7146 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),Z4704,(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,⟨(R u117 Z1913 117),(R Z5540 u93 93),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2725 53),Z6466,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3595,(R Z7377 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3930,Z7623,Z88⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z4883 u78 78),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2219,Z5818,Z2219,Z2219⟩,⟨(R u121 Z2932 121),(R Z6773 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4241 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1328,(R (R Z5207 u87 87) u127 127),Z1328,Z1328⟩,⟨Z2401,Z6042,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7022 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z595,Z4548,Z595,Z595⟩,⟨Z1706,Z5401,Z1706,Z1706⟩,⟨Z2602,Z6286,Z2602,Z2602⟩,⟨Z3456,Z7198,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z814 1),(R Z4728 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1986,(R Z5569 u93 93),Z1986,Z1986⟩,⟨(R u117 Z2745 117),Z6522,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3719,Z7412,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4021 u78 78),Z7692,(R u68 Z160 68)⟩,⟨Z1125,(R Z4899 u78 78),Z1125,Z1125⟩,⟨(R Z2268 u42 42),Z5839,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2948 57),(R Z6823 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4290,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1398,(R Z5282 u87 87),Z1398,Z1398⟩,⟨(R u79 Z2436 79),Z6102,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R Z3237 u31 31),Z7065,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z661,Z4641,Z661,Z661⟩,⟨Z1813,(R Z5457 u91 91),Z1813,Z1813⟩,⟨Z2666,Z6336,Z2666,Z2666⟩,⟨Z3530,(R Z7266 u104 104),Z3530,Z3530⟩⟩,⟨⟨Z901,(R (R Z4773 u78 78) u87 87),Z901,Z901⟩,⟨Z2036,Z5719,Z2036,Z2036⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z6606 u104 104),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,⟨Z3775,Z7440,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R Z7477 u104 104),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R (R Z4810 u78 78) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2126 121),(R Z5749 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2844 117),Z6680,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4130 u91 91),Z7766,(R u65 Z202 65)⟩,⟨(R u96 Z1226 96),(R (R Z5114 u93 93) u127 127),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2316,(R Z5862 u127 127),Z2316,Z2316⟩,⟨(R u57 Z3011 57),Z6898,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z493,(R Z4364 u91 91),Z493,Z493⟩,⟨Z1507,(R Z5308 u87 87),Z1507,Z1507⟩,⟨Z2469,Z6174,Z2469,Z2469⟩,⟨Z3353,Z7114,Z3353,Z3353⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),Z4681,(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨(R u68 Z1860 68),(R (R Z5498 u91 91) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2705,Z6412,Z2705,Z2705⟩,⟨Z3577,Z7328,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R Z7572 u104 104),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),(R Z4857 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2188 106),Z5805,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2916 57),Z6738,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z281,(R Z4190 u87 87),Z281,Z281⟩,⟨Z1310,Z5180,Z1310,Z1310⟩,⟨Z2352,Z5978,Z2352,Z2352⟩,⟨Z3087,Z6961,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z563 4),(R Z4412 u93 93),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5371,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6246,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3420,Z7155,Z3420,Z3420⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4713,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u102 Z1959 102),(R Z5555 u93 93),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u53 Z2731 53),Z6480,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3635,(R Z7386 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3958,Z7640,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R Z4887 u78 78),Z1093,Z1093⟩,⟨Z2224,(R Z5822 u127 127),Z2224,Z2224⟩,⟨(R u121 Z2936 121),Z6780,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4248 u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1336,(R (R (R Z5221 u87 87) u91 91) u127 127),Z1336,Z1336⟩,⟨Z2406,Z6054,Z2406,Z2406⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7038,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4600,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5407 u127 127),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2611,Z6302,Z2611,Z2611⟩,⟨Z3472,Z7230,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4751 u78 78) u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1998,(R (R Z5576 u93 93) u127 127),Z1998,Z1998⟩,⟨(R u117 Z2750 117),Z6542,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3727,Z7419,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4029 u78 78),(R Z7719 u104 104),(R u68 Z164 68)⟩,⟨Z1135,(R (R Z4903 u78 78) u127 127),Z1135,Z1135⟩,⟨(R u106 Z2272 106),Z5843,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z2955 57),Z6829,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4301,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1420 u32 32),(R Z5288 u87 87),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u79 Z2445 79),Z6114,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R u64 Z3269 64),Z7071,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z665,Z4649,Z665,Z665⟩,⟨Z1817,(R (R Z5463 u91 91) u127 127),Z1817,Z1817⟩,⟨Z2670,Z6350,Z2670,Z2670⟩,⟨Z3539,Z7283,Z3539,Z3539⟩⟩,⟨⟨Z913,(R (R Z4778 u78 78) u87 87),Z913,Z913⟩,⟨(R Z2053 u38 38),Z5723,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2786 117),Z6618,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3783,(R Z7447 u104 104),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,Z7484,(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R Z4819 u78 78) u93 93),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2173 106),Z5789,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u64 Z2877 64),Z6694,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z212 65),Z4162,(R Z7819 u104 104),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),Z5159,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2321,Z5866,Z2321,Z2321⟩,⟨(R u57 Z3015 57),Z6917,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4380 u93 93),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1517,(R (R Z5312 u87 87) u127 127),Z1517,Z1517⟩,⟨(R u64 Z2473 64),Z6196,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3373,(R Z7122 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R Z4689 u127 127),(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨(R u53 Z1883 53),(R Z5504 u91 91),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2713,(R Z6428 u104 104),Z2713,Z2713⟩,⟨Z3582,Z7341,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3883,Z7583,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z4873 u78 78),Z1023,Z1023⟩,⟨Z2196,Z5809,Z2196,Z2196⟩,⟨(R u57 Z2921 57),Z6748,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4220 u87 87),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1315,Z5187,Z1315,Z1315⟩,⟨(R u106 Z2375 106),Z5998,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3098,Z6977,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4418 u93 93) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1644 96),Z5388,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6262,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,Z7167,Z3427,Z3427⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4718 u127 127),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5559 u93 93),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u117 Z2737 117),Z6494,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3651,Z7399,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3987 u78 78),Z7649,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,(R Z4891 u78 78),Z1105,Z1105⟩,⟨Z2236,(R Z5831 u127 127),Z2236,Z2236⟩,⟨(R u121 Z2940 121),(R Z6787 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4253 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1340,(R Z5260 u87 87),Z1340,Z1340⟩,⟨Z2413,Z6070,Z2413,Z2413⟩,⟨(R u64 Z3174 64),Z7050,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z653,Z4612,Z653,Z653⟩,⟨Z1765,(R Z5414 u127 127),Z1765,Z1765⟩,⟨Z2635,Z6312,Z2635,Z2635⟩,⟨Z3489,Z7243,Z3489,Z3489⟩⟩,⟨⟨Z877,(R Z4762 u78 78),Z877,Z877⟩,⟨Z2021,(R Z5581 u93 93),Z2021,Z2021⟩,⟨(R u53 Z2754 53),Z6550,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3735,(R Z7428 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4037 u78 78),Z7744,(R u68 Z168 68)⟩,⟨Z1182,(R Z5074 u93 93),Z1182,Z1182⟩,⟨Z2278,Z5847,Z2278,Z2278⟩,⟨(R u121 Z2976 121),Z6845,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4310 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1435,(R Z5292 u87 87),Z1435,Z1435⟩,⟨(R u64 Z2457 64),Z6130,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨(R u64 Z3276 64),Z7077,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z669,Z4656,Z669,Z669⟩,⟨(R u4 Z1827 4),(R (R Z5480 u91 91) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2677,Z6362,Z2677,Z2677⟩,⟨Z3545,Z7296,Z3545,Z3545⟩⟩,⟨⟨Z917,(R (R Z4782 u78 78) u87 87),Z917,Z917⟩,⟨Z2083,Z5729,Z2083,Z2083⟩,⟨(R u53 Z2807 53),Z6638,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3789,Z7451,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R Z7506 u104 104),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4825 u78 78) u93 93) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2178 106),(R Z5795 u127 127),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2898,Z6721,Z2898,Z2898⟩⟩,⟨⟨Z228,Z4177,(R Z7837 u104 104),Z228⟩,⟨(R u121 Z1270 121),Z5166,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2330,(R Z5870 u127 127),Z2330,Z2330⟩,⟨Z3052,Z6934,Z3052,Z3052⟩⟩,⟨⟨Z546,(R Z4396 u93 93),Z546,Z546⟩,⟨(R u96 Z1537 96),(R Z5325 u91 91),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2493,(R Z6212 u104 104),Z2493,Z2493⟩,⟨Z3385,(R Z7131 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),Z4696,(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z5508 u91 91) u127 127),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2717,Z6442,Z2717,Z2717⟩,⟨Z3589,(R Z7356 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3889,Z7594,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4879 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2207,(R Z5813 u127 127),Z2207,Z2207⟩,⟨(R u57 Z2928 57),Z6766,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4233 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1320,(R Z5191 u127 127),Z1320,Z1320⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6022,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3102,(R Z6995 u104 104),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z587 68),Z4530,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1663 1),(R Z5396 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z6274,Z2581,Z2581⟩,⟨Z3446,Z7190,Z3446,Z3446⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4722,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5565 u93 93) u127 127),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u117 Z2741 117),(R Z6510 u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3691,Z7406,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z3996 u78 78) u93 93),Z7678,(R u4 Z155 4)⟩,⟨Z1118,(R Z4895 u78 78),Z1118,Z1118⟩,⟨Z2240,Z5835,Z2240,Z2240⟩,⟨(R u121 Z2944 121),Z6793,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z387,(R Z4260 u93 93),Z387,Z387⟩,⟨(R Z1364 u31 31),(R (R Z5267 u87 87) u127 127),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2429,Z6086,Z2429,Z2429⟩,⟨(R Z3206 u128 128),Z7057,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z657,(R Z4618 u127 127),Z657,Z657⟩,⟨Z1790,(R (R Z5424 u91 91) u93 93),Z1790,Z1790⟩,⟨Z2661,(R Z6326 u104 104),Z2661,Z2661⟩,⟨Z3498,(R Z7251 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z888,(R (R Z4767 u78 78) u127 127),Z888,Z888⟩,⟨(R Z2026 u104 104),(R (R Z5585 u93 93) u127 127),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2760 53),Z6557,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3741,Z7432,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4042 u78 78),(R Z7754 u104 104),(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),(R Z5095 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2282 106),(R Z5851 u127 127),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6869 u104 104),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z461,(R Z4344 u91 91),Z461,Z461⟩,⟨(R Z1469 u31 31),(R Z5296 u87 87),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2461,(R Z6146 u104 104),Z2461,Z2461⟩,⟨Z3323,Z7087,Z3323,Z3323⟩⟩,⟨⟨Z677,Z4666,Z677,Z677⟩,⟨(R u4 Z1834 4),(R Z5486 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2694,(R Z6378 u104 104),Z2694,Z2694⟩,⟨Z3550,Z7303,Z3550,Z3550⟩⟩,⟨⟨Z941,(R Z4794 u78 78),Z941,Z941⟩,⟨(R u57 Z2100 57),Z5734,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2817 53),Z6646,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3801,Z7465,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R Z7474 u104 104),(R u1 Z7 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z4802 u78 78) u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u121 Z2121 121),(R Z5746 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2822 53),(R Z6666 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4122 u87 87),Z7761,(R u1 Z180 1)⟩,⟨Z1221,(R Z5109 u93 93),Z1221,Z1221⟩,⟨Z2295,(R Z5859 u127 127),Z2295,Z2295⟩,⟨(R u57 Z3002 57),Z6886,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4358 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1500,(R Z5305 u87 87),Z1500,Z1500⟩,⟨(R u64 Z2466 64),Z6160,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3341,Z7104,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z736 79),Z4674,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u68 Z1853 68),(R Z5492 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2701,Z6402,Z2701,Z2701⟩,⟨Z3570,Z7321,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,Z7542,(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R Z4854 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2185 106),Z5800,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R Z2910 u104 104) u128 128),Z6735,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u102 Z264 102),(R Z4185 u127 127),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1300,Z5175,Z1300,Z1300⟩,⟨Z2347,Z5966,Z2347,Z2347⟩,⟨Z3072,Z6942,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z557 4),(R Z4405 u93 93),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5338 u93 93),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6234,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3415,Z7148,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z753 79),(R Z4705 u127 127),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u117 Z1914 117),(R (R Z5541 u93 93) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),(R Z6470 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3596,(R Z7383 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3938,Z7627,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R Z4884 u78 78),Z1076,Z1076⟩,⟨Z2220,Z5819,Z2220,Z2220⟩,⟨(R u121 Z2933 121),Z6774,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4242 u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1329,(R (R Z5215 u87 87) u91 91),Z1329,Z1329⟩,⟨Z2402,Z6044,Z2402,Z2402⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7023 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z599,(R Z4550 u127 127),Z599,Z599⟩,⟨Z1712,(R Z5402 u127 127),Z1712,Z1712⟩,⟨Z2607,Z6294,Z2607,Z2607⟩,⟨Z3469,Z7199,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z840 65),(R Z4729 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1988,(R Z5570 u93 93),Z1988,Z1988⟩,⟨(R u117 Z2747 117),Z6524,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3721,Z7413,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4023 u78 78),Z7694,(R u68 Z161 68)⟩,⟨Z1126,(R (R Z4900 u78 78) u127 127),Z1126,Z1126⟩,⟨(R u106 Z2269 106),Z5840,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z2950 57),Z6825,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4293,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1415 u32 32),(R Z5283 u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2438,Z6106,Z2438,Z2438⟩,⟨(R u64 Z3265 64),Z7068,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z662,Z4644,Z662,Z662⟩,⟨Z1814,(R Z5460 u91 91),Z1814,Z1814⟩,⟨Z2667,Z6338,Z2667,Z2667⟩,⟨Z3531,(R Z7278 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z903,(R (R Z4775 u78 78) u87 87),Z903,Z903⟩,⟨Z2040,Z5720,Z2040,Z2040⟩,⟨(R u117 Z2783 117),Z6610,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3776,Z7441,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,Z7479,(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R (R Z4811 u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2128 121),Z5750,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2859,Z6682,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z206 65),(R Z4134 u93 93),(R Z7797 u104 104),(R u65 Z206 65)⟩,⟨(R u96 Z1228 96),(R Z5147 u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2318,Z5863,Z2318,Z2318⟩,⟨(R u57 Z3012 57),Z6904,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4365 u91 91) u127 127),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1508,(R (R Z5309 u87 87) u127 127),Z1508,Z1508⟩,⟨(R u64 Z2470 64),Z6176,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3355,Z7115,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z740 79),Z4685,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u68 Z1864 68),(R Z5500 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2707,Z6418,Z2707,Z2707⟩,⟨Z3578,Z7333,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,Z7575,(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R (R Z4858 u78 78) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2189,(R Z5806 u127 127),Z2189,Z2189⟩,⟨(R u57 Z2917 57),(R Z6742 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4194 u87 87) u91 91),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1311,Z5181,Z1311,Z1311⟩,⟨Z2358,Z5986,Z2358,Z2358⟩,⟨Z3088,Z6964,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z564 4),(R Z4413 u93 93),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5372 u127 127),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6250,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,(R Z7158 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R Z780 u15 15),Z4714,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u102 Z1968 102),(R Z5556 u93 93),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2732 53),Z6482,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3641,Z7392,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3966,Z7641,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,(R (R Z4888 u78 78) u127 127),Z1098,Z1098⟩,⟨Z2225,(R Z5827 u127 127),Z2225,Z2225⟩,⟨(R u121 Z2937 121),Z6781,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4249 u87 87) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1337,(R (R Z5228 u87 87) u93 93),Z1337,Z1337⟩,⟨Z2407,Z6058,Z2407,Z2407⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7042,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4604,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u106 Z1746 106),Z5410,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2613,Z6306,Z2613,Z2613⟩,⟨Z3473,(R Z7232 u104 104),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z854 65),(R Z4752 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2003,(R Z5578 u93 93),Z2003,Z2003⟩,⟨(R u117 Z2751 117),Z6544,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3729,Z7420,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4032 u78 78),(R Z7720 u104 104),(R u68 Z165 68)⟩,⟨(R Z1151 u31 31),(R Z5070 u87 87),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2273,Z5844,Z2273,Z2273⟩,⟨(R u121 Z2973 121),Z6835,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4305,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1431 96),(R Z5289 u87 87),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2448 u127 127),Z6118,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨(R u64 Z3270 64),Z7072,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z666,Z4650,Z666,Z666⟩,⟨Z1818,(R Z5474 u91 91),Z1818,Z1818⟩,⟨Z2671,Z6351,Z2671,Z2671⟩,⟨Z3540,Z7287,Z3540,Z3540⟩⟩,⟨⟨Z914,(R (R Z4779 u78 78) u87 87),Z914,Z914⟩,⟨(R Z2054 u38 38),(R Z5724 u127 127),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6622,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,⟨Z3784,Z7448,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,Z7490,(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R (R Z4822 u78 78) u93 93),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2174 106),Z5792,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2878,Z6702,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z218 65),Z4166,Z7827,(R u65 Z218 65)⟩,⟨(R u57 Z1248 57),Z5163,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2322,(R Z5867 u127 127),Z2322,Z2322⟩,⟨(R u121 Z3027 121),Z6919,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4388 u93 93),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1518,(R (R Z5313 u91 91) u93 93),Z1518,Z1518⟩,⟨(R u64 Z2474 64),Z6202,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3375,Z7123,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),(R Z4690 u127 127),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u53 Z1885 53),(R (R Z5505 u91 91) u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2714,Z6430,Z2714,Z2714⟩,⟨Z3583,Z7343,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3884,Z7586,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4874 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2198,(R Z5810 u127 127),Z2198,Z2198⟩,⟨(R u57 Z2922 57),Z6749,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4226 u87 87),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1316,Z5188,Z1316,Z1316⟩,⟨(R u102 Z2376 102),(R Z6006 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3099 u128 128),Z6978,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4420 u93 93) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1646 96),(R Z5389 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6266,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3428,Z7173,Z3428,Z3428⟩⟩,⟨⟨(R Z784 u32 32),(R Z4719 u127 127),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5562 u93 93),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u117 Z2738 117),Z6496,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3682,Z7400,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3988 u78 78),(R Z7673 u104 104),(R u4 Z152 4)⟩,⟨Z1113,(R Z4892 u78 78),Z1113,Z1113⟩,⟨Z2237,Z5832,Z2237,Z2237⟩,⟨(R u121 Z2941 121),Z6788,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4254 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1349,(R Z5261 u87 87),Z1349,Z1349⟩,⟨Z2415,Z6074,Z2415,Z2415⟩,⟨Z3183,Z7053,Z3183,Z3183⟩⟩,⟨⟨Z654,Z4613,Z654,Z654⟩,⟨Z1773,Z5415,Z1773,Z1773⟩,⟨Z2639,Z6318,Z2639,Z2639⟩,⟨Z3491,Z7244,Z3491,Z3491⟩⟩,⟨⟨Z882,(R Z4764 u78 78),Z882,Z882⟩,⟨Z2022,(R Z5582 u93 93),Z2022,Z2022⟩,⟨(R u53 Z2755 53),Z6552,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3737,Z7429,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4039 u78 78),Z7749,(R u68 Z169 68)⟩,⟨Z1183,Z5081,Z1183,Z1183⟩,⟨(R u106 Z2279 106),Z5848,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z2977 121),Z6859,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4313 u91 91) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1438 96),(R Z5293 u87 87),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2458,Z6132,Z2458,Z2458⟩,⟨(R u64 Z3278 64),Z7078,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z670,Z4658,Z670,Z670⟩,⟨(R u4 Z1828 4),(R Z5481 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2681,Z6364,Z2681,Z2681⟩,⟨Z3546,Z7297,Z3546,Z3546⟩⟩,⟨⟨Z926,(R (R (R Z4783 u78 78) u87 87) u127 127),Z926,Z926⟩,⟨(R u57 Z2095 57),Z5730,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2808 53),Z6640,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3791,Z7461,Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,Z7508,(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z4850 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2180 106),Z5796,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z2906 u104 104) u128 128),Z6727,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z249,Z4178,(R Z7840 u104 104),Z249⟩,⟨(R u121 Z1271 121),Z5170,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2342,(R Z5871 u127 127),Z2342,Z2342⟩,⟨(R u64 Z3065 64),Z6936,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4397 u93 93),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1539 96),(R (R Z5326 u91 91) u127 127),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6214,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3388,Z7132,Z3388,Z3388⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),Z4697,(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5535 u93 93),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2718,Z6450,Z2718,Z2718⟩,⟨Z3591,Z7357,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3906 u87 87),(R Z7618 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4880 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2210,Z5814,Z2210,Z2210⟩,⟨(R u57 Z2929 57),Z6767,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4234 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1322,(R Z5192 u127 127),Z1322,Z1322⟩,⟨(R u106 Z2386 106),Z6030,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3103 u128 128),Z6997,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4541,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1689 65),Z5397,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6278,Z2582,Z2582⟩,⟨Z3451,Z7191,Z3451,Z3451⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4724,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1977,(R Z5566 u93 93),Z1977,Z1977⟩,⟨(R u117 Z2742 117),(R Z6512 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3692,Z7407,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4005 u78 78),Z7682,(R u4 Z156 4)⟩,⟨Z1119,(R Z4896 u78 78),Z1119,Z1119⟩,⟨Z2241,(R Z5836 u127 127),Z2241,Z2241⟩,⟨(R u121 Z2945 121),Z6808,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4270,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1367 u31 31),(R Z5277 u87 87),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u79 Z2431 79),Z6090,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R Z3207 u128 128),Z7058,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z658,(R Z4620 u127 127),Z658,Z658⟩,⟨Z1799,(R (R Z5427 u91 91) u93 93),Z1799,Z1799⟩,⟨Z2662,(R Z6328 u104 104),Z2662,Z2662⟩,⟨Z3501,Z7252,Z3501,Z3501⟩⟩,⟨⟨Z891,(R (R Z4768 u78 78) u87 87),Z891,Z891⟩,⟨(R Z2027 u104 104),(R (R Z5586 u93 93) u127 127),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u53 Z2762 53),Z6560,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3749,Z7434,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4044 u78 78),(R Z7755 u104 104),(R u68 Z173 68)⟩,⟨Z1205,(R Z5096 u91 91),Z1205,Z1205⟩,⟨(R u106 Z2284 106),(R Z5852 u127 127),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z2981 121),(R Z6870 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4346 u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1470 u31 31),(R (R Z5297 u87 87) u127 127),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u64 Z2462 64),(R Z6148 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3331,Z7091,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z732 79),Z4668,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1836 4),(R (R Z5487 u91 91) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2697,(R Z6380 u104 104),Z2697,Z2697⟩,⟨Z3551,Z7304,Z3551,Z3551⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z4795 u78 78),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5735,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2818 53),(R Z6654 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3803,(R Z7468 u104 104),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R Z7475 u104 104),(R u1 Z8 1)⟩,⟨Z970,(R (R Z4806 u78 78) u91 91),Z970,Z970⟩,⟨(R u121 Z2123 121),Z5747,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2833 117),Z6674,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4126,Z7763,(R u1 Z186 1)⟩,⟨(R u96 Z1222 96),(R Z5111 u93 93),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2299,Z5860,Z2299,Z2299⟩,⟨(R u57 Z3003 57),(R Z6895 u104 104),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4361 u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1505,(R (R Z5306 u87 87) u127 127),Z1505,Z1505⟩,⟨Z2467,Z6162,Z2467,Z2467⟩,⟨Z3351,Z7108,Z3351,Z3351⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),Z4676,(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨(R u68 Z1854 68),(R (R Z5493 u91 91) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2703,Z6406,Z2703,Z2703⟩,⟨Z3574,Z7325,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R Z7553 u104 104),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R Z4855 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2186 106),(R Z5801 u127 127),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z2911 u104 104) u128 128),Z6736,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u102 Z270 102),(R Z4186 u127 127),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1302,Z5176,Z1302,Z1302⟩,⟨Z2348,Z5970,Z2348,Z2348⟩,⟨Z3076,Z6943,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z560 4),(R Z4408 u93 93),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z5339 u93 93) u127 127),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6238,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3417,Z7149,Z3417,Z3417⟩⟩,⟨⟨Z758,(R Z4706 u127 127),Z758,Z758⟩,⟨(R u117 Z1917 117),(R Z5551 u93 93),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2728 53),Z6474,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3613,(R Z7384 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3950,(R Z7637 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R Z4885 u78 78),Z1087,Z1087⟩,⟨Z2221,Z5820,Z2221,Z2221⟩,⟨(R u121 Z2934 121),Z6775,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4245 u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1331,(R (R Z5218 u87 87) u91 91),Z1331,Z1331⟩,⟨Z2403,Z6046,Z2403,Z2403⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7024 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z606,(R Z4552 u127 127),Z606,Z606⟩,⟨(R (R Z1734 u38 38) u42 42),Z5403,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2608,Z6298,Z2608,Z2608⟩,⟨Z3470,Z7207,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z843 65),(R Z4730 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1990,(R (R Z5571 u93 93) u127 127),Z1990,Z1990⟩,⟨(R u117 Z2748 117),Z6526,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3722,(R Z7417 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4024 u78 78),Z7695,(R u68 Z162 68)⟩,⟨Z1127,(R Z4901 u78 78),Z1127,Z1127⟩,⟨(R u106 Z2270 106),Z5841,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z2951 57),Z6826,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4294,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1418,(R (R Z5284 u87 87) u127 127),Z1418,Z1418⟩,⟨(R u79 Z2440 79),Z6110,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u64 Z3266 64),Z7069,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z663,(R Z4646 u127 127),Z663,Z663⟩,⟨Z1815,(R Z5461 u91 91),Z1815,Z1815⟩,⟨Z2668,Z6340,Z2668,Z2668⟩,⟨Z3534,(R Z7279 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z908,(R (R Z4776 u78 78) u87 87),Z908,Z908⟩,⟨(R Z2051 u38 38),Z5721,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u117 Z2784 117),Z6614,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3778,Z7445,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3839,Z7480,(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2163 106),(R Z5751 u127 127),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2871,Z6690,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z207 65),(R Z4136 u93 93),Z7798,(R u65 Z207 65)⟩,⟨Z1235,Z5157,Z1235,Z1235⟩,⟨Z2319,Z5864,Z2319,Z2319⟩,⟨(R u57 Z3013 57),Z6910,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4366 u91 91) u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1509,(R Z5310 u87 87),Z1509,Z1509⟩,⟨(R u64 Z2471 64),Z6178,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3357,Z7116,Z3357,Z3357⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),Z4686,(R u95 (R u79 Z741 79) 95),(R u95 (R u79 Z741 79) 95)⟩,⟨(R Z1865 u104 104),(R Z5501 u91 91),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2709,Z6422,Z2709,Z2709⟩,⟨Z3579,(R Z7337 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,Z7576,(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R Z4868 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2193,Z5807,Z2193,Z2193⟩,⟨(R u57 Z2918 57),Z6744,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4197 u87 87) u93 93),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1312,(R Z5182 u127 127),Z1312,Z1312⟩,⟨Z2364,Z5990,Z2364,Z2364⟩,⟨Z3092,(R Z6965 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z566 4),(R Z4414 u93 93),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5382,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6254,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,(R Z7159 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4716,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u102 Z1970 102),(R Z5557 u93 93),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u53 Z2735 53),Z6484,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3642,Z7393,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3970 u127 127),(R Z7646 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,(R Z4889 u78 78),Z1100,Z1100⟩,⟨Z2232,Z5828,Z2232,Z2232⟩,⟨(R u121 Z2938 121),Z6782,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4250 u87 87) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1338,(R (R Z5233 u87 87) u93 93),Z1338,Z1338⟩,⟨Z2409,Z6062,Z2409,Z2409⟩,⟨Z3158,Z7048,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z640 79),Z4608,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5411 u127 127),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2623,Z6308,Z2623,Z2623⟩,⟨Z3475,Z7235,Z3475,Z3475⟩⟩,⟨⟨Z859,(R (R Z4754 u78 78) u93 93),Z859,Z859⟩,⟨Z2014,(R Z5579 u93 93),Z2014,Z2014⟩,⟨(R u117 Z2752 117),(R Z6546 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3732,Z7423,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4033 u78 78),Z7723,(R u68 Z166 68)⟩,⟨(R Z1153 u31 31),(R Z5071 u87 87),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2274,Z5845,Z2274,Z2274⟩,⟨(R u121 Z2974 121),Z6843,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4306,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1432 96),(R Z5290 u87 87),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2454,Z6122,Z2454,Z2454⟩,⟨(R u64 Z3272 64),Z7075,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z667,Z4652,Z667,Z667⟩,⟨(R u4 Z1822 4),(R Z5476 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2673,Z6354,Z2673,Z2673⟩,⟨Z3542,Z7294,Z3542,Z3542⟩⟩,⟨⟨Z915,(R (R Z4780 u78 78) u87 87),Z915,Z915⟩,⟨Z2055,Z5725,Z2055,Z2055⟩,⟨(R u117 Z2788 117),(R Z6630 u104 104),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3786,Z7449,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,Z7491,(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R (R Z4823 u78 78) u93 93),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2175 106),Z5793,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u64 Z2879 64),Z6716,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u65 Z219 65),Z4169,(R Z7833 u104 104),(R u65 Z219 65)⟩,⟨(R u57 Z1253 57),(R Z5164 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2325,(R Z5868 u127 127),Z2325,Z2325⟩,⟨(R u121 Z3028 121),Z6928,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4392 u93 93),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1519,(R Z5320 u91 91),Z1519,Z1519⟩,⟨Z2481,Z6206,Z2481,Z2481⟩,⟨Z3382,Z7124,Z3382,Z3382⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R Z4692 u127 127),(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5506 u91 91),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2715,Z6434,Z2715,Z2715⟩,⟨Z3585,(R Z7347 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3885,(R Z7591 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4875 u78 78) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2202,Z5811,Z2202,Z2202⟩,⟨(R u57 Z2926 57),Z6760,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4228 u87 87),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1317,(R Z5189 u127 127),Z1317,Z1317⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6010,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R Z3100 u128 128),Z6985,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4520,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1649 96),Z5390,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2560,(R Z6270 u104 104),Z2560,Z2560⟩,⟨Z3441,Z7175,Z3441,Z3441⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4720 u127 127),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5563 u93 93),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u117 Z2739 117),Z6502,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3684,Z7401,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z3992 u78 78) u91 91),(R Z7674 u104 104),(R u4 Z153 4)⟩,⟨Z1114,(R (R Z4893 u78 78) u127 127),Z1114,Z1114⟩,⟨Z2238,Z5833,Z2238,Z2238⟩,⟨(R u121 Z2942 121),Z6789,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4257 u93 93),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1355,(R Z5265 u87 87),Z1355,Z1355⟩,⟨Z2418,(R Z6078 u104 104),Z2418,Z2418⟩,⟨Z3203,Z7055,Z3203,Z3203⟩⟩,⟨⟨Z655,Z4614,Z655,Z655⟩,⟨Z1782,(R Z5416 u127 127),Z1782,Z1782⟩,⟨Z2649,Z6320,Z2649,Z2649⟩,⟨Z3493,Z7246,Z3493,Z3493⟩⟩,⟨⟨Z885,(R Z4765 u78 78),Z885,Z885⟩,⟨(R Z2024 u104 104),(R (R Z5583 u93 93) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u53 Z2757 53),Z6554,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3738,Z7430,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4040 u78 78),Z7750,(R u68 Z170 68)⟩,⟨Z1185,Z5086,Z1185,Z1185⟩,⟨(R u106 Z2280 106),(R Z5849 u127 127),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6860,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z436,(R (R Z4314 u91 91) u93 93),Z436,Z436⟩,⟨(R u96 Z1439 96),(R Z5294 u87 87),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2459,Z6138,Z2459,Z2459⟩,⟨(R u64 Z3281 64),Z7079,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z671,Z4660,Z671,Z671⟩,⟨(R u4 Z1831 4),(R Z5484 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2692,Z6370,Z2692,Z2692⟩,⟨Z3547,(R Z7301 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z935,(R (R Z4785 u78 78) u93 93),Z935,Z935⟩,⟨(R u57 Z2097 57),(R Z5731 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2809 53),Z6642,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3792,(R Z7462 u104 104),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,Z7512,(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z4851 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z2181 106),Z5797,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2907 u128 128),Z6732,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z250 u38 38),Z4181,Z7843,(R Z250 u38 38)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5171 u127 127),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2344,(R Z5872 u127 127),Z2344,Z2344⟩,⟨(R u64 Z3069 64),Z6939,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4398 u93 93),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1541 96),(R Z5332 u93 93),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2502 u104 104),Z6218,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3390,Z7133,Z3390,Z3390⟩⟩,⟨⟨(R u79 Z749 79),Z4701,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u117 Z1909 117),(R Z5538 u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2722 53),Z6454,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3593,Z7358,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3910,(R Z7619 u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4881 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2215,(R Z5815 u127 127),Z2215,Z2215⟩,⟨(R u121 Z2930 121),Z6768,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4237 u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1325,(R Z5202 u87 87),Z1325,Z1325⟩,⟨(R u102 Z2388 102),Z6034,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3104 u128 128),Z6998,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4545,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1698 65),Z5399,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2583,Z6282,Z2583,Z2583⟩,⟨Z3454,(R Z7196 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u96 Z803 96),(R Z4725 u127 127),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1982,(R Z5567 u93 93),Z1982,Z1982⟩,⟨(R u117 Z2743 117),Z6514,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3694,Z7408,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4008 u78 78),Z7685,(R u4 Z158 4)⟩,⟨Z1123,(R (R Z4897 u78 78) u127 127),Z1123,Z1123⟩,⟨Z2242,(R Z5837 u127 127),Z2242,Z2242⟩,⟨Z2946,Z6814,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z392 1),Z4272,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,(R Z5278 u87 87),Z1394,Z1394⟩,⟨Z2432,Z6092,Z2432,Z2432⟩,⟨(R Z3208 u128 128),(R Z7062 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z659,Z4624,Z659,Z659⟩,⟨Z1802,(R (R Z5429 u91 91) u93 93),Z1802,Z1802⟩,⟨Z2663,Z6330,Z2663,Z2663⟩,⟨Z3503,Z7253,Z3503,Z3503⟩⟩,⟨⟨Z895,(R (R (R Z4769 u78 78) u87 87) u91 91),Z895,Z895⟩,⟨(R Z2028 u104 104),Z5717,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u117 Z2780 117),Z6562,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3756,(R Z7438 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4045 u78 78) u127 127),(R Z7756 u104 104),(R u68 Z174 68)⟩,⟨(R Z1207 u32 32),(R Z5100 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2285,(R Z5856 u127 127),Z2285,Z2285⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6872 u104 104),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4349 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1471 u31 31),(R Z5300 u87 87),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2463,Z6150,Z2463,Z2463⟩,⟨Z3335,Z7096,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z733 79),(R Z4670 u127 127),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1837 4),(R Z5488 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2698,Z6382,Z2698,Z2698⟩,⟨Z3563,(R Z7314 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R Z966 u87 87),(R Z4796 u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5736,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2819 53),(R Z6658 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3805,Z7469,Z3805,Z3805⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29531 ok29531)
