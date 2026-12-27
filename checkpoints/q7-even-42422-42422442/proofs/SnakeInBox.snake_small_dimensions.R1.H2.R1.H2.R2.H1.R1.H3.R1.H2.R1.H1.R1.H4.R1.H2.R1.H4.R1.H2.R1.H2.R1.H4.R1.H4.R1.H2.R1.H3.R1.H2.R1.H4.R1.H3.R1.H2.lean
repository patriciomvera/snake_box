import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s16329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900806795214782494) (lf 57349) (lf 57349)) (node (lf 62125695672337) (lf 1044931881311469616) (lf 62125695672337) (lf 62125695672337)) (lf 1843423) (lf 3350935)) (node (node (lf 11476787339) (lf 1080963974181027894) (lf 11476787339) (lf 11476787339)) (lf 11732696719620923932726) (lf 132506789404841) (lf 3195253)) (node (node (lf 10330573028832560988168) (lf 1008916276016054344) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 990906280989769924) (lf 7986896947) (lf 109964249989192)) (node (node (lf 31339370061861) (lf 7674728314962298044424) (lf 31339370061861) (lf 31339370061861)) (lf 9002984002601856041108) (lf 3195139) (lf 1080943083728535568))) (node (node (node (lf 872488965) (lf 1008898681950699560) (lf 872488965) (lf 872488965)) (node (lf 11289920815357025861650) (lf 1062977066146562152) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 942183) (lf 3457353)) (node (node (lf 10671480967) (lf 113258019799098) (lf 10671480967) (lf 10671480967)) (lf 97926681079912863791333380) (lf 9224444023324234301610) (lf 107212047908880)) (node (node (lf 10551960965571011592206) (lf 1080977168588996686) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 44535523156041) (lf 17114783927) (lf 1144037463741677664)) (node (node (lf 128104984289417) (lf 129753110380556) (lf 128104984289417) (lf 128104984289417)) (lf 1777753) (lf 3522833) (lf 83571205685272))) (node (node (node (lf 2617319431) (lf 116553870213164) (lf 2617319431) (lf 2617319431)) (lf 31339772796967) (lf 7047258149) (lf 3473749)) (node (node (lf 936845490254913678) (lf 927853678659469376) (lf 936845490254913678) (lf 936845490254913678)) (lf 1646665) (lf 13503521126143666995278) (lf 918841536971112478)) (node (node (lf 15100813465) (lf 131949717815408) (lf 15100813465) (lf 15100813465)) (lf 123709085573325) (lf 8389566573) (lf 1080943082922672144)) (node (node (lf 59926403964965) (lf 882793497827508244) (lf 59926403964965) (lf 59926403964965)) (lf 14564270233) (lf 3178789) (lf 927825094175735832))) (node (node (node (lf 92919001325703) (lf 131949449314348) (lf 92919001325703) (lf 92919001325703)) (lf 11511308769138242404392) (lf 7449944167) (lf 3195235)) (node (node (lf 1220741) (lf 1144030862041055296) (lf 1220741) (lf 1220741)) (lf 1663051) (lf 7584194665) (lf 113262784528448)) (node (node (lf 1368103) (lf 747685508200841224) (lf 1368103) (lf 1368103)) (lf 132505178546321) (lf 8523817057) (lf 79173159223312)) (node (node (lf 16040468623) (lf 1071946882005975076) (lf 16040468623) (lf 16040468623)) (lf 6510321749) (lf 3522861) (lf 819742001921966110)))) (node (node (node (node (lf 548875) (lf 927828392979054622) (lf 548875) (lf 548875)) (node (lf 11216124835161333661736) (lf 828760198708920370) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1843297) (lf 3473729)) (node (node (lf 9887797105876965343236) (lf 109955995140154) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 17114325151) (lf 1080992019110461640) (lf 3424633)) (node (node (lf 7969822190145161560200) (lf 1144024264971583560) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1695823) (lf 68727329300565) (lf 112163273277516)) (node (node (lf 57728185999369) (lf 8781587002582412951560) (lf 57728185999369) (lf 57728185999369)) (lf 679959) (lf 3293443) (lf 711652308303462424))) (node (node (node (lf 2483134469) (lf 1008898683830009896) (lf 2483134469) (lf 2483134469)) (node (lf 2007219) (lf 8560081975002093977638) (lf 2007219) (lf 2007219)) (lf 1925349) (lf 3440973)) (node (node (lf 9346855575561) (lf 131949717749818) (lf 9346855575561) (lf 9346855575561)) (lf 125907840344261) (lf 68726792233005) (lf 79172890550288)) (node (node (lf 86441664369572064459407374) (lf 1008922872817385556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 44535523123217) (lf 8121131113) (lf 13087244408)) (node (node (lf 1400875) (lf 936856480001851404) (lf 1400875) (lf 1400875)) (lf 5973385241) (lf 3277077) (lf 954846689523925016))) (node (node (node (lf 1122313) (lf 8322023468) (lf 1122313) (lf 1122313)) (lf 93696104730989123407757334) (lf 7852564517) (lf 3473751)) (node (node (lf 10403094675) (lf 112158508154944) (lf 10403094675) (lf 10403094675)) (lf 57729796874249) (lf 140203907735759) (lf 1144021518340046878)) (node (node (lf 319523) (lf 1004417075240370184) (lf 319523) (lf 319523)) (lf 114912858284177) (lf 8523735103) (lf 819734305340571664)) (node (node (lf 59926403915789) (lf 1098966279941685268) (lf 59926403915789) (lf 59926403915789)) (lf 680011) (lf 3326245) (lf 954846692208443416))) (node (node (node (lf 110512261177481) (lf 139646433460268) (lf 110512261177481) (lf 110512261177481)) (lf 101717040758936) (lf 15638257831) (lf 3211625)) (node (node (lf 3691192343) (lf 1144037459110920256) (lf 3691192343) (lf 3691192343)) (lf 13893214411) (lf 132507192107217) (lf 123151745310784)) (node (node (lf 88859811120682653817520134) (lf 828750301493657608) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1745107) (lf 8389599345) (lf 900799098633388048)) (node (node (lf 12819193999) (lf 801734202898137130) (lf 12819193999) (lf 12819193999)) (lf 8389369941) (lf 3195187) (lf 86869740568606)))) (node (node (node (node (lf 1138821) (lf 1008893186271871006) (lf 1138821) (lf 1138821)) (node (lf 16174686353) (lf 1044936279357980728) (lf 16174686353) (lf 16174686353)) (lf 8302034753247350751392) (lf 3178821)) (node (node (lf 43432789811215) (lf 8053588026) (lf 43432789811215) (lf 43432789811215)) (lf 4362543153) (lf 7315742763) (lf 3375485)) (node (node (lf 1269899) (lf 1080976068808933452) (lf 1269899) (lf 1269899)) (lf 100948774286038799349235726) (lf 13724936103172250566740) (lf 116561319755860)) (node (node (lf 128104447402149) (lf 91270202834956) (lf 128104447402149) (lf 128104447402149)) (lf 1777863) (lf 3178761) (lf 83567179038744))) (node (node (node (lf 10000343173) (lf 100063880069164) (lf 10000343173) (lf 10000343173)) (lf 2007225) (lf 1925315) (lf 3359055)) (node (node (lf 44531361882121) (lf 918844280247222336) (lf 44531361882121) (lf 44531361882121)) (lf 8412670170696942895236) (lf 131957302051044) (lf 1144021517400522768)) (node (node (lf 8191210140627843072142) (lf 116556555026516) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 62127843418185) (lf 113643491687329514818043960) (lf 684626316519211024)) (node (node (lf 10994736881380184383522) (lf 1071986461069115404) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 8120901705) (lf 3473689) (lf 83571205734424))) (node (node (node (lf 22541666230281) (lf 112158239719468) (lf 22541666230281) (lf 22541666230281)) (lf 35737953558569) (lf 15638241445) (lf 3539291)) (node (node (lf 1243006692703223812) (lf 1080977167783411776) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 99135754527527676485861384) (lf 17114718439) (lf 13087211564)) (node (node (lf 1368227) (lf 87970057125896) (lf 1368227) (lf 1368227)) (lf 123709085556937) (lf 1148555360443547838) (lf 79173159174160)) (node (node (lf 12819243179) (lf 792723705108496420) (lf 12819243179) (lf 12819243179)) (lf 104576584825608356753915930) (lf 3260711) (lf 1080947481775046680))) (node (node (node (lf 7379454313395251101828) (lf 100063611715638) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1564735) (lf 66528037642313) (lf 3244397)) (node (node (lf 10671546515) (lf 8322482240) (lf 10671546515) (lf 10671546515)) (lf 44535388872717) (lf 132507057856689) (lf 10939727936)) (node (node (lf 8486322021408760414342) (lf 1098966279136378888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 102762974726248130400632900) (lf 8389533761) (lf 8265069165716397735952)) (node (node (lf 16040583335) (lf 1044928582776586282) (lf 16040583335) (lf 16040583335)) (lf 1843421) (lf 3359031) (lf 954849988058808350)))) (node (node (node (node (lf 1335431) (lf 1144001175227400222) (lf 1335431) (lf 1335431)) (node (lf 32439284424723) (lf 1044942876427747396) (lf 32439284424723) (lf 32439284424723)) (lf 843877) (lf 3342661)) (node (node (lf 9731956871) (lf 109959484866618) (lf 9731956871) (lf 9731956871)) (lf 1630403) (lf 15906726091) (lf 3506557)) (node (node (lf 1319061) (lf 1144026463994871884) (lf 1319061) (lf 1319061)) (lf 8781650092566125297806) (lf 8121147447) (lf 123153624596515)) (node (node (lf 128104984289445) (lf 101165807632396) (lf 128104984289445) (lf 128104984289445)) (lf 2023635) (lf 3375377) (lf 819738703387082776))) (node (node (node (lf 13221666949) (lf 8321974316) (lf 13221666949) (lf 13221666949)) (lf 2007189) (lf 1876069) (lf 3539279)) (node (node (lf 10035389090457605734408) (lf 1080973869248479296) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 6912811079) (lf 131957302001868) (lf 107212585271320)) (node (node (lf 15100813471) (lf 1080987064193646688) (lf 15100813471) (lf 15100813471)) (lf 53331750363153) (lf 8523833403) (lf 711647914015047696)) (node (node (lf 26941055131685) (lf 738678309751390228) (lf 26941055131685) (lf 26941055131685)) (lf 14564368585) (lf 3440927) (lf 900803496679899160))) (node (node (node (lf 79791760605864921497911300) (lf 116556286296108) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 66524279136297) (lf 16443547845) (lf 3440993)) (node (node (lf 14295408787) (lf 1008922871206674496) (lf 14295408787) (lf 14295408787)) (lf 8560226109437932765320) (lf 62129856946225) (lf 13087211578)) (node (node (lf 10773348923201055662114) (lf 7674485120582419595272) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 123709085556881) (lf 8523849841) (lf 954842291477413904)) (node (node (lf 11879637135) (lf 882795697656070180) (lf 11879637135) (lf 11879637135)) (lf 2056395) (lf 3195179) (lf 86865713922078))) (node (node (node (lf 1006739467) (lf 918834387863830582) (lf 1006739467) (lf 1006739467)) (lf 35738356211743) (lf 108807456308923179341512744) (lf 3285391)) (node (node (lf 31337759285257) (lf 918844283468480584) (lf 31337759285257) (lf 31337759285257)) (lf 100344827885064449117683724) (lf 1085498367919587504) (lf 10939760704)) (node (node (lf 57727112241189) (lf 7674638242969750470664) (lf 57727112241189) (lf 57727112241189)) (lf 134704470204565) (lf 8120967233) (lf 954842294161932304)) (node (node (lf 1071961176328683662) (lf 801737501433020464) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 794719) (lf 3211577) (lf 86869740617758))))) (node (node (node (node (node (lf 155653) (lf 918821193455861790) (lf 155653) (lf 155653)) (node (lf 35737416572945) (lf 1062946279820984368) (lf 35737416572945) (lf 35737416572945)) (lf 1827023) (lf 3375425)) (node (node (lf 11476885643) (lf 1080963974449463350) (lf 11476885643) (lf 11476885643)) (lf 12819292319) (lf 132506789388489) (lf 3277173)) (node (node (lf 10330573028832560971784) (lf 1080973869785677896) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1062963875027697860) (lf 2007157) (lf 109964250021960)) (node (node (lf 57727649128485) (lf 8560172030501967134728) (lf 57727649128485) (lf 57727649128485)) (lf 9003002017000365523092) (lf 3219847) (lf 79173159682064))) (node (node (node (lf 1409359877) (lf 92367030321192) (lf 1409359877) (lf 1409359877)) (node (lf 1515699) (lf 1099005863165591656) (lf 1515699) (lf 1515699)) (lf 942187) (lf 3539273)) (node (node (lf 13892837519) (lf 123153356161082) (lf 13892837519) (lf 13892837519)) (lf 97926681115941660810297348) (lf 1941613) (lf 918841536031588368)) (node (node (lf 10551960982613777399830) (lf 113258020143182) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 53331750412365) (lf 1144050111280365750) (lf 131954482544752)) (node (node (lf 8560081976655523119240) (lf 130852622024716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6510288981) (lf 3178773) (lf 900803493190172696))) (node (node (node (lf 2617368583) (lf 123151745286188) (lf 2617368583) (lf 2617368583)) (lf 34638441930791) (lf 7315693637) (lf 3539285)) (node (node (lf 7674638256168252850312) (lf 1008918473160097856) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 44535120453641) (lf 140203907735787) (lf 1008913529518686238)) (node (node (lf 15100813457) (lf 1144046255204139120) (lf 15100813457) (lf 15100813457)) (lf 132505178595533) (lf 14020088513050675347548) (lf 79172890624016)) (node (node (lf 59926403964941) (lf 936836693356052500) (lf 59926403964941) (lf 59926403964941)) (lf 761939) (lf 3195173) (lf 927825094444171288))) (node (node (node (lf 92919001325701) (lf 131949717749804) (lf 92919001325701) (lf 92919001325701)) (lf 11511308765289750265880) (lf 7047274535) (lf 3228003)) (node (node (lf 1745045) (lf 1080987063388209216) (lf 1745045) (lf 1745045)) (lf 5302231115) (lf 62129722695729) (lf 116561319460928)) (node (node (lf 10846928731713944436742) (lf 765699906710355976) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 132506252353681) (lf 8523817025) (lf 1143993478645547024)) (node (node (lf 12819194023) (lf 1098968479770247204) (lf 12819194023) (lf 12819194023)) (lf 6510321741) (lf 3178801) (lf 86865714036766)))) (node (node (node (node (lf 548883) (lf 954849990474891294) (lf 548883) (lf 548883)) (node (lf 11216124826914660876304) (lf 1044932980823097394) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 12986944728738600517712) (lf 3506497)) (node (node (lf 81000834017446539126980612) (lf 113254932676666) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 35738356228145) (lf 1080992019110461608) (lf 3449251)) (node (node (lf 3959676955) (lf 1144024264971616328) (lf 3959676955) (lf 3959676955)) (lf 44535523139655) (lf 13724936103172250681444) (lf 1144026468625399884)) (node (node (lf 97318121824421) (lf 9002947931467330224136) (lf 97318121824421) (lf 97318121824421)) (lf 974919) (lf 3318163) (lf 711652312061558808))) (node (node (node (lf 4630618117) (lf 1080956277868068904) (lf 4630618117) (lf 4630618117)) (node (lf 16443138213) (lf 7674728333653995716650) (lf 16443138213) (lf 16443138213)) (lf 1876163) (lf 3457357)) (node (node (lf 26939175854093) (lf 8322482234) (lf 26939175854093) (lf 26939175854093)) (lf 8412670172896167502018) (lf 110016824881924623630630956) (lf 79172890812432)) (node (node (lf 8191075032088930599054) (lf 1008922873085821012) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 53331750412305) (lf 8121131065) (lf 684626312492679184)) (node (node (lf 32438613270539) (lf 1062957271447273484) (lf 32438613270539) (lf 32438613270539)) (lf 6510288969) (lf 3293461) (lf 1008889885857677336))) (node (node (node (lf 13745036271623) (lf 139646432968748) (lf 13745036271623) (lf 13745036271623)) (lf 101717107859607) (lf 15906709733) (lf 3539287)) (node (node (lf 1220629) (lf 1144026463994478656) (lf 1220629) (lf 1220629)) (lf 99135754527527676485877828) (lf 17114734831) (lf 107213658521640)) (node (node (lf 352291) (lf 90165523808268) (lf 352291) (lf 352291)) (lf 132506252353743) (lf 115457101795695841518534718) (lf 79169132642320)) (node (node (lf 11068532859376786292748) (lf 6494001592850987663380) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1007699) (lf 3162407) (lf 1008889887468552216))) (node (node (node (lf 110512261243017) (lf 927841584031465526) (lf 110512261243017) (lf 110512261243017)) (lf 34638576115755) (lf 9076870068535266164902) (lf 3228009)) (node (node (lf 3691241495) (lf 131949449314368) (lf 3691241495) (lf 3691241495)) (lf 15772262603) (lf 132507192107185) (lf 123158389325888)) (node (node (lf 10847144912192639614982) (lf 882793497022201864) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1728707) (lf 8389599329) (lf 8265060158517142978576)) (node (node (lf 16040583339) (lf 828755800662409258) (lf 16040583339) (lf 16040583339)) (lf 8389369933) (lf 3227955) (lf 900806791725056030)))) (node (node (node (node (lf 1335429) (lf 1080950780041494558) (lf 1335429) (lf 1335429)) (node (lf 132503030800529) (lf 1062950677867495480) (lf 132503030800529) (lf 132503030800529)) (lf 1013431976714764448) (lf 3195205)) (node (node (lf 87420906365067) (lf 8322023482) (lf 87420906365067) (lf 87420906365067)) (lf 1441187619047669808) (lf 7449960491) (lf 3391869)) (node (node (lf 10671579275) (lf 1080976069077368908) (lf 10671579275) (lf 10671579275)) (lf 100949364644900102929465358) (lf 16443662549) (lf 116561319788628)) (node (node (lf 128104984289447) (lf 93469226123276) (lf 128104984289447) (lf 128104984289447)) (lf 2023641) (lf 3293449) (lf 83570937135128))) (node (node (node (lf 11074084997) (lf 4295442476) (lf 11074084997) (lf 11074084997)) (lf 16443187349) (lf 1990851) (lf 3408207)) (node (node (lf 82209907429028706310520840) (lf 927851479636181056) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 8412670172895966150788) (lf 1080994218402152652) (lf 107212584779800)) (node (node (lf 8191210140077751713934) (lf 1144030862041350228) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 44535388905489) (lf 2056315) (lf 711647908914774032)) (node (node (lf 10994736873683535806474) (lf 738678309348737038) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 5973286937) (lf 3522841) (lf 1143997876692058136))) (node (node (node (lf 40133852274697) (lf 112158508154924) (lf 40133852274697) (lf 40133852274697)) (lf 35737953558553) (lf 16443613413) (lf 3318163)) (node (node (lf 10182981044251920580612) (lf 113257751363648) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 114912455598217) (lf 17114718415) (lf 1008913531129298998)) (node (node (lf 1400995) (lf 828737101985054728) (lf 1400995) (lf 1400995)) (lf 132505178579145) (lf 1148555359906676926) (lf 900799095143661584)) (node (node (lf 11879669903) (lf 801730904363253796) (lf 11879669903) (lf 11879669903)) (lf 1810635) (lf 3309863) (lf 83571206193176))) (node (node (node (lf 7379454317793767399558) (lf 100063880151094) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 35738356244535) (lf 66527500509225) (lf 3162479)) (node (node (lf 10671546503) (lf 139646433427520) (lf 10671546503) (lf 10671546503)) (lf 59928551661581) (lf 132507057660081) (lf 8053612608)) (node (node (lf 1384489) (lf 7674584199774221926408) (lf 1384489) (lf 1384489)) (lf 102762089264516544363790356) (lf 8389402689) (lf 927820696129224720)) (node (node (lf 16040386703) (lf 1062942981286101034) (lf 16040386703) (lf 16040386703)) (lf 14832804045) (lf 3408183) (lf 1008893184392560670)))) (node (node (node (node (lf 1597575) (lf 1144001175227432990) (lf 1597575) (lf 1597575)) (node (lf 11289668611578869858322) (lf 1062957274937262148) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 876645) (lf 3375433)) (node (node (lf 10671497359) (lf 112158239719482) (lf 10671497359) (lf 10671497359)) (lf 1663171) (lf 15906726059) (lf 3383707)) (node (node (lf 1810593) (lf 1008919574282502222) (lf 1810593) (lf 1810593)) (lf 8781650092566125265038) (lf 7986798647) (lf 123156242071648)) (node (node (lf 128105521160357) (lf 107762877497356) (lf 128105521160357) (lf 128105521160357)) (lf 2023623) (lf 3408145) (lf 83567179153432))) (node (node (node (lf 13221798021) (lf 109955995140140) (lf 13221798021) (lf 13221798021)) (lf 1098979476094877844) (lf 7315726437) (lf 3375445)) (node (node (lf 114910844559497) (lf 109959216431168) (lf 114910844559497) (lf 114910844559497)) (lf 4899528711) (lf 1957999) (lf 1144021517937393688)) (node (node (lf 88521357598865) (lf 123153624793184) (lf 88521357598865) (lf 88521357598865)) (lf 62127843385361) (lf 17114816755) (lf 711647914283483152)) (node (node (lf 26941055131661) (lf 765699907515662356) (lf 26941055131661) (lf 26941055131661)) (lf 14564368537) (lf 3473695) (lf 7822338305145354944536))) (node (node (node (lf 79791760605869319544422404) (lf 116556554731564) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 66524279136281) (lf 16443547813) (lf 3490145)) (node (node (lf 1253525) (lf 1080980466318344256) (lf 1253525) (lf 1253525)) (lf 8560262138234951729288) (lf 7584211049) (lf 13087244346)) (node (node (lf 10773348921001831055364) (lf 720657313366704136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 132505178579089) (lf 8523849825) (lf 1008885487811166224)) (node (node (lf 16040468647) (lf 936838893184614436) (lf 16040468647) (lf 16040468647)) (lf 1663131) (lf 3244331) (lf 86869472018462))) (node (node (node (lf 2885787659) (lf 927841586850152502) (lf 2885787659) (lf 2885787659)) (lf 69823350956063) (lf 108807751456828358694338600) (lf 3342703)) (node (node (lf 10330428896601853558792) (lf 927851482454802504) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 100344827939109294114947084) (lf 1085498367919390896) (lf 8322048064)) (node (node (lf 26940786663433) (lf 7674647250169005228040) (lf 26940786663433) (lf 26940786663433)) (lf 9003002018649834406084) (lf 7584096321) (lf 1008885489422041104)) (node (node (lf 1450033) (lf 828759099197292592) (lf 1450033) (lf 1450033)) (lf 778319) (lf 3277113) (lf 1144001175226941470))))) (node (node (node (node (node (lf 90119) (lf 918821193724297246) (lf 90119) (lf 90119)) (node (lf 62126769446929) (lf 1071953479075741744) (lf 62126769446929) (lf 62126769446929)) (lf 2089183) (lf 3408193)) (node (node (lf 42334217707533) (lf 100063880609846) (lf 42334217707533) (lf 42334217707533)) (lf 17114325175) (lf 132506789388457) (lf 3309941)) (node (node (lf 6789122479188201341064) (lf 1080973870054113352) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1062970472298815690) (lf 68727329415253) (lf 112163273244748)) (node (node (lf 57728185999397) (lf 8560226073697495678984) (lf 57728185999397) (lf 57728185999397)) (lf 729111) (lf 3252619) (lf 1143993478646005776))) (node (node (node (lf 4630585349) (lf 92367298756648) (lf 4630585349) (lf 4630585349)) (node (lf 1466533) (lf 1099008062188847212) (lf 1466533) (lf 1466533)) (lf 876611) (lf 3375437)) (node (node (lf 7600770206283894702214) (lf 123153624596538) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 97926681115943859833552900) (lf 68727060930605) (lf 1008885487811190800)) (node (node (lf 10551960982613777399822) (lf 1144027563506466894) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 44535523155985) (lf 8121147509) (lf 131954482577520)) (node (node (lf 8560118005452542083208) (lf 134151156957196) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5973385289) (lf 3195157) (lf 918817891968090136))) (node (node (node (lf 4765048839) (lf 131948912050220) (lf 4765048839) (lf 4765048839)) (lf 34638307680295) (lf 7315693605) (lf 3359063)) (node (node (lf 936845490254913672) (lf 1080976068271767616) (lf 936845490254913672) (lf 936845490254913672)) (lf 57729796874309) (lf 140203907735783) (lf 107212987891742)) (node (node (lf 1008894837821472912) (lf 1144046255204171888) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 123709085573321) (lf 2089087) (lf 79173159059472)) (node (node (lf 26941055082509) (lf 1044923084413141012) (lf 26941055082509) (lf 26941055082509)) (lf 761931) (lf 3227941) (lf 8265096191712208519192))) (node (node (node (lf 92919001391241) (lf 8322482220) (lf 92919001391241) (lf 92919001391241)) (lf 12416639145) (lf 7449927719) (lf 3309923)) (node (node (lf 14295408773) (lf 123153356161088) (lf 14295408773) (lf 14295408773)) (lf 5167996939) (lf 7584161873) (lf 123151745286179)) (node (node (lf 10847144912192706764834) (lf 792721504474628104) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 8265082710607389065360) (lf 8523751489) (lf 7527172381168909221904)) (node (node (lf 11476983951) (lf 765703206855852070) (lf 11476983951) (lf 11476983951)) (lf 8389402717) (lf 3211569) (lf 918821190502924318)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954849990743326750) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11216124835161333661712) (lf 1062947379332612146) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 123709622460577) (lf 3522881)) (node (node (lf 9887797121270128132100) (lf 123151745286202) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 4362592313) (lf 1049465172316979368) (lf 3187075)) (node (node (lf 1302683) (lf 1008918474770874444) (lf 1302683) (lf 1302683)) (lf 61028331806791) (lf 13724918087124272316500) (lf 113262784872526)) (node (node (lf 101716168335525) (lf 87970862497804) (lf 101716168335525) (lf 101716168335525)) (lf 581655) (lf 3326211) (lf 711652312329994264))) (node (node (node (lf 2483200005) (lf 92367299215400) (lf 2483200005) (lf 2483200005)) (node (lf 1515685) (lf 8781478938181588418608) (lf 1515685) (lf 1515685)) (lf 1925351) (lf 3490125)) (node (node (lf 44531361898509) (lf 139646433427514) (lf 44531361898509) (lf 44531361898509)) (lf 7822338331541218279556) (lf 132507057873101) (lf 107212048367632)) (node (node (lf 8191210140627843104918) (lf 1080980466855444564) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 62127843434513) (lf 66528306077753) (lf 7526956208386795044880)) (node (node (lf 58827831877675) (lf 1062963868517138444) (lf 58827831877675) (lf 58827831877675)) (lf 8120967257) (lf 3375385) (lf 1080947480969347096))) (node (node (node (lf 40133852209159) (lf 109959216431148) (lf 40133852209159) (lf 40133852209159)) (lf 9076653869361651826838) (lf 16443580645) (lf 3359067)) (node (node (lf 46730922074131) (lf 954876376337989696) (lf 46730922074131) (lf 46730922074131)) (lf 99135164195684672269221896) (lf 16175194319) (lf 1008913530189774888)) (node (node (lf 417827) (lf 116009483894820) (lf 417827) (lf 417827)) (lf 123709085573265) (lf 140204310388927) (lf 918813493921529872)) (node (node (lf 11068532859376786243596) (lf 747687708834709540) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 614427) (lf 3211559) (lf 1008889887736987672))) (node (node (node (lf 6198790635083801870468) (lf 1008906378532094006) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11585104751532957909018) (lf 1908841) (lf 3309929)) (node (node (lf 10671562903) (lf 131949717749824) (lf 10671562903) (lf 10671562903)) (lf 15772278987) (lf 132507192074417) (lf 131954482479168)) (node (node (lf 12282306727) (lf 1044923083607834632) (lf 12282306727) (lf 12282306727)) (lf 1744981) (lf 8389599297) (lf 918813496874467344)) (node (node (lf 16040419471) (lf 882798996190953514) (lf 16040419471) (lf 16040419471)) (lf 15101305045) (lf 3277107) (lf 918821190502973470)))) (node (node (node (node (lf 1597573) (lf 1080950780309930014) (lf 1597573) (lf 1597573)) (node (lf 131953274978448) (lf 1071957877122252856) (lf 131953274978448) (lf 131953274978448)) (lf 1013431976714698912) (lf 3260741)) (node (node (lf 9731956875) (lf 139646432968762) (lf 9731956875) (lf 9731956875)) (lf 565315) (lf 16040960235) (lf 3416479)) (node (node (lf 1319067) (lf 112158508515404) (lf 1319067) (lf 1319067)) (lf 100949364644900102929432590) (lf 16443547861) (lf 123156242038880)) (node (node (lf 101716705222821) (lf 96767761055756) (lf 101716705222821) (lf 101716705222821)) (lf 1777815) (lf 3195149) (lf 83571205570584))) (node (node (node (lf 13221568645) (lf 112155286781996) (lf 13221568645) (lf 13221568645)) (lf 1351829) (lf 1597603) (lf 3440975)) (node (node (lf 10035389090457605750796) (lf 954873077803057216) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1630279) (lf 131957302051020) (lf 89620399194136)) (node (node (lf 10805829785) (lf 1144030862041382996) (lf 10805829785) (lf 10805829785)) (lf 53331750395921) (lf 8523849851) (lf 711647910256951312)) (node (node (lf 10994736881380117200906) (lf 792721504877281294) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 8120901657) (lf 3359007) (lf 7527172385566955733016))) (node (node (node (lf 40134926016521) (lf 113257751363628) (lf 40134926016521) (lf 40134926016521)) (lf 66524816023607) (lf 15906676933) (lf 3375457)) (node (node (lf 1243039678052057092) (lf 113258019799104) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 8560262142083443769540) (lf 1974385) (lf 1144021519950659638)) (node (node (lf 1351717) (lf 936823494652559368) (lf 1351717) (lf 1351717)) (lf 114912724066449) (lf 1148553160883421374) (lf 918813493921579024)) (node (node (lf 16040468651) (lf 828752502127525924) (lf 16040468651) (lf 16040468651)) (lf 2056413) (lf 3326247) (lf 1143997876692516888))) (node (node (node (lf 7379454317793767399556) (lf 900819989085880374) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 35738356244511) (lf 108807751488355205487820872) (lf 3211631)) (node (node (lf 12282224791) (lf 139646433460288) (lf 12282224791) (lf 12282224791)) (lf 100344827939109294114947140) (lf 132506789224625) (lf 13087211584)) (node (node (lf 26940786663461) (lf 7674593206973476683784) (lf 26940786663461) (lf 26940786663461)) (lf 102762974726248130400632852) (lf 8121098337) (lf 927820696397660176)) (node (node (lf 16040583311) (lf 1071950180540858410) (lf 16040583311) (lf 16040583311)) (lf 1810645) (lf 3424567) (lf 1080950779504230430)))) (node (node (node (node (lf 1597579) (lf 92363272060968) (lf 1597579) (lf 1597579)) (node (lf 11289920815357227327522) (lf 1098986071956291652) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 942181) (lf 3408201)) (node (node (lf 13892722831) (lf 112158508154938) (lf 13892722831) (lf 13892722831)) (lf 1613893) (lf 16040943787) (lf 3539327)) (node (node (lf 120957017735316) (lf 1008919574550937678) (lf 120957017735316) (lf 120957017735316)) (lf 8781650092016033906830) (lf 17114783987) (lf 123153624596547)) (node (node (lf 128104447385737) (lf 114359947362316) (lf 128104447385737) (lf 128104447385737)) (lf 2023575) (lf 3440913) (lf 918817891968040984))) (node (node (node (lf 1105927) (lf 112155286831148) (lf 1105927) (lf 1105927)) (lf 1499191) (lf 7852597349) (lf 3391829)) (node (node (lf 792721505079378056) (lf 109959484866624) (lf 792721505079378056) (lf 792721505079378056)) (lf 13893181639) (lf 69826572574799) (lf 89620801388574)) (node (node (lf 123705863954585) (lf 1144037459111116896) (lf 123705863954585) (lf 123705863954585)) (lf 62128917192721) (lf 17114816747) (lf 756683910557270032)) (node (node (lf 59926672416811) (lf 792721505279934484) (lf 59926672416811) (lf 59926672416811)) (lf 15101272265) (lf 3490079) (lf 918817894920978456))) (node (node (node (lf 79791760605869320014209030) (lf 123153356161068) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 66524816023577) (lf 15369543845) (lf 3514795)) (node (node (lf 14295441557) (lf 116556286296128) (lf 14295441557) (lf 14295441557)) (lf 8560262142083443769480) (lf 62129856913457) (lf 109964249595968)) (node (node (lf 10773348923200854310916) (lf 7674512142180183867400) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 132506252353737) (lf 8523849793) (lf 1080943082922835984)) (node (node (lf 12819243151) (lf 1044925284241702948) (lf 12819243151) (lf 12819243151)) (lf 2056347) (lf 3260715) (lf 86869740453918))) (node (node (node (lf 2885804043) (lf 1008906380142968886) (lf 2885804043) (lf 2885804043)) (lf 34638576148511) (lf 108807751488355205487591464) (lf 3482023)) (node (node (lf 10330573011789929414664) (lf 927851482723237960) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 100344827939109294114897932) (lf 1085498367650955440) (lf 13087244352)) (node (node (lf 57728185999399) (lf 7674674271766769500168) (lf 57728185999399) (lf 57728185999399)) (lf 8117540287063797563540) (lf 3162371) (lf 1008885489690476560)) (node (node (lf 35737416605737) (lf 882802294725836848) (lf 35737416605737) (lf 35737416605737)) (lf 1040479) (lf 3391803) (lf 7527172388865490616350))))) (node (node (node (node (node (lf 155655) (lf 927828392710619166) (lf 155655) (lf 155655)) (node (lf 11215908654132547092496) (lf 1098975076840013872) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 1826975) (lf 3440961)) (node (node (lf 9887652990688889487364) (lf 1144014369366933558) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 140200551833759) (lf 132506789159081) (lf 3252619)) (node (node (lf 7969822186296669536392) (lf 109959485259848) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1062970472298815684) (lf 68727597867093) (lf 112161125793868)) (node (node (lf 57727112224777) (lf 8707800026287440527368) (lf 57727112224777) (lf 57727112224777)) (lf 680007) (lf 3285391) (lf 1143993478646038544))) (node (node (node (lf 1409392645) (lf 1008898683561574440) (lf 1409392645) (lf 1409392645)) (node (lf 1466517) (lf 7231916401692590342182) (lf 1466517) (lf 1466517)) (lf 106994141370981130044981282) (lf 3391821)) (node (node (lf 1187857) (lf 131949449314362) (lf 1187857) (lf 1187857)) (lf 117111747322053) (lf 62129722466349) (lf 1008913528579162128)) (node (node (lf 10551960982613777367054) (lf 1144027563506499662) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 53331750412361) (lf 8121147497) (lf 10939760760)) (node (node (lf 8560118009301034107016) (lf 1062946276330831884) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8120901717) (lf 3227925) (lf 927825091357048856))) (node (node (node (lf 9597689991) (lf 8053588012) (lf 9597689991) (lf 9597689991)) (lf 93696104730989123407855638) (lf 7852564549) (lf 3424599)) (node (node (lf 3422724115) (lf 112158239719488) (lf 3422724115) (lf 3422724115)) (lf 57729259970569) (lf 132507192058063) (lf 107212987924510)) (node (node (lf 303139) (lf 139646433460344) (lf 303139) (lf 303139)) (lf 132505178595529) (lf 8523800687) (lf 819734305072136208)) (node (node (lf 59926672416781) (lf 1062937482922655764) (lf 59926672416781) (lf 59926672416781)) (lf 761883) (lf 3260709) (lf 954846691940007960))) (node (node (node (lf 110511187435657) (lf 139646433427500) (lf 110511187435657) (lf 110511187435657)) (lf 12416524441) (lf 6912794663) (lf 3178857)) (node (node (lf 2080579607) (lf 123153624596544) (lf 2080579607) (lf 2080579607)) (lf 5302214667) (lf 7584161841) (lf 123156241842240)) (node (node (lf 10847144904496058220550) (lf 801728703729385480) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 696403) (lf 8523620417) (lf 900799098364952592)) (node (node (lf 16040419495) (lf 792727003643379754) (lf 16040419495) (lf 16040419495)) (lf 6241820749) (lf 3162419) (lf 86869472133150)))) (node (node (node (node (lf 1106053) (lf 1008893186003435550) (lf 1106053) (lf 1106053)) (node (lf 16174686377) (lf 882806692772347960) (lf 16174686377) (lf 16174686377)) (lf 1013431976714764496) (lf 3547567)) (node (node (lf 1171471) (lf 131948912050234) (lf 1171471) (lf 1171471)) (lf 4362592305) (lf 1925227) (lf 3219847)) (node (node (lf 1269907) (lf 1008918475039309900) (lf 1269907) (lf 1269907)) (lf 100949364644900102929465414) (lf 13724936101522781798484) (lf 113262784905294)) (node (node (lf 92919941079177) (lf 90170691190796) (lf 92919941079177) (lf 92919941079177)) (lf 103367511432038938879508502) (lf 3547567) (lf 756688308335345688))) (node (node (node (lf 4630683653) (lf 100063611633708) (lf 4630683653) (lf 4630683653)) (node (lf 1515669) (lf 7674701315354766327856) (lf 1515669) (lf 1515669)) (lf 1892547) (lf 3539277)) (node (node (lf 26939175837705) (lf 139646433460282) (lf 26939175837705) (lf 26939175837705)) (lf 8412634141899923931268) (lf 132507057823949) (lf 107212048400400)) (node (node (lf 8191210140627843104910) (lf 1080980467123880020) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 53331750395977) (lf 8121032761) (lf 684626316250775568)) (node (node (lf 10994520700901422022666) (lf 1062977062656868364) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 6510288921) (lf 3424537) (lf 83570937298968))) (node (node (node (lf 40133852209157) (lf 109959484866604) (lf 40133852209157) (lf 40133852209157)) (lf 1515577) (lf 15638241477) (lf 3391835)) (node (node (lf 46730922074117) (lf 1008919572671742016) (lf 46730922074117) (lf 46730922074117)) (lf 99135754527527676485877768) (lf 17114718443) (lf 10939727916)) (node (node (lf 1351843) (lf 122606553661476) (lf 1351843) (lf 1351843)) (lf 132505178595473) (lf 1148555360443678942) (lf 79172890738704)) (node (node (lf 11879669927) (lf 765702107344224292) (lf 11879669927) (lf 11879669927)) (lf 1007643) (lf 3227943) (lf 1080947481506611224))) (node (node (node (lf 7379382255801213173892) (lf 1080963973643763766) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11585104751532957843482) (lf 62129454243913) (lf 3342697)) (node (node (lf 12282175639) (lf 1144046255204073536) (lf 12282175639) (lf 12282175639)) (lf 1679437) (lf 132507057856721) (lf 8053588003)) (node (node (lf 15503532199) (lf 1062937482117349384) (lf 15503532199) (lf 15503532199)) (lf 64327135043605) (lf 8389533793) (lf 918813497142902800)) (node (node (lf 12819161231) (lf 936842191719497770) (lf 12819161231) (lf 12819161231)) (lf 15101305037) (lf 3326259) (lf 927828389891932190)))) (node (node (node (node (lf 1138823) (lf 86869741076510) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 1098979474886524984) (lf 1466419) (lf 1466419)) (lf 1013431976446263456) (lf 3293509)) (node (node (lf 87420906365063) (lf 109959216431162) (lf 87420906365063) (lf 87420906365063)) (lf 1614019) (lf 16846266603) (lf 3473789)) (node (node (lf 1269909) (lf 1144026463994839116) (lf 1269909) (lf 1269909)) (lf 8781650092566125297862) (lf 2023543) (lf 123158389522528)) (node (node (lf 97318121808009) (lf 97867272699916) (lf 97318121808009) (lf 97318121808009)) (lf 1728711) (lf 3244301) (lf 8264961083723387158552))) (node (node (node (lf 11074183301) (lf 8053538860) (lf 11074183301) (lf 11074183301)) (lf 2007205) (lf 8929278100447367282850) (lf 3457359)) (node (node (lf 10035389090457605750792) (lf 1008916274136809536) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 5302198343) (lf 130307833233612) (lf 107212585238552)) (node (node (lf 10805829777) (lf 1080987063925211232) (lf 10805829777) (lf 10805829777)) (lf 62127843418129) (lf 8389615675) (lf 7600770206279531741200)) (node (node (lf 128654337392778) (lf 7674728318260832927758) (lf 128654337392778) (lf 128654337392778)) (lf 15101272277) (lf 3408159) (lf 900803496411463704))) (node (node (node (lf 40134926082057) (lf 113258019799084) (lf 40134926082057) (lf 40134926082057)) (lf 31339772715033) (lf 15906676901) (lf 3408225)) (node (node (lf 1220755) (lf 1144027563506122816) (lf 1220755) (lf 1220755)) (lf 7969930299079227113608) (lf 7584211053) (lf 13086752826)) (node (node (lf 10773096719422698307588) (lf 1062924286097981448) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 132506252353741) (lf 8523849849) (lf 927820693310537744)) (node (node (lf 12819243175) (lf 855774099891798052) (lf 12819243175) (lf 12819243175)) (lf 2056403) (lf 3162411) (lf 1143997876692549656))) (node (node (node (lf 1138699) (lf 918834387595395126) (lf 1138699) (lf 1138699)) (lf 69823350956091) (lf 108807751488355205487820840) (lf 3244399)) (node (node (lf 1253401) (lf 918844283200045128) (lf 1253401) (lf 1253401)) (lf 100344237589254090412032012) (lf 1085498367919587536) (lf 8322023459)) (node (node (lf 31338833174565) (lf 7674611221371986198536) (lf 31338833174565) (lf 31338833174565)) (lf 121510330671253) (lf 8121098305) (lf 954842293893496848)) (node (node (lf 1071961176731369638) (lf 1098971778305130538) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1810637) (lf 3178809) (lf 86869472182302)))) (node (node (node (node (lf 7158066364012550996100) (lf 900812289283194920) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11289920813158002606098) (lf 1098992669026058320) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 876647) (lf 3424585)) (node (node (lf 10671480971) (lf 113257751363642) (lf 10671480971) (lf 10671480971)) (lf 46734412161093) (lf 16846250155) (lf 79169334018064)) (node (node (lf 1302559) (lf 1080977168320561230) (lf 1302559) (lf 1302559)) (lf 1712209) (lf 17114783975) (lf 123158389555296)) (node (node (lf 101716705222793) (lf 127554087092236) (lf 101716705222793) (lf 101716705222793)) (lf 9076798002143725928598) (lf 3457297) (lf 83570937249816))) (node (node (node (lf 1006706695) (lf 113254932676652) (lf 1006706695) (lf 1006706695)) (lf 34638441930803) (lf 7047258181) (lf 3424597)) (node (node (lf 936845489248256136) (lf 1144024264971190336) (lf 936845489248256136) (lf 936845489248256136)) (lf 15503843527) (lf 13503584177088541573222) (lf 107212987432990)) (node (node (lf 10805780625) (lf 1144037459111149664) (lf 10805780625) (lf 10805780625)) (lf 114912858317001) (lf 139654823035114) (lf 79169132527632)) (node (node (lf 24741897609229) (lf 828750302298963988) (lf 24741897609229) (lf 24741897609229)) (lf 15101272217) (lf 3522847) (lf 918817895189413912))) (node (node (node (lf 79791760605869320014209028) (lf 123153624596524) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 66524279021593) (lf 1892455) (lf 3162467)) (node (node (lf 10268876933) (lf 116556554731584) (lf 10268876933) (lf 10268876933)) (lf 8560262142083443753096) (lf 7584210993) (lf 112163272884288)) (node (node (lf 1026913085091496068) (lf 738678308946083848) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 123709085524113) (lf 8523817073) (lf 79172890787856)) (node (node (lf 16040583345) (lf 1062939682751217700) (lf 16040583345) (lf 16040583345)) (lf 9224371956932425629850) (lf 3391789) (lf 819742001653530654))) (node (node (node (lf 10403045515) (lf 1008906380411404342) (lf 10403045515) (lf 10403045515)) (lf 69823216705567) (lf 108807751488355205353373736) (lf 3178869)) (node (node (lf 10330573028832560988180) (lf 1008916275747618888) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 130306155323589) (lf 7852679219) (lf 139651063988288)) (node (node (lf 57727112241161) (lf 7674701293364533772296) (lf 57727112241161) (lf 57727112241161)) (lf 9003002018649834406036) (lf 3187075) (lf 1080943083460100112)) (node (node (lf 35737416605713) (lf 936845490254381104) (lf 35737416605713) (lf 35737416605713)) (lf 778271) (lf 3162431) (lf 900806794946347038))))))
set_option maxRecDepth 524288 in
private def p16329 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x572534c00912e607045344a6794ce25622c2c4930b0929564c489590837124c5334157801225cc0a3815682b3010c0a3841b02ce106420f815914aa299a20dc1470b961734346868f0b8217640ac841b14cd055e0448156947f0e441c98a3e94db077c4c44a6780fa06ca2c2c4650b09297e1f6837e94b700244b981cf03a225d44bf817714f9296620f816a94af0a5417982a494ab295c2e046178ca6185a4c0c07b00f225dc0e989588cd729d42e045e792ee15fe0df895484370a541b782a2835f176c34385c502b9066e0048973031b07144aa4089801225cc043c02912a9020603c80ab010d00260cd808112ee00242498989083e06bc0c6897d044a25ec2bf823f130100260d7819b031a25f40c88985046e262c296822512f600242308989130206bc0cd818d12fa02044bb814b011205cc10d8979051629b411f81b104c2297c2eb457f810225dc0a58235046e25744c580c709fe179c3354009844a25ec0d7819b0322261404089770296022411a823712ba262c27f843d0cd615fc2eb865f03660024213466b835e066c0c6897d03222614296843d02e6199c33f847b0a1a0b0452d45838d0e19aa0cdc22d010225d44bb814b035e05cc4be819b044a25ec12081650b9a160c2f4808112ee052c11a895d018e087c27f8a668b0b052c2e585d702ce15f600281b2833710840d7808112ea25dc0a581730b0a089411a897b12ba066c06380050af9178e104855f04c116164be85e312e90c1e4c481f512b1066e040897512ee052c04481af02e6107c2108463036626142ec85db0336160c2c2897d0b9a17ac120830702c51d0624989888afb087c5298162893b15f40064081835e05cc10d8979045a25f4040828b12fe08d411b822512ba262c4bd80c709fe053424e89750482087c2f485830b9a2a040b2449d845a25f410d897901020a2c0f1897e810312744bf808114dd178e1208a588103022410d89790bc602044aa80bf12b202ac39f45e3829212744bf822d12fa02240d78173043625e40f581e912b22a142e5857f0bc6082452a84d8893b08b44be81af02e612742bf85cb0e8229f44ba4741950e07944aa81af03222614044821b12f2256405f80ab0e82079c26e8988950f12742bf85cb045a25f40d78173043629f44ba819103ce13f224ec089035e05cc10d89790bc6127426a8208893b178c54380890436053c4228a5509b212740db4a55829e2952543c089035e05cc10d8979010225544ac80ab040d2a1653e804312fe2a040b34a838b02003253fc14902ca059c122804312fe07a44ac4089843625e453f8088950311940f5898894fb0524121816502c61194021898903da2562044c23512ba0224013895494df078c4ba4089843625e453e808912a9169e14a844706de0a92044c23512ba299c10d8979037625dc0a7849b035e05cc112822d12f625f406384b705de06dc03b80810962256426a80ab0112169c2ca8a5b0b060b042438669130a14b423e45a781aa02242d386870b2d179e2bf85e7043d06be10d8979029e06bc540815f002225540dd81c714de25da540c1af043625e453fc45714fb261c0e389548b671a342f3458f8b1e16ca53dc3d9060929e6287868581aa162e2c5868485670a5c1594a6b8c2a19e4341498183e225fa0d7c22d12fa08944bd823512ba08dc4c58955004e12e44c08295088e0dbc2c382a505de06bc179898708ae126c25b41af92aa12e44c08237131608d44ae802706de08944bd80c712ee29ac03d823512ba08944bd80c7046e262c27f814d045a25f410d89790bae179c0d781b3043e29b4249824112fe26240f889748b0f031c27f814d0c2218542bf85870bce16a4341821f0a1a096c0694a778d1e179253ac68d0b9529ce2c285ce94e312440d84497892e12641ef4a6f94aa261a0d7c07b037606ba2d5c5cd0d1e176210dc5ab0436075c4bf421b8b5629c4537821a94e3052c5344a6f94d229b61358a58843708b44be821b047e296210dc2350b56062c25c8981046e08944ae898b06de00bc4bd80c70436179c535c57f0b460352534c1cf12ed16ae2d58a67846e262a10dc0c70435299603d81b5091e124c2488989130e298e27584b094c3179c52fc68d0bed297614b803b08ba0aba52dc36d06de260414b803b08ba0ac252ac49b036d16ae52a89748b17162c2d54a5594aa2966112897a94af1a342eb4a55829208d44ae822d12fa031c27f8241043e179c2bf867f14aa12e44c0844706de14ac2864a55845a25f4120814909fe08d44ae80c7043e17a42c185cd02e606644c2846302c9294e2e6868f0bd105f60a6817d04820b64183c007043d0c0e18383d3060529461dc8a4f87ea0dfa25cc14f007611740af44b5888a00b40ae4429896a10a425c4a4d8122234a525c59914931a6c2da4a47871e16e43458646948b15a445e4a438ad2155c2b688ee948301042318166947f1004206854f07b20c5a310c67d0c4128f620083bd06be104204bc09705bf043409542d988c605a2088c2df07220b62087c10f0222007a23fc6950c7911f623f841908f928ee17182f6947310041a883ef081d28de4b489610482259a51ac101021316d434d85ac820b04241ca81048107020c0db44c188c2124c2604a3380d60b6a083c39d072601ac06d8267020d28c6086812c89b326244c384d912f1) (q (ReplayFast.packedGroup 6 0x112c2594005810e25fc046897b04d625dc0018979001225cc0a38975048a05d4002895903da262423281650b961a342e08955001225cc0ba81c502ad00160018979001225cc4ba8175011a25ec043897f048a051c02181630b961a342e0819b02ad000e043897f011a25ec0048973028e01dc4c5844909fe0014135897703a6073c0ea895912ea2624021824508ca05ac2e585cd0d1a1a3c2e085e9043e000c063815b12ba05dc117897c800b02344bd8077131613fc00489730892051c0448977000a25d40ed81d9032626244ac807d036a176c34385c50bd6198c11080030016057421381c108c2261c2fd8984800b02244bb808d12f601dc4c584ff001225cc043897f028e091410e85ed0cf217442ee815912b207844c4849308ca00120acc07d008629640da4089811a25ec03b898b09fe00244b9808712fe051c0e981cf03aa25644ba8989048a010c232821d14a605aa03bc00912e601dc0ac8439088a11044c3898509e2022424d84b0811301dc0ac808712fe02344bd800912e625dc135808912b207644ba81af048a176c3438178835f021c4bf808d12f609ac004897300ee051c2bf81b082f310740a381788113021c044800912e601dc0ac8441130a11144c3808f0bf607e2044c07702b21064043897f011a25ec0048973028e07540ed81e112ee25d44ac826b048a010c03e816b0b5606d203bc48f083e01dc4c481af130e114c5314077811a25ec043897f032625d4122841f084a123c0048973028e124c4bb815303a602244ac804302d617343478581036e01dc00680c7047225720c9c1cf03b61d044bb4159810e25fc046897b001225cc0a381590366091411f897512fa073c0ed81d912ee26244ac826b08c201f44c281b50bb617ec34389870b8a07040c941b388be021c4bf808d12f600244b98147036626240ea81db03c225dc4ba895904d6118c021807d130a06d422684ed0bb61a1c2e7816302e6122a0d9c421010e25fc046897b001225cc0a3846512ea073c0ec897712b209ac03e81b50bb61a1c0bcc5eb043905660ac8987035e05e44c441af810e25fc046897b001225cc0a381d503b607844bb897512b206cc12280430bb629cc0b5417982b2261c043897f011a25ec0048973028e06bc34785d9036625dc0e981cf12b225d4021824502d6173c343867702f106ce0a3826b038229c20d7c159130e021c4bf867502f3152426b84be82b3021c4bf808d12f600244b9814708a605644c281af12ee09ac0bc897503b607644c4895900fa06d42ec868f0cea06962a484db097d05e6043897f011a25ec0ac8985011200244b98147048a05e40d28164835f021c4bf808d12f600244b9814703a6073c0ea849b12b225d44c484b1008609140bc84d505b2173c2a486870cee12fa0d2c66b02b5056627884530112021c4bf808d12f600244b981470962126c4bb826b12aa06fc0d78a64800b05ac00281b4810f00244b9815912ee15fc043415982b200244b981d103c625e40ba8974810f05640048973028e021c34385db034a25e40ba897503e207bc52a4193801225cc0a381b2810f064c2e28086836708cc25a895c810f00244b98147010d064e0ac800912e611244c581b312f206040c941b382b200244b981d712ea05dc0c9c23112f905660048973028e05644ba81d703c607c40f7897912ee26244ac81b90836176c34385c502ad05660d9819312ee00244b9815702b217044ac868d03ea16144c441b3832625dc004857f12e5064e046897b001225cc0e881eb12f226242328a7f0b961a342e0818d02ad02360048973028e088c4be808d12f206040ef81930b821a342e581b312ea07cc4bf820712ee07a45428958840f07cc4bf81b312ea077c0c985c10d1a088c4be800912e602344bc81810b0a056418341f3836625d40ef81930b821a342eb85cb044625f40048973011a25e40c08147048629f40b2816312ee107c2be41b3836625fc0ef81930b821a342eb800912e6051c0f181f103de29544bb41df811a066c4bc41b3844625f404689790516077c4bb81e512b22554111897d001225cc0468979030206ca0efc22312fa02344bc828b001225cc0c081b90326170c34785e50412081c0ef81f312b202ac4aa41df92f2137c4c441b3838a02ac0c9820714ee170a0c9c22312fa00244b9808d12f206040ab408d832625540d9822312fa00244b98229044e262c2e185c50b8e1124295868f0d0e19e433486710b2e1a0c04689870392150428584230956135c536408d801225cc224819312aa00a40d9898103a225dc0df808d05de10a427584f103be2624230898483bf13542788477130906960ef8741001225cc0a381dd14cd064e0d2881d12fe064c114822312fa26144c5852d051a211a0d2c00912e62074111897f032606940e785e6832705cc111897d001225cc0c989750486124414685f704c1207640e81b3844625f4004897302ee25d40c28985036617ec4c3481d92fe00244b98a5b12ee15fc111897d051a207252dc22312fa296c2e5868d0b82089e0048973028e08a4113898b12ba1124016815a8bf713c422584690326122a2fbc52b0452262a248c1470bee17ec34686790b96171c0b28163083200040ad41b3801225cc222822312fa051c0bb897503b2256453481cf12ee124403e81b30bb61a1c2e28087810e) (ReplayFast.packedGroup 6 0x175e424841d06fe0d742e8c5971085172e0ed85ba8b8f0e3c31082ce86ff212418382810e7e1e441f88847076a172c41d80530b8e20f419983eb07060edc4208507053e020c1b8852f0c86163c1bf45c78f220a0439f830707e2211c1da81390fb2039c1ff88490aae0e0c42583b70b8e21041b383e90a0e20cc29b810b0242173e2db847f09220dc4170829d0601171e04785c68b970c1c20e83f103c100c6018806e8b8f024441f82e909a60c62041c2d101060dc20c1c5b90c6a060a177c1e508a5074e19c883b03a60bba2e2c0e904b604022e1c2b70621170601a82ac8b7f154c320428185020c1c1b1841c8b7b0b2c04082f482c70fc40b140f181e2007a2dac83b0b5f0ef40db45ab88b20aba2d4c2e9062d0a0614083070b4f0fc420745a5879a0c4225ac083059908ce11984b48b430fb41db83828b3f11c416845978ad6211a140c84702860a020d3c46d034d16561f783828b27113c155458d87da100a2a5c031006a0df2187c2f5061e040c312418387f6060a0d2c461034905e61a38178835f0fe40d741638802058a1fec44314ad05fe0bf8a40824b0ffc092421f829a087a0b3c14902cd0a8614a82a085470a5415142a5852a0a92188c3fb06210dd61b3837486e30d9c1b8412987fe04a2090c3ff0241049e1ff8126862b0ff42a5431387f60c52187c3fb061d056e1fd8312828f051c0ad45898c1e1782255c68f095516163478a828b031a3c340457f8d1e184a2bec68f0b49155634785c28aa719f431545518cfa167a20bc68b082d153e345868889231a5424845498d2a189a276c6950bbd126e34d849a89bf180433d44dd8c0219ba26cc6010c31135e329859289a319e42d444278d1a109a24ec68d0939133e3468672884f197c21344b58cca109a255c661084d0f4632883d0893719341e844918c9e0f421c7c649071d11a6325838e882f191c1c7400d8b1a00320b4c14902d11056075812387fe048a205c3af07e70fe4205416b87720fcc0b54413821a04d4076812c85bf00bc2d34097880e025a158c40705bd0aae14b82aa82bf0a5c158414f829e057a207c4010829100e200841287071004207436986d20e0a1bec36906f90e061b48380855b0a5c15642af852e0aba0dbc401082d054e0a981b68633100c18c431788060c5a18dc40306350c76201831c88a710142a7444d880a154a098c407026111162038a308257101c095412d880e04b2097c407025d10962028550884710142aa428f877a0a3a20fc3bd1471073e1f884010286073a20ec847108a15a4424437f82720dfc080441b806a0c0220cc0cb023904ce20381328823101426582850aa90dfe07387d883a710140e9437b87ee04720c1c121079a0c42021c3af07f204040c1804286e70ba4182430790860c1c423435181d20922183c56b10910bbe2ad884a85b307cc2db4093880e024a147c40107de0d44208428d8d32197431641b1880206c2145c2b714760b34040c0810c4d0a06424826b8ad6210a130c3ff01ce048a125c68b0c3d02362de808d0525082e144820a83671014264854f073602740d942458206186a121c36706e508fe08185988467003432985888453019c1b080c2844f014408041d3863e0cac19a883f03a620f20bcc2bd02f1088630785a082071a6c31840fb82060e1407d420b880a082a10ec1810c0d05ae1b4816a805b0da4016420d88e60ec402a82b706520b3a105c4cb0aa5082606b80e1003d07b620081ec840f043c08e41f986d229420fac24704da17cc0f9c6950bf907c61b3829f06e107be34d85f083db0efc20941eb899e07920f3c69b0c8a0e3a0f2c51d0a3e10da0f1c369149d0786200835d077a103a0efc60f0c19076e33e863683b30d6c18241d780a604020eac05312a5074e26482bd05d20c5a0e7c363082906d6029896483670d3c18d41b187de0d5c20741af87560ce4205419b86d2297a0c9c60f0b7d063634585f4830719640c0c68b0b5d05e6264831682ef03a413e81768227044c2da4177875e0fe408580ff024505d629e853b086d05c61b4837e82d70a9c1bd416581d602220b1c143082503fe08480fe82bb039c0444075880a0a24265855480e701cc007807482b3133c268843682af130c262843682271a6c32a409781e6025a049c113012604aa055c65b011b197430540878802021a045c6950d2502261ff82750216048a043c3f10825020e31e80818d2a187203cc68b0c7d01de2da869b0c05010e1d7840a805b0fcc153837c801309741da8100800b10f42948476800700244b9800312f20634002800312f2021c4bf808d12f600244b9802d12fa08fc0c0828b02ae17042e1868d0d1e17fc2fc85e50bc60a02016c005011a25ec0048973028e08c44c5844909fe08bc4ae802d018e057411085b30b81002e225848a800b021c4bf808d12f609ac4bb800503ce079400180bf12f200244b98955038a2564055800b02e606044be8183130a11a402184d9005201dc10685e50d1e16540404077810e25fc001828f12f1010e4bf808d12f609ac4bb81531292126c04181b7002e05c412581330e6609d439f400b800625e44aa800912e607140ab800312f2021c4bf808d12f609ac4bb800503ca25644aa80ab00f200244b98029038a079c4c485c30b8a1a3c34385e50b2e082c04584d509b21374177849b130a))) (q (q (ReplayFast.packedGroup 6 0x9d429b8125070e16dc1c484908cf70adc2de4679864a0c422f4c33305c617a21ccc39908a5066e1db819a8ceb0ccc05c46738b3202da208c521082119c652580b48c0313241a58601147e0e0a1c3c3ff05c6024419285cb02420e1c29ac4910b6d0d161a283828a4714d429b889480bb0b8c02e451581c60b7628a81e280d301a416e439f885e10cc291839e8a7f10cc218829b0a7d1226215842f0911176e03385da8cdf00ec29344e989d2114a1e2c3b7033616ac1f642fd894e080404289a685f30be41e282fc8cd7284c4e380f912dd0a0607382808cc31484211449b87fe126a1b4c3f5063307e433042ed89920bb204ec4cd013a0c621a3c50701910bbe1fa836885db05e41a383d905da120c17746658a3e108a331c4a9010a0bea309c4550c25198652e836881bb0eec06e465d895619d22e5c2e3012204842e58310801309d4073826102120022242c3f1076e1972216c481090a05d2035c0db00d50e7e14c836b073d002e005844b085918de24583bb0b56037222cc3d507ba0472061c211069e030a157c0db09160fd41dd80dd08b20abc2a582310209017e265845280bb0d9c1f3849080030174000805e8937042c24d406584ce0192035c06b04ce041206ec0dd03c50a0e1f8828286370274269831a85070edc071817081eb03d4141844484870f9c121425984b218da113c3b5044d13d605d84f48c17183430541d987ee07622e2c3b50b8912ce1f884b286f311641bc462d87de18b219ec0f5067905e6202817887fb00ac1fe447787e219821f6c3b707d905060a08476812f04dc04b451f8a3e14740ba8157089919860a18a3c861f0b8c187465f852e0fd432ec0e306f918c631885730ad61bd2318c6fd0af21ca204dc137021a026a245c3f50c610d7e14b8299085e10ac1de835f05aa0b5c034848a8a7f14fc1ef465b874a0ec43884651832e053a1b0c3610ca1194e1e082970532121c51940ef8a4203ba2cbc27f0b2d18c61dd86308ca30a5c14c806707820b5a327c29b053217b2091c4370c9a193c2b7872881df03bc1cf41138226048a327c4370e2e19362bb85750dd5187636f829f0dc512ce1a68143081d0fb61f6837c86f30de40af447787e207b20bfc46108ed05260a4817e84c3042c130419d88a20674019814e88ef11dc30e8146885b10b4259464b89720c0227ac1a109ea0852324c4f10429191e2ad88e48c8b1bfc37585610de905a602081688c7f15e42b6893e8c7b19542f8c3a30be10c9e15b83270621131e26382bf062d16fe0a085ae81930e942df401f819201fc00f46378a3211cc298463181ba0df2089c3a3022518b61a083828c570f141f9461f8686187a1e4c5bb03b616e41ff8091056e105c1e483108773132c211844d0726147c1ea837d02e211640ba402d877200b2313c1e50845025604a8099003d0d561aa80c48c3f132417484fd062e1204242839b079907ae21281eb08990d1e1a384c909f9187626e85c88bb70d84062412f877a176a079c3d9089903c607980f08137026c097435987de0d62098c09b026117fe1f785fe8c330ef41af81b68b8f0fec15b85c686b30d6420745fb8bf604a22dfc3e7053e16fa306c3ad0c1903fe07380ff04c1184e01c82b281870274061460f81d603a43c5460d874e0ed43e2460b8f8e0ebc4944243853e090a2f3c29f0bcd18061a5840e8bff0d5c20745fd899216a2089c1130be10046008806e8bf7172c189422784be089a2fcc4cd06860c622fbc4cb084517d626e800c8be7015405b45f187c20fca2f6c4c9062d0f360ba845285b7115416d430780a2097c021415b81220f340ad4281812204820e9c10b0501021e18381d3077e021c0e98141060d17ae22a82ae8bcb114c21284bb04e2179418945e98122170a2dfc3710b7e0bf22f3c3e7147616fc1b8449b8a6e126a2f2c639032604922f1ca490206106620c81208bc3292409245dd88b20aaa2edc48706ba0b722e8c2bd062d16d6171849a8b2f024409240a1813e028400f458d8a5a284a032c0650209149e22e82b2896b0cd41f9441d8976108a20cc38d0621105613e810b08290f361e6812086eb0edc2c6431d87360c7219ec28702590a0613f826084d711fc20c824283a721241ba833d108a0c7c13581d30b4e210a0e9c28103a61cfa19ec31f04d60a0439f833d067616d4421437584d61e441ba83a107520ebc420858d10850dd6424826b06ea21041fa859710860edc201437b81ce024407e81838302060a1bac849083a176c1f4826b0bba174441d837507e2103c1ab834b107a20fc14f82b7096a0dc21bac849083a174441d85270fb204342ee83e904d6210c1f9865708fe0dc41ba829f01960dec41e45d184d617422efc39d0259149e2ed83e906ce09ac140873f0f220ffc07385dd0b2e210c1f885af1076211c2078357069620f441f829f056e024404181830a4e105a2eec507108d176e13582810e7e1e44029883b0ba317442d7c35d0b5d175e15b80910306092c167437f877a100a135c8490f22175c41d83b305021cfc029841d06fe0c7c135884107ea165c421840d069604e441f87d9056e024407381830496060416680fd053a032c1be45d9871a0402135c3e9108e141c13587910bae20ec1d9841d06fe0c7c140873f06ae0d2c09c883d107e1f6414f82b70122039c1b880790305) (ReplayFast.packedGroup 6 0x280a315c995134206f44c9461f8ada246210ec21d0525095631b82ac806300c408e408d84ea09540468414817b0adc17180bc8bfb021425482f88bf70adc1948312863b0b8c33140f381e60c722e1c3290b85179e1d885070bcd17e615b808f0c660c4203bc29300ee057221fc43f1105078e07181e2887f21bc2b68880824f10fc093457592b20b1c4db4419883215ac2ba88ec8be709c42fb433d821a0cf22f6c5370fcd175628c80eb04fa0ec4048810b079204a22e8c7250ada1c8a2e3c289082502a64ca80a912c903be20280ee821f043435f86bd021d169614f88ba80ff01fc08680a48b3f27444f381bf132911ee029800881070ccc14f808285cf0adc19480910bf506de09e81b684c7098c530821e8547008c21e82c706de0a8c173847a88d30adc1da85c708d214bc2c781d68adf15bc3ac428d851a150a2c5c6710a1915be3bc856d0eed152e1f88139080514d6257843682e3152c0b844e189c20012298c6cf0da219944334511888e14420dbc3bf036d14461b7821b14d61442292c36f043629ac286451f89fe031c53c451d8c62143e375871f0ada1c5a250c98d0942265a069c0c701a5087e27f821e87bb11040a34169848205a2099c3dd0265075e1d981d6896b0f8c19a840a8943031c1b784ff01a6162c287430d81a60c34152449f818e034220ec2e30a6905a653a85b302d2108410f440982860dd201fc03f004202a402c43858a0e14c20d1c22d0345054e24f8152824b195409242a1827211120bbc02108760bcc093c2c7054104960938125070a05da16ec10314920b721edc2030be5056e0488a4902060f1c13884230976056a090c05702420cac1ed412180ae04841edc8d30ae6248a090c4a102160f6c02b809102420f1c0928655042617c428f85730a390486250840907b6015c13a88f107ca04842f881af0a3d048613a827d10e2148413880910caa29240818121071a107418944a180ae22442b988aa88130f6c02b84b509420cac20444a180ae234c2b389248813015c25084090caa17c410985250ace147a25ac8ad0ace224212bc2570ae612d2204c09102160d542048124894329241aa83c7081309d44794121821604840448a4c87b7029c204811f028909661d8825884870e94121426b87ce09aa1e4c3290791020e1d2808285170c8414543ab87b60c021c5c41110f50c7618e8422867314dc2a142ff89fa0bfc27c42138756084a18ac38b0629084e19c809104250bae17584a08ab70cac263863c8a4b24cc15389088a3f237415388ba8a3b24c4153890684270adc10944c786560f1a25ac8f10ace251a20cc8f10ade23aa12bc8f30ab623c207ec05104ad013e02780cf01f9095e12b8100878f040c5248091024e04941c685a48693039c09342bd86920af21ddc29f0b3d0bee25482fa867f07fc05a4327856a01a2186c4d10c290b5624382d486170ba42fc4305885a12bc27c42e78afe19a216ec09102b7056c1c6831285870ba419f85d085530ba41a18304842716ec52481db0caa18ac18841d98686133427d41139492040c08940578af215d42b5805711d905ee1f184b482ef0f1c1f9411385c6024420c40df88221d22034c2e9068617b202bc0570ac215e42b583ad0812047c3b0814511ea224c03488c9066a0f8c1f986551492105406f40698ad615842bc88f500d2037e2088872817f0ba40bc4069821615ac2b0857911ea1be431883ad07fe03ac28c841504fa16e452480db0caa01a446f83bb01ba00b416e8513117a055c0d7833907860f2420b88d5056a0d0c2d4406987fe0d9c0898417063e0cac15a85fd11a9015e2bc856b027e175418588c90af215ac2ba88ed06b621cc28c87b104b6037c2b088f50dee1bec37c8631075a224c20a827d02ee16e42dd80cb030206340ed8101048e092402480230432010403488df01aa00b42d188bd093a015c41282130c3e02fc46a808f05ce0c9a034c3ad0ad615e43d8887304b6037c44984150b72060408080490a3209f40c682490b6e042c2ba88ed06b6158447a86f90c620ffc1b383e10226105c0ec82c3056a06cc45e88d5061a017c1c9851d00d20b5c4128269055205ec0ab821114590c2e2ea856b027e15e4439856111ea15d447687b107c6224c20a8a490caa147c20541d986ce11fc1ad83f70df214cc1ec853d0a7612440ec8301095e0a7421b8371098e149446a830b082d17562ea85610af215ac47a45d58af215d42b5841111d9147e1978323117a23540d983d902f105b6132816c884b147c21242b388aa0aca2d5c25504ba1e5a1bcc03906f1137e26f85d482e30df42d581708637015c004406581b6019205ec0bd018a023c18f8310857b0af418d44b1856e0c84166441b88e20b8c33d43db88aa12c2034c39b0726121c03442d987ee0f6c20d810e840f039c51a812080c70b64137406187ee036c133810500c6018410340df81ce03ac3cc406380c6037c0824671884e19fa2cbc67102490f4e2908285084903061ad80c086ab042c2cb424d8c0213241a583d307aa0c5c1cd845282db05b4290828504990a9e153848a80cf019c1aa45e18bc2180a2f1c2e3012202d42f18598809b01341194689853e0e9c1f383708d0f064c3174683894613ea340c455055519f61d883e7053e0dc429682ca868b0ef41a2438981220b8c1f583ff0216)) (q (ReplayFast.packedGroup 6 0x57c1b68379045626ec4f4802301f2031c06981690b45009e010800b139e00a40cc89f1001a10ec4b182c7004a08d411b89bb13ee009c10d4029801a258c00589cf097227b42218025005227c4228814f132600dc11b82f3137627dc01382de8053002c4e78235001a258c00589cf097227b401284431376264c0bb84b913da009e11b89f706de089411689e90b0e27aa010c4a3038d003625181c70016273c0ce89f10876007c22d845d13ee27b44c98225046a08b4015400b838207244c940078482098a002c05b000e0342000c021001606fc03f81c913e600044b18029001a27c40028441046210a44f584d509d60614297817f13e90016010800b037e01fc0008963039227cc00689f1005227dc002819f045e088c10a89bb13d2135427584f313ea27bc2308027007a0b04162807313da00d412a4027818e199c33485b30afa087c24f823d01ee09a2002c021001606fc03f81c913e627dc4f58449005227c40c281470b9210a426e84d509d6001423089f48043000403f8027006606740cb801f046e12e411a8225045a10e401081c313ee27b4015c9bb13d227ac1b7802b0b0e0ff2010ca1b144a271c50680af00560082019c96f0386258a013c00100fe115c00f822d12d2009c0c5819912d225b44b08463004e05cc11a895b046e08944b88967146e031c10f85ef0852137426a8004804f08d44ad8027097225ac11b822512e2259c223852b00430dbc27f80c70d0a143200fc0330ca1002e000807f12be273c0e189df00162774006c1a10c91002e0e189df001601ec4ed400b8386277c00582c1058a276401a85ea8017070c4ef8429001a2754297801f00160bc44ec803505660dd43c1877b0ae61d7a00fc1c313be021421488f70b5e231c48a8573121900360e189df085213ac4f084610926139400680ad136607744eb81a50cee160c01f400d8852253c4a6800b05e2276401a801f056617ac11881f880171dbc3b287550b5e15cc3b5400180fe002c08281c3037e277c00689dd085213cc4ed80b1059200044ea81bf13ba070c4ef842909d6278423084d5004219a401fc03d0462278a01ec43d0a5211d2010c1bf0386277c4ee842909d62784230849309e6052c01e823113ba278c294843d07e21604111802113a500f62c084610926052c20782310446278c4e9843d0a52008627f850b09561a942b9869e803f115425b861306ee045c24b4001859202c421484d5129e2534010852f031211f4334866d0afe135c02c8001007e00f402080f9136627344dc8151024e276414b84550072184c25b801f06ee125a093c02105e2049a082c00b004201fc4e781c913e610a426a84f109d613cc4f889f513de11040c38461059211e4334855507b90036278842880170c2403f8319001a19bc4f6800b13e2012411a822d046e26ec08289eb13ee0dbc07c852d0f8d003603f831900160c243378049046e003450e8a19046a08b44e08105141e03e42968294801b01fc18c8309046a002c3378049001a272411689bf0a562714163842909e604444e182f111ed002e278819900150a563de80850e5d0036024800d045a041450b80f906ca0bc414a43658e5a02c414aca1f00f713cc214400d852a01ec0a5802100920dbc2b7808505be136411681050f76012c07c800d018e08945044319861219bc0248237046a08b40828319038628943358a1b138e0dbc2b780850f750c66024810513e626ec4fb89eb13da03e4179836f0f750c2611b80e306d1053611a8318815f28942c68a20815302a450b852f144502a62958529142101fe03f81c5015208d401d8033029a06ec4dd89ed12c602bc11b89f706de0da42b7414d80fe07140a682371349053603f81c5015200ec0e389930a0605320e2c1c5132606e44c741c5838a06ec4e740a9838e115c0a78173046e089411680a9133226944cb899309fe053452e852705820db421484d5090e267c21e852d07ea11f20a6c9a5044a265c27f814d08ae08d44c6822d1332266c017836f088e161c16f821b096e0b044d2899b088e26341b78295091e125424c89a3084e0fb41c0839108520c2418b899d06660c841978770861313541b284ef0612267c26084610cb9109e24a89a3091e15bc199899d085213bc4cf852b08c2162a054c1c708ae08d411b814f00fe06ec4fb89bb084e12544fa80a906da0dbc319442788ae12da054c22d00fe06ec4f5822513d2071c11a89bb13ee031c27f814d004e115c21484b7091e02a452e89ed052a111c2c382df05e203544f785a309de109c23089f0815313540b982c1090e27c421e84610a5a0fd423c407f838e279c4ca81bf13a2115c03f8429096e135424a8a05046e281c0548a5d097200ec29382c1090e05cc1b68a01044a08b421e846113f227ec23c84ff0a5a0fd633485810a1902a60df89d1046a26f40138237140e27f41b783f50ade021416f861509a2089406a80c713f101fe4ca81bf13a2115c11a811d085212dc24a8a05046e26540df89d1046a26f40138369140e01fc2938225045a27f44fc89fb06de111c2c3856f010a0b7a03fca07132a06fc4e8823506d213544de800f007600cc4fe896506de15bc04280a901620b7c4da89ff0c2201fc27784cf0612130450041c7838e18aa319c52713d9147e1b7802f0a3d071e31981c70386279a319c9f30376) (ReplayFast.packedGroup 6 0x43c3508297086210cc21a842f085613540be812306be122436e814308120d6430e8a1882fb135408786a10dea11c436e835f0c99043e08781778dda051c37a4169876e197a0a3c5690df9043e37a80b1028e19140a586dd021e0ca4014815f82821aca087c3f1080200541b5801b021e14fa0a7c20f03ed052e14b82990295051e31881470dd5052e1de835d05a9051e37a80b102820fc435981e10dba0ca40a386df0bfe04e401486be828f02c41f881e10dba0ca415b81410d66049c35f812f8a960e4c03a41278216039c2e5412587ca1bf208bc6b900a61c0a082c2e701fb151c1e440d3812214e419680d281f3042c14040bd864202f207bc0e7070d034e0c9869d0b76076c25e827f062a0c4a05ec3eb06ce0a7c1d2849b0c4a18ec17a854106e10036191800c8177014c03240b18dc21c342b6870e815302a412b893c815318fc47a856b11d1026e07380b0807300e408e4065856e0a7c17184b1048a0c4200fc3fb056e0d9c14f81e7071e186c0ed801e806b0f2420a403381460c2a017c289013500ae09f80648053014c1d880e70bae14bc068401f8962012405e400b92aa17044d44007800e00bc0434007810e007c014824d006603e40f08007081e0e0c1c983bf01fa00d4069800b109a0ca4029813900560244068815b052219ca01ac01f006a021a005c01f010e00a407c81e10ada213c0038383077e03f412e840f049a00cc06881390fb9001e00f8087005203e40f0824d00660c7c1b1835701a603dc003840d015215b442780bb01fa0974068800a818f0a1c33040a9803e031c043801f0052093401981e1109a0adc1d9805301520a7414f885906fa032c1bd854b005502a602983b3010e007c014824d00660adc166861b020617a409c802a800f021c00f8029049a00cc1ab80f705c60d8c069831f01f207841ba81ed08060e541d080fd000e219442c884d106e0a7c15b805307120b34015861b0562040c0478678800f007c1ba80f7010e001c2b6825d015103f604387930ada1e5207cc3f1003d02a6054885b053e213a07bc08710a215b442940d3810e1d0c2b6874481a3024419482b701ce060c0eb40a9941e1774155844f0151031e0a087928177050400f40b18766014c2eb40af8122084c2638124815b094c055c21d03ad022614f828a807300e4156408381d2075a03dc3af006f03a407e4007803e00dc003814104d1016e1f3808280a31784149403f827203d201ec09105ba19ca01bc037010d00ee028810b040d00de0178411005100d60e780288067215c2b68854800f0994003402f805e15742b18864800f007c0a08006805f219c2b6886880571f6c2b687dc805300a4431857710c900a62b6857110c1001e00f824f000e0fc4043856d0ac620c43ca88690aee146407483b510c6073c0f086010e8a213c42b805303ae0fec15b832908d216c41b3862110b60b3414e8484800f20bc3c980e9005221640438367075221942ae88670ae2218400f8007049e0fc40e781e10c021d0c426885503ae0fec15b85ad03ce145c2fb402990ca1b44367801f000e0edc04385710aba078c28a886110ce144c0ab8530804f15b4043402187f60ca40298468803f021c010801e804b0a4c05585f0804315cc2b6885c803f217c2bc8864801b0f8c1f9400784ce001a005c54b0fb9001e127800704ca021c2b885730aba15b4430879310ce2174417820f09960a2430788370fb602242dc81810016168427e8859090e0ea4426810100a6073c3a1400b86c60d743a181d71099001e127879510ca0ed404385770af2158c431885f10d20a14144883910621f740758519011200242dc80490302002c42d85a106c60d74003400b811216e40c083ff06ce105c15a81cf025e001e3a281d7109d001600580050386263c00380050386266c0068005038606f44ca845d044a12e40b98237046a070c00f8199031625444cc899f134a26344cb8991048214b407c80c704c5003600281c3001600a2003c0050386002c014800b0042001c0128443000a070c11a8999131a03e411b8225134a265c1b784a1018e12a41864007800e00140e1800b005200344a8819d142208dc5118235044a27140138a0a804300140e1898e800f00140e1800b0042001c014c22d131d008611a898e800f00140e1898d000a070c005898f000a070c11b89a5000a070c4cc836f044a00bc00382c5058e0b042218005038600844a8899d132e065c05d858700e60a9407b84a90941009e1b7802f0886161c15284a90a3d001e002800d038608d411b822d131a26940038998801b00140e1800b131d001e296802f0886001c28885250c2e1294210866d08e90016002802713d9001e017821a800b001c160800b139e117425c8173001a27ac0028963033a007c0c789f113ce279421d84e308c611e43338237044a29d42d989f713d213fc0be4005801a27ac00589cf000a08dc4fb400d801608b44e740058016273c25c8173000e0b0400689e5031606444f389f109c614b423e82350cd219b44dd857d09ae008c07c8004801b002c4e784b902e6001c1608041001a26ec01180f900b61644014822513d100a60638168801b002c11a89ce800f002c4e7800d12c6008401481730332062c0ca89f113ca27ac01389ed046a00ac4fb852d137603e411289e9018e001a015c03b08ba)))) (q (q (q (ReplayFast.packedGroup 6 0x3c2133c52311961fec44a88d707d6099608580f684c71ffc029873884af14641a8418588020ba40d08185092a095c24b416b82d61cba12fc56d0f9d095e1cb85a884ab158c092406d866e129c036408987ce0222128c7ff112e23dc1c488fa836b07fc0da424592120ccc48b423d92122494194878482a31d7c45d8333118d03660a8816f01b108e62d280f283fb112c25681fd0151035e3d5825b10d9005e22581fc8023005c008409581ae025209dc31702760afc1e641fd83ca08e20cfc19f03f908e62168452845f114c17581e484370f5453d41d983b216a41cd85f6833f08bc10d819f11c9086e2bb821a827b04f42bc856d120108de47c88f70ada22c211ac913122215b4462422b8456048e091856d0ac61e1a118c92311a615cc48d422f8af6106210dc56911cd03c607882b0837f06fc10d422b8ec61d842ab875e843f132c05441fd843e07f449b85731281089610e8821043a20942b58822838b07141c8862c8447050c1ac41fd8af207f20afc391072611ac1e6414782be051c0b4856d128907b63ae817583da1dfa032c09100c905be0b78174843f1064471421d8426209c2b9882c837f06fc3c185790ef906fe2b681be84371d843af856b0eb5084e2b685791051059e12987ca808b119c0228166803f0e9400f41338512132c09941c190060704405414d846e0532106c7a90a0e1eba104c209094a129c464420991da12a4462420791720a7c462420388ca059c26f84be83fb15dc2b6893883f315dc3c041f7898a130c2648015086d07c619085e682d715b4398402d805a08e40b541ed8ada1e020f5c5770fa10566144815881430a2426583b9014204ca0cdc22f0462066a0f3c55d0fa507660ec81dd061503963e98253110903660f284e88143039406c80a082b305640f54065874a0c8403241e3899a07120e4c3fb0b69071e13b827b0fcd07161a085a883830a7c3ff419d83fa06720dfc5730ef506de2b887ce834b15c43e941a186820dca0cfc571127504ce211844d073a04ca0cec251052506560298329016d02761a7809c821304242e2403581d6146401a40d381a60d5204dc33b0766014c04881950135066604882b7065217920cbc0291261041613f81d30216039c082419589b60cec15b85fb0c6a18e41258221059e139c05b415782ae10920c8c4ad0a6902d61f88139081d00a619480288003000405a418387ce060a02ec3fb00b9025e198829f05f1018e08580630829024e09b810d012e024c104811c831f0ecc12581810bb20b320c5c60b0c1a0e8c1d487ca82b314ec29e81590c4d055e29d853d02ae189a0c4c5691189061e1cd8422830b0eac214415f91de23b42ab88ea82970b4c2e041478ac6057a093c3d7073102a6054814a824b049446540a98152049c2b0814683070e940f8417f901e15cc40b417d82d205de47888f30ab223aa0b4c15f128615c44a3415f8aba15944a0414b824e23cc32388f0828f155c473413d920e15cc47f413b8736153418b41318ada240a097c56d1025049e05485670ac6157449d41258c3e245a091c7830aba1e1208bc7ff100215b43f5410f917a0a7c46f40f58aae2322079c8c7118615ac46440ef91720ccc3ae40ed838a167a068c5070d11032e1d3838481470cc4051407187d601c2057c329015d02ee327801481470e9c1dd408387d60bea027c3a9009d01c6192831c80df1fc428387f680ab0a2426980a301e5005602a80150dae15b436d406d810a26b202ac0150db100761f8837e802b020c02a806f0af2007403680150a1d01b6036806f003a01541b58299078216fc07780ba80db01bc00e805500e201b41e085bf0ca60d8436986cd0d4e080c065808d0d85032e20380ed08260a241cf406d802a15b438f401588ee0a5c00a829900360ef40a5835d00d902ee2b18720814b04ec07680a480e301bc2bc805480df01c402a801d07e201bc0f08722816309d4085809100a1029614481308107020c02a401d80aa0074041c5d100df15c42bb8728803b0154058801d0036032c08781cf010604bc0528141027a05a432d801500360504037829701a21ab436280bb0652014c073809106ae15d42eb40d184ba15b400a801b028201bc14b86af0e26045c06886c7027217fc4b5829f0e11020e1f882970536020c1ab83008107020c0a081470d6d020e058808301760974091832101e9048e35180d10d8103d609182b7024e158c36440bb856e1c1435686c50642049a041c3b307e202c409c80f50a96103c1ba8395063e0ac404780830e0a1ab405d871081070adc041831105c60492041c25d0c6a06042b186b101061b520a3c5630d7504f635b856d0d7104962b1870a8247158c358410f8e0201542b6870281f709d40858091010a07fc2cb40e381c60bba065c07100aa15e428740718c621c5a02ac0b1052e0054217842b00361bd408786cb02461a840a3815f0dba01c4246832908e6015410689851306188c125858f0cb205dc06586eb024a06ba065c29706ae18741ba83ed027a032c359825f01f5057e0a38123021e1bd40af86ed0c9a0ef42a5415f82fa0a5c00a829900360ef41ae81b700db01b416b41478d7e05f437a810f0d96048c35080b10122057c01dc3b504be00ea091c6f50c621bac0e781470dd9043e08786a102461bb431881cf0dd505f631886ea8247) (ReplayFast.packedGroup 6 0x23cc448804f1176014c03283b30b420dd409c81190fee0fb40e9829d0b72092c25888d3069605da032c03d00b6013c44888f311e2006446388dd11760a7c3d78053014e054401c87f703a616dc2a485fd010d013e1f883bd03c20d142a588eb009e234a02dc03d00b601cc3d9403987e204e4086800f007225aa02dc3f1007a006401a814703c2016c2d08375069604e4032855704cd0196142828080b7006403283f1006a051c0f083b5016a155c47088bf0a0e03440298333053e016c32086430a5e18842c782cd071a075a05ac01900ca0fc401a814703c20ed414080530666002c04280868017237c14f83f103c2006404488d50696002a032c0f5024900f601e8064807f014c33a403d87e200f400c816903c202d409282451212001c02988ad03fe021405580b9110e1664524815d007e206205ac16900321574455855d122a0fc40f089070666014c00381ff010a02ac05c88850b3229240e9803f102d026e1d983e704860a7c0c180cd019e0bdc16682f905a20b9415c82bb0bea138201ec03d00c900060ff854b00020e542a882a10c1209c41494001814e02d42a58139063e0e5415082b1011e07a4000403d876a0fc404d85a106ea04e42b685770ac622bc40d814704ea07841a5803c8137006412a825d07e215b42bb8563000e24d40a381ff010a0784140805306660a7c0c7401982820062027c89111e6034c3fb404d87fe03ac28c8a47082900d62b4855f11e900661118019006a1d7c395876104561d2c026804f0e6a042c1ff8537083e1d4c1d983ef06ae06c42d083930ade0d9c1f485070be6173c130404f816a0d5c026c5690eb900d600c816b000e006401a809b020a0fbc20f80bb0ae215b40f6874f0d561aa43b387390ee60d5c0ae810b04ea14dc1d983ff01ce0adc2d085b70b7215bc0f9847f03020d9c1f4826d04de013c20b8491035a06ac28082e108220c043a3829d04a6086428d83710202142402640bb883e1e0c39d87690ea21dd41da857707fe039c0ae82b703da16e41ab85a10ade0d9c20b84110a321d2204dc0b506ae00640f685710aee1e0a01ac1230033006401a87af04be107c00c80350f460fbc3d683570362168405a83930f1209ec3d3809b0f620ca40ad86910c761ea43d783b1041a0fa41b8829d06020c0c1ec84a303320f3c2a1409b806a00643d987af00e7155c3d84035806a00642bb81a4806b01cc00c841f00620d5c0d880bb049a02d41c9809b01fa00d43e086b50f3e0ca4048810b02b606642cc853b04360f6c25781910f1e07dc240816f02bd00d60d883a1049a15b43e187a1006a10443cc40fd8f7215b43db409b8f1615b43c640738032019603287d50ada1f5a032c56303cd006607e810900ca00640398105050a15a43fb809b11a501ce00c806500e504262a58395021a04e4096806500320a24039c4d500e6290c2ac88f281fb019400c841f148a22ea039c18511e90196032801909aa01cc2bb857102d2041440b809b124501ce00c841f00e501962a58139021a0e54096828900c901ce2bb8571120d01962a58395021a04e4096812b00ca0064102807300a607744b24073883e15c41404019883e09fc07e8073003222e43fa810511a200a4475410589a6071200cc07301fa09fc20f800703fe03e40848019068202b421f8521020902b60738279015900661f7840f0b2a00641c98105820a247c2b68920821304bc40a40f982622412039c0fd04fe107c1ab81b107260684001c5a1049a00ec02980730006234c44585f7082209c4435810904c1000e029802906521bc400140738fde1af419480038176132c001845300e610b410784fc80771fac45d88b3116a22f444480910a0e0fa407c8537007616dc40f84cb0116083c13b41a183620e4c07e827f083e0656126800703fe06540288053020a02c42b6889f01560e2a058c92300122282028c1ff049a02c42b6889711f6042c13a809100a2104412988748163241c47e889904ba02c20cac00703fe06540d0856d0fce02ac20887de834307fc3f480ab08221f820cac7ff0ada2002082c0910652056c0ca40fd84fe051c0d883a10722107c0d0827103c600f40038105051e0a540ff823c807b001c1408053050a0a1c2b181ff102e248c073809106920ca407e803c834306c41d0841f038e001c14881fb034204141478295047b15b449288ad103208f413a8091078e06562cc8194852306c41d08357083e09ec082828f05220a5647987fb0052235a148c56d03fe22b440c823d04ea28ba147c9090ada22fa082c55d0aae1fdc46988bb020a22420e3c357083e001c140828f052206840e3828683430fbc0e284eb0341071e02982850ac6248c0e3832912fd0a461078072851f107c140835704f60a140ff82870ac6248c0e38329145d0a1e40d89470052249a142c8f111aa00a43fc4281917a242c2b1890684ff152c09c810d072a04b4144827e826304c445c427f816a0d5c0a3427b8c5a0e440f142778d06150a055c25301d209cc055418f8172063c2ce425f8ad21ec20c2c8f10abe23b2078c8c700e2234a00cc34107e20062032c3f102720a3c007404783d61f4a018c25f0fa1006e40b8783120e245449180651261006608a818480231cec4068801100a20241d380850111003e086800f003600c2007c10d006200440078019008e)) (q (ReplayFast.packedGroup 6 0xc4453801b01f100461a28813114e0e2448f400b828200640088375003a002c3b088ed04121ec446f88bd11e2021402980970102028a005c00b03f21e0a005c011003a0dd40a08019010a07fc00589310fa6241c029829f0072009a005c0190282005400581ea802b050408280468023006421483f1028204e408c80110ec223b444987b10ff2021419b806d0402042c2068073068a178c46a401180221e0c008813907e2050404281ff002a009e40b88ab0fa6241c00dc0bb02b900561de834507060c7c009c817115603ec4914011827205040f5800b0aee05d2005c25d03fe15dc40a88a904ea01da001c00707e2021c0018403074200d41ba81e1049a050400c800b07d6004400988dd11a622ec3d7875f053e014c042828a802712a400185a7063e0dd41f881e1006a0934009856f0ea61d2c3ab8507053e0192009c4a90006169c18f83f1006a0dd40f0824d02820214009803b002a016c044401580de03243f8401187d60fc41ba81e1049a0504008811f07fe15b4068803f0ade02b43a7401187d60fc420183a1072a169c18f837503c209342b680110ade1ce43b38773053e043415882e304d617e2008c3f108060e841ba8141010a04240e087ff0f16201c131828a800305043db887504a60002005c0870006169c18f8375028200443b087b1010a002a008c0870006169c18f83f1006a0dd40f0824d028200640098011002a006c4834015849a00542b78769017a1dd200ac24d00a202c401480b50f91004e00181090069000e0038027009e046409c8035049a00541f881e10282006425480030b420edc1418515090a0f1418f8503053a004c0ab8271012615b4068803f0e9e01943b940938952024c3a5875700cb14dc1718064812712a41f585fd0c4a154c1e386970672222a001c02707fe013c1f5813907e2078401a824d02820064001831f0126034405c803f11ba234c069c03d112100fe04281ff007e1e7c1c487c0807f00fc2cc8a49020605742f4889e81a31d9c12888ba812715b401d80890126016e2b684a9010a00a41a388cc80770fac3a988890f4614dc02d4003804e0ffc02783eb006a09340a08003007602e62b7874f0ebe02b63b9872f06ce042c29b841d02b900ee00c8035028209341f881e10272013c001803b07060e4c2548085066626b434089a9053e1f1c0ca88dc80771d9c128803a80070fc41c18393004e013c09c81e1006a09340a0856d0076022400180938ade1d2c01e875681131e6c3d3803d0f5100ee3a9803b0f45009e0278139006a093401385a10506121418f8503053a001c1f584a90126154c34b8543011217b2049c4a907d617f417a82e30e6d02262a1856d0a6e1f8a013c14107e2078409c804f022e00d41268089004e1f6a044c0930e721e2c403880b010a098c1d98088812715b439a87f101261fba027c119027200d4126801507e207840a08019000e013c2d083b7029a066c28a848502e20f1418f829d0026055c13880d3015a02c406882b701721cc43a882610b72092c3c183b106361cf410781a70595034e3c687f90e76200440b825d010a0752027c00702720fc40f08035049a050400c804f063e004405680b101a2006c05a856f00521f2200dc7830036014c3e940d18ec20a143d840b5817a17a4048823f016902f61d28367056e1d4402680de815b1da445e805180a21ee2008c78d0e76200440b80530021013e1f881e1006a09340a0801907060e4c1d080ad017a02c4027856f032e1f22027c2b705c603441f3829f01a6013c17a85bd09761894314862f08da108c27e815b049601e40ef827103f61e0c3b0867d052502c646a87c30eea014c05840d3800e128c26584fb084613dc2c989a90386074451540d186660c843ba40bd87e20e0c1c9813903c2050401a8769117a06543dc40ad87e20e0c1c9813903c200d40a0878d0ff2065439d404f853e0f9c0274093810a07c2043c035003203442d38093010e0d8c0698915017a2322043c01d0282021c3aa80ad1161021e07a856d0eda23dc04387bc81eb1dbc08088f881270fc42018395006a169c00c80fd069a005404980f502130fc420183950245024e3838093100903f61f88403072a00d400e8141003203f408487ed02470a2422241098282042409180070ada1db440187bd03fe0cf40558876824700740a087650ffa001c3da810511ed04260a0889b0fca1d343ce8835020b097400040fd91921dbc402889d000e1efc47c833d03fe02ac43c40d18286034401a801901fa02b43aa876d0ada1dba056c141020202b43d288c7005223041268188815b050408080870ada1ef2043c08703fe02b42b688770ae210444884101922a232444e847b0f7d03f600c8139100a03d63f6856d1005034600c83f101a208dc0f080d3846a15a42b888c6810f021c2b6885081a3245446488f903c202f62bb89128177292c01f40b981220f1c2cc80b5810a0cfa04dc00708520824042895702e2052c46d8207135501ce45e80530df61bdc476800708520824042820105fa255c01f821502e2166c2ce817311be152423f824b013501961f5828d05e9016e44488b304ca1faa005c3f103c222f41d980530015013e15b830e807b0b8c05e4035806a00f40e7817c807b00f41154035807a08ac0e781470aee00d201ec141003200f402d88c70f5e) (ReplayFast.packedGroup 6 0x3cc00587af01ba2374018805d05c20274469400b875e102c006832f0015009e000819f07ca004410f841110e2105413e85b71492152432a81af1176009c161802d11a6156c46e40178002004400b880e803306cc1ec809c802f00040cf80111146239413a8537001e006443e841500c629240d48603033a08741078017037e00ac3e58253052606ec076822d1331005e00087150e2e029c0ff807f052601840b3400f802e04dc09a80110002067c28e81bf001e15cc0ff87cb11461c5400c887d04e6094c0558293027a18143038549030200cc486802d031600dc01a821c806700040388055123500660008411033d003e0008017026e06fc28e819f026a004447286f10f5e0f9401988710032003c32c818100f6208c01ac20b02b2132c1078304801f102c0d7832b001d006600888910a6e000447280f3066a12d432b8549011617f40138019053a08e428180e311b900ce000819f043e031a00bc017027e046c08c8115002200040cf851d037e00cc2b9817f03fe228c38a8275021614dc10f8411024e21f420a85b70b76292427681f30116076c2a8860304da0a4c0ce8217049e090410e820f006a24340018231012200ec216803905fe0fa424589288077067c202805f07be041c17085c3027900e629d853d085a13e427e82ff094612bc0c8831f0a86036422f80b7139628a41518a26806b12a40428019039a140c0aa823a806714740cf88e50de21fdc44883e5082221c420a85b71492152432a81af1176009c014c0030241009e472819f01e603c419a808502f20b8404140178236046408a8001028a00442028001033e1474013857302fe1f2c451871507fe057429b82750216087c2db8a4903260844208812703e6180c43e826f033a094c10e8293037606e40148031125200cc1ad84fb09fa125c00b4033800224340a683eb12960f42018c36707d21242014c127033e084438a851d080a0b8404e83df046210b417184fd06b62432013c0010a3a067c008840511ca1bc43fb88910f5e0f9429b810b075e087c1088411024e21c420a827d0b6e29240f9808b0caa09b41f98217063e13ec27e84a3092e112c00b854303ca12dc134850300be08ec1ec864a8043036c22c83d2802b08441fb835b0182031404c82d9023a038404a40118002067c2b6856b002200840158225027e00044468537005e104410887f310da042c13e80eb002a04a404780c10452230c157802711b1005609f8001002a16dc2dc808b0a9e006412c88c300ce22da010c56b0ada0082013c3eb021614dc00083670a0e0064348849b03920b8404e88ce804300044468021005e1fca010c0010f560ed429b86e50dd2042c073841110da035c28c827d082a07d403180ff0b7208640d5854f030206342e282570046010424e85850b46173406a81490195000e265800305d20d0c09d84af03b1007614485df00e9004600081bf0ad615b44468011003a171c3f9401d800215b42b580150a6e14740cf821f082221b413e841500c616dc0458019118600742a183c307d2236415388b7076217540268327119d00761fb81a904fa042c00086e70946070c0de82a9119e02442ea8597116e0c7c27b821b090608ba00cc4a907d6150a00ac5030a0e037446c4011800206fc2b5856d0a3a067c3d58011002a0064461401b81d21464010401980021b9c208820b00ea00cc050815910da145c46788d9095e03a41b3821b06a6008445b40158002223429b83eb0952000437380550142233c46c80710a0e0a32008c56d0ad600043d583b5037e223429b8569033e15143f9814501ce087c208886d01ae09f420a80630b7206b40c0818d0b8a00dc0eb82570092012c11288b702c2080c243820f03462852007c8d3017e22ea005c8d3057a22ea001c4c9030e01a2000c0870002001c25981430c32102401a80030016003c46e88bb0fee234c06988f0801f002c01a80030286169c18f81cf096618642048141001e15c440988a7125a247c01e8902801f011c49889231282241c455881707ce0b8c253829f02ba1a1c17a400b803200d400181430b4e0c7c0b183a10966073c30c84090016082400785690fea223c46888db007a22e2007c8df021e22f446a88ed07ce106a005c0350006050c0e7816307420e542598619081205042b680470aee2054454892f120a248418d8367056e20ac026816d087d000e0a181088003001c001808700160004007875d0ad21d7a007c0870006000400584a907e20504042800f06ea169c00e8403063e0e8400888dd11761bbc37988910f5e23ac04b8053053e032410086290c5e1424282824b00f208842c482d1059a090c05981cb08de0aec06780cd00fa06b411940118b4e0c7c00e8375010a000400584a90ad2236c1a388b8801f021c0018001001600641f88141006a04e408c800f002a0214254842911761ebc475815100a601b417e801112ae134c27a89b109b626ba00ac019077a0d141c1831f002322443fb80f111a6042c0898624801f021425483eb085215a43fa87ad111e042c29b80f711a20d1426980f901de28fc029809b13590006000800b0ae205d2000c00b0032050401a808503fe004400e856d000215c400a400187e2100c1ca801d02820cf400782b1088a00040ee81b5036d00460ff808500160fc40a081390ae215b400880159026))) (q (q (ReplayFast.packedGroup 4 0x10400088a50e3a1c6405380450b9a174c2c284d70356016403182b70a6606cc48e400f8022002c00285c7001d0046008800b000a0a24000819f0af206fc10581330822132c3e688a503fe027c2d5887f076a054c13982930c06181c0f7818104ae00dc0b0814f042500460058005001f00040cf8579037e1044452887f102207fc046400b801600bc00585c70002067c00287610016239c3d886fd0df2015403a80a102b2104426588d507260e6c46f887306560d9c1f0825b01d2010c00d8307009222f44128483041e0b6c27c400b800a00043fc800b033e003c47380570dfa1be40108211002a21cc46485db0a3203ac45e82af11be007c00c88d4801f224c3fc800111ce1ec402b83ad0dfa1be400a8411119221cc20a85b91492060432a85c5001a012406188d48017001400088e70ff21d8402b83ad033e002c3d8800111ce1d8444986fd0df20084439827d082a292432a817b1192000c46a80af0ab622f401688de80171fe444980e70822132c439841504b616e452481810caa089c2e281d7096a209402488bd1192083c1a9848705fe0442002c001000a0434007801d033d001600b85730002067c00888910a6e1fdc08586f50de2005c1f283f9001e009c3af841110e2105413e80630b6e29240d4808b0caa00142a180150a06) (ReplayFast.packedGroup 3 0x3c48a80030052248c03580af120d003e49d87290e4e0f8c19a81af00260bb409e400b801200143c1800b00020014004893b00aa248c19588f103fe22ac3948727033e104405080e5110a24c4139802480171f4c478878303fe0004455881704ea067c03b841101c90026004800f001600142bc80a500021c6c38f8811027e00840cf887f0422005428c80eb121e176c48082af1256007c00c891c8013002c2bc800f0016001400087cd0e321c741da825d005e2294408819f0216039c0ae800904ea104407f85b91492008c43f818d0c061464124819d048e010410c8011009a0d9c1e580d500c6168c0d5849c8023)) (q (ReplayFast.packedGroup 2 0x1400488f1115609d4000893b00061ca4393819f08220844265888502ca29243018655033a20b401587d3075e002c48a83e3001a102c491832f057a04f2005c35b09fa07f427d40038016171c002800911e222ac40b8275000224ec3c1857b1282002c3948727082222140b28a490c0619540ce882d041e) (ReplayFast.packedGroup 0 0x3000202a2001c007000600bc0048005102e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16329 : (runProg 6 (evenMask 217) (s16329,get4 s16329 0) p16329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h87 h90 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5283 u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1217,(R Z7338 u16 16),Z1217,Z1217⟩,(R u109 (R u107 Z2409 107) 109),Z3613⟩,⟨⟨(R u65 Z232 65),(R Z5702 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1594 u23 23),Z2661,Z3843⟩,⟨⟨(R Z590 u16 16),(R Z5809 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z1991 u70 70),(R u49 Z2908 49),(R Z4612 u124 124)⟩,⟨⟨Z1000,Z6863,Z1000,Z1000⟩,Z2205,Z3319,(R Z4899 u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5377 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1279 u26 26),(R Z7388 u16 16),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u49 Z2496 49),Z3656⟩,⟨⟨(R u87 Z343 87),(R (R Z5736 u93 93) u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1754,Z2731,(R Z4012 u96 96)⟩,⟨⟨(R Z746 u16 16),(R Z5848 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2050,(R u107 Z3044 107),Z4708⟩,⟨⟨Z1034,(R (R Z6928 u16 16) u70 70),Z1034,Z1034⟩,Z2242,Z3399,(R (R Z5010 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5467 u86 86) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1362,(R u49 Z2526 49),Z3712⟩,⟨⟨(R Z403 u70 70),(R Z5761 u96 96),(R Z403 u70 70),(R Z403 u70 70)⟩,Z1837,(R Z2810 u23 23),Z4224⟩,⟨⟨(R u78 Z816 78),(R (R Z5869 u124 124) u126 126),(R u78 Z816 78),(R u78 Z816 78)⟩,Z2077,(R u64 Z3169 64),(R Z4809 u86 86)⟩,⟨⟨Z1102,(R Z7181 u16 16),Z1102,Z1102⟩,(R u107 Z2277 107),Z3488,(R Z5039 u124 124)⟩⟩,⟨⟨⟨Z175,(R (R Z5503 u86 86) u124 124),Z175,Z175⟩,(R Z1435 u26 26),(R u49 Z2576 49),Z3767⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5778 u96 96),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,Z1890,(R u64 Z2851 64),(R Z4564 u96 96)⟩,⟨⟨Z936,(R Z6765 u16 16),Z936,Z936⟩,Z2094,(R u64 Z3270 64),(R (R Z4866 u96 96) u126 126)⟩,⟨⟨(R u87 Z1184 87),(R Z7304 u16 16),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u45 Z2330 45),Z3534,(R Z5256 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5296 u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1223 u23 23),(R Z7343 u16 16),(R Z1223 u23 23),(R Z1223 u23 23)⟩,Z2435,Z3617⟩,⟨⟨(R Z269 u14 14),(R (R Z5708 u93 93) u96 96),(R Z269 u14 14),(R Z269 u14 14)⟩,(R u87 Z1618 87),(R Z2675 u124 124),Z3860⟩,⟨⟨Z617,(R Z5815 u124 124),Z617,Z617⟩,Z1996,Z2963,(R Z4644 u126 126)⟩,⟨⟨Z1009,Z6871,Z1009,Z1009⟩,(R u43 Z2218 43),Z3325,(R Z4927 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5410 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 (R u90 Z1340 90) 94),Z7507,(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,(R u113 Z2507 113),Z3674⟩,⟨⟨Z354,(R (R Z5748 u93 93) u126 126),Z354,Z354⟩,Z1769,Z2754,(R Z4037 u124 124)⟩,⟨⟨Z750,(R Z5854 u124 124),Z750,Z750⟩,Z2056,(R u64 Z3063 64),(R (R Z4724 u124 124) u126 126)⟩,⟨⟨Z1042,(R Z7016 u70 70),Z1042,Z1042⟩,(R u43 Z2246 43),Z3417,(R Z5015 u96 96)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5471 u86 86) u96 96) u126 126),Z141,Z141⟩,Z1385,(R u49 Z2531 49),Z3721⟩,⟨⟨(R u65 Z437 65),(R (R Z5766 u96 96) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1856,Z2821,Z4252⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6008,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2082,(R u64 Z3220 64),(R Z4847 u126 126)⟩,⟨⟨Z1114,(R Z7186 u16 16),Z1114,Z1114⟩,(R u45 Z2306 45),Z3496,(R Z5045 u126 126)⟩⟩,⟨⟨⟨Z186,(R (R Z5508 u86 86) u126 126),Z186,Z186⟩,(R (R Z1464 u96 96) u124 124),(R u113 Z2605 113),Z3794⟩,⟨⟨(R u43 Z522 43),(R Z5782 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u109 Z1918 109),Z2869,(R Z4571 u96 96)⟩,⟨⟨Z960,(R Z6769 u16 16),Z960,Z960⟩,(R u109 (R u107 Z2129 107) 109),(R u64 Z3275 64),(R Z4874 u126 126)⟩,⟨⟨(R u87 Z1188 87),(R Z7321 u16 16),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u45 Z2335 45),Z3555,(R (R Z5266 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5305 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1237 87),(R Z7357 u16 16),(R u87 Z1237 87),(R u87 Z1237 87)⟩,Z2483,Z3632⟩,⟨⟨Z309,(R (R (R Z5714 u93 93) u96 96) u124 124),Z309,Z309⟩,(R u64 Z1643 64),(R u49 Z2688 49),Z3873⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5832 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,Z2018,(R Z2972 u26 26),(R Z4684 u124 124)⟩,⟨⟨Z1019,(R (R Z6918 u16 16) u70 70),Z1019,Z1019⟩,(R u107 Z2228 107),Z3351,(R (R Z4956 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5452 u86 86) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u94 (R u90 Z1346 90) 94),(R u113 Z2516 113),Z3680⟩,⟨⟨Z366,(R Z5753 u96 96),Z366,Z366⟩,Z1781,(R (R Z2782 u86 86) u126 126),Z4048⟩,⟨⟨Z775,(R (R Z5860 u124 124) u126 126),Z775,Z775⟩,Z2061,Z3076,(R Z4749 u126 126)⟩,⟨⟨(R Z1064 u23 23),(R Z7031 u70 70),(R Z1064 u23 23),(R Z1064 u23 23)⟩,(R u43 Z2250 43),Z3436,(R (R Z5019 u96 96) u126 126)⟩⟩,⟨⟨⟨Z158,(R (R Z5485 u86 86) u124 124),Z158,Z158⟩,Z1418,(R u113 Z2552 113),Z3741⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z5770 u96 96),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,Z1863,(R u87 Z2831 87),(R (R Z4360 u86 86) u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6715 u16 16) u70 70),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2086,(R Z3260 u128 128),(R (R Z4857 u93 93) u126 126)⟩,⟨⟨(R u87 Z1176 87),(R Z7295 u16 16),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u45 Z2312 45),Z3503,(R Z5052 u126 126)⟩⟩,⟨⟨⟨Z190,(R (R Z5669 u96 96) u124 124),Z190,Z190⟩,Z1572,Z2645,Z3813⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5786 u96 96) u124 124) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1956,Z2879,(R (R Z4578 u96 96) u124 124)⟩,⟨⟨Z986,(R Z6777 u16 16),Z986,Z986⟩,Z2176,(R u64 Z3279 64),Z4884⟩,⟨⟨(R u87 Z1192 87),(R Z7327 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u109 (R u78 Z2359 78) 109),Z3572,(R Z5271 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5311 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1266,(R Z7378 u16 16),Z1266,Z1266⟩,(R u49 Z2490 49),Z3641⟩,⟨⟨(R u87 Z332 87),(R (R Z5723 u93 93) u126 126),(R u87 Z332 87),(R u87 Z332 87)⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2713 113),Z3878⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R Z5837 u126 126),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,Z2046,(R u43 Z3009 43),(R Z4701 u126 126)⟩,⟨⟨Z1028,(R (R Z6922 u16 16) u70 70),Z1028,Z1028⟩,(R u107 Z2233 107),Z3392,(R Z5000 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5462 u86 86) u93 93) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u94 (R u90 Z1352 90) 94),Z2522,Z3688⟩,⟨⟨(R Z379 u16 16),(R Z5757 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u43 Z1792 43),(R (R Z2786 u86 86) u126 126),(R Z4116 u126 126)⟩,⟨⟨(R u78 Z807 78),(R Z5864 u126 126),(R u78 Z807 78),(R u78 Z807 78)⟩,Z2067,(R u45 Z3121 45),(R Z4781 u124 124)⟩,⟨⟨Z1096,(R Z7173 u16 16),Z1096,Z1096⟩,(R u107 Z2270 107),Z3463,(R Z5027 u126 126)⟩⟩,⟨⟨⟨Z164,(R (R Z5496 u86 86) u124 124),Z164,Z164⟩,Z1422,(R u113 Z2556 113),Z3760⟩,⟨⟨(R u90 Z495 90),(R Z5774 u96 96),(R u90 Z495 90),(R u90 Z495 90)⟩,Z1886,Z2844,(R (R Z4544 u93 93) u124 124)⟩,⟨⟨(R Z905 u26 26),Z6742,(R Z905 u26 26),(R Z905 u26 26)⟩,Z2090,(R u64 Z3266 64),(R Z4862 u96 96)⟩,⟨⟨(R u87 Z1180 87),(R Z7300 u16 16),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u109 Z2325 109),Z3519,(R (R Z5212 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5685 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1578,Z2651,Z3823⟩,⟨⟨Z579,(R Z5794 u126 126),Z579,Z579⟩,Z1966,(R Z2888 u128 128),(R (R Z4582 u96 96) u126 126)⟩,⟨⟨Z993,Z6823,Z993,Z993⟩,Z2201,(R u64 Z3283 64),(R Z4892 u126 126)⟩,⟨⟨(R u87 Z1200 87),(R Z7332 u16 16),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u45 (R u43 Z2383 43) 45),Z3582,(R (R Z5275 u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5289 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1218,(R Z7339 u16 16),Z1218,Z1218⟩,(R u109 (R u107 Z2419 107) 109),Z3614⟩,⟨⟨(R u65 Z237 65),(R Z5703 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u87 Z1615 87),Z2666,Z3847⟩,⟨⟨(R Z591 u16 16),(R Z5811 u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1992 u70 70),Z2946,(R Z4616 u126 126)⟩,⟨⟨Z1002,Z6864,Z1002,Z1002⟩,Z2206,Z3320,(R (R Z4901 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5379 u96 96) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z7390 u16 16),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,(R u49 Z2499 49),Z3660⟩,⟨⟨(R u87 Z346 87),(R (R Z5744 u93 93) u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1755,Z2734,Z4020⟩,⟨⟨(R Z747 u16 16),(R (R Z5850 u124 124) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2051,(R Z3047 u124 124),(R Z4712 u124 124)⟩,⟨⟨Z1038,(R (R Z6929 u16 16) u70 70),Z1038,Z1038⟩,(R u43 Z2243 43),Z3412,(R Z5012 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5468 u86 86) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1365,(R u49 Z2528 49),Z3715⟩,⟨⟨Z404,(R Z5763 u96 96),Z404,Z404⟩,Z1844,Z2815,Z4236⟩,⟨⟨(R u78 Z818 78),(R Z5870 u124 124),(R u78 Z818 78),(R u78 Z818 78)⟩,Z2078,(R Z3183 u30 30),(R (R Z4810 u86 86) u124 124)⟩,⟨⟨Z1105,(R Z7182 u16 16),Z1105,Z1105⟩,(R u45 Z2298 45),Z3489,(R Z5040 u126 126)⟩⟩,⟨⟨⟨Z181,(R (R Z5504 u86 86) u126 126),Z181,Z181⟩,(R Z1437 u26 26),(R u49 Z2579 49),Z3769⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z5779 u96 96),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,(R u45 Z1892 45),Z2853,(R Z4568 u96 96)⟩,⟨⟨(R Z957 u23 23),(R Z6766 u16 16),(R Z957 u23 23),(R Z957 u23 23)⟩,Z2095,(R u64 Z3271 64),(R Z4867 u96 96)⟩,⟨⟨(R u87 Z1185 87),(R Z7305 u16 16),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u45 Z2331 45),Z3545,(R (R Z5258 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5300 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1224 u23 23),(R Z7348 u16 16),(R Z1224 u23 23),(R Z1224 u23 23)⟩,(R Z2457 u16 16),Z3618⟩,⟨⟨Z270,(R (R Z5710 u93 93) u96 96),Z270,Z270⟩,Z1630,(R Z2676 u124 124),Z3861⟩,⟨⟨(R u45 Z634 45),(R Z5816 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1997,(R Z2968 u26 26),Z4648⟩,⟨⟨Z1016,Z6872,Z1016,Z1016⟩,(R u43 Z2222 43),Z3326,(R Z4934 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5413 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1342 90),Z7612,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u113 Z2509 113),Z3675⟩,⟨⟨Z356,(R (R (R Z5750 u93 93) u124 124) u126 126),Z356,Z356⟩,Z1778,Z2756,(R Z4039 u124 124)⟩,⟨⟨Z772,(R Z5855 u126 126),Z772,Z772⟩,Z2058,(R u64 Z3065 64),(R Z4741 u96 96)⟩,⟨⟨Z1050,(R Z7018 u70 70),Z1050,Z1050⟩,(R u43 Z2247 43),Z3418,(R Z5016 u96 96)⟩⟩,⟨⟨⟨Z146,(R (R Z5472 u86 86) u96 96),Z146,Z146⟩,Z1394,(R u113 Z2549 113),Z3724⟩,⟨⟨Z459,(R Z5767 u96 96),Z459,Z459⟩,Z1858,(R u87 Z2822 87),(R Z4276 u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6041 u70 70),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2083,Z3237,(R (R Z4849 u93 93) u96 96)⟩,⟨⟨(R Z1119 u30 30),Z7203,(R Z1119 u30 30),(R Z1119 u30 30)⟩,(R u45 Z2307 45),Z3498,(R Z5048 u124 124)⟩⟩,⟨⟨⟨Z187,(R Z5665 u96 96),Z187,Z187⟩,Z1477,Z2626,Z3795⟩,⟨⟨(R u43 Z531 43),(R (R Z5783 u96 96) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u109 Z1924 109),Z2870,(R Z4572 u96 96)⟩,⟨⟨(R Z962 u23 23),(R Z6772 u16 16),(R Z962 u23 23),(R Z962 u23 23)⟩,(R u109 (R u107 Z2139 107) 109),(R u64 Z3276 64),Z4878⟩,⟨⟨(R u87 Z1189 87),(R Z7322 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u45 Z2337 45),Z3557,(R Z5268 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5307 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1246,(R Z7358 u16 16),Z1246,Z1246⟩,(R Z2484 u128 128),Z3633⟩,⟨⟨Z328,(R (R (R Z5715 u93 93) u96 96) u126 126),Z328,Z328⟩,(R (R Z1646 u16 16) u30 30),(R u49 Z2694 49),Z3874⟩,⟨⟨(R u109 Z659 109),(R Z5833 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2020,(R u90 Z2982 90),(R Z4688 u126 126)⟩,⟨⟨Z1022,(R (R Z6919 u16 16) u70 70),Z1022,Z1022⟩,(R u107 Z2229 107),Z3357,(R (R Z4963 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5454 u86 86) u93 93) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u90 Z1349 90),(R u113 Z2518 113),Z3682⟩,⟨⟨Z376,(R Z5754 u96 96),Z376,Z376⟩,Z1782,(R Z2783 u86 86),(R Z4084 u96 96)⟩,⟨⟨Z776,(R Z5861 u124 124),Z776,Z776⟩,Z2062,Z3105,(R Z4769 u86 86)⟩,⟨⟨(R Z1065 u23 23),(R Z7053 u16 16),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u43 Z2251 43),Z3439,(R Z5020 u96 96)⟩⟩,⟨⟨⟨Z159,(R (R Z5486 u86 86) u126 126),Z159,Z159⟩,Z1419,(R u113 Z2553 113),Z3756⟩,⟨⟨(R Z483 u26 26),(R (R Z5771 u96 96) u124 124),(R Z483 u26 26),(R Z483 u26 26)⟩,Z1876,(R u87 Z2833 87),Z4496⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6721 u70 70),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2087,(R Z3261 u128 128),(R Z4859 u96 96)⟩,⟨⟨(R u87 Z1177 87),(R Z7296 u16 16),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u109 Z2315 109),Z3505,(R (R Z5054 u124 124) u126 126)⟩⟩,⟨⟨⟨Z192,(R (R Z5670 u96 96) u126 126),Z192,Z192⟩,Z1573,Z2648,Z3818⟩,⟨⟨(R u107 Z556 107),(R (R Z5787 u96 96) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1962,Z2882,(R (R Z4579 u96 96) u124 124)⟩,⟨⟨Z989,Z6787,Z989,Z989⟩,Z2177,(R u64 Z3280 64),(R Z4886 u124 124)⟩,⟨⟨(R u87 Z1193 87),(R Z7328 u16 16),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u109 Z2360 109),Z3574,(R Z5272 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5312 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1275 u26 26),(R Z7379 u16 16),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u49 Z2491 49),Z3652⟩,⟨⟨(R u87 Z334 87),(R (R Z5729 u93 93) u124 124),(R u87 Z334 87),(R u87 Z334 87)⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2714 113),Z3881⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R Z5844 u124 124),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,Z2047,(R u43 Z3019 43),(R Z4702 u126 126)⟩,⟨⟨Z1030,(R (R Z6925 u16 16) u70 70),Z1030,Z1030⟩,(R u107 Z2238 107),Z3393,(R (R Z5002 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5464 u86 86) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u90 Z1357 90),(R u49 Z2523 49),Z3707⟩,⟨⟨Z398,(R (R Z5758 u96 96) u124 124),Z398,Z398⟩,(R u43 Z1793 43),Z2787,Z4120⟩,⟨⟨Z808,(R (R Z5866 u124 124) u126 126),Z808,Z808⟩,Z2068,(R u109 Z3143 109),(R Z4782 u126 126)⟩,⟨⟨Z1098,(R Z7175 u16 16),Z1098,Z1098⟩,(R u107 Z2272 107),Z3464,Z5030⟩⟩,⟨⟨⟨Z165,(R (R Z5497 u86 86) u126 126),Z165,Z165⟩,Z1423,(R u113 Z2557 113),Z3762⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z5775 u96 96),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,Z1887,(R u64 Z2845 64),(R (R Z4548 u93 93) u126 126)⟩,⟨⟨(R Z907 u26 26),(R Z6748 u16 16),(R Z907 u26 26),(R Z907 u26 26)⟩,Z2091,(R u64 Z3267 64),(R Z4863 u96 96)⟩,⟨⟨(R u87 Z1181 87),(R Z7301 u16 16),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u109 Z2326 109),Z3521,(R (R Z5219 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5690 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1582,Z2652,Z3825⟩,⟨⟨(R Z586 u16 16),(R Z5799 u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1967,(R Z2890 u128 128),(R (R Z4583 u96 96) u126 126)⟩,⟨⟨Z995,Z6833,Z995,Z995⟩,Z2202,(R u64 Z3284 64),(R Z4895 u124 124)⟩,⟨⟨Z1201,(R Z7333 u16 16),Z1201,Z1201⟩,(R u45 (R u43 Z2393 43) 45),Z3585,(R Z5276 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5290 u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1221,(R Z7340 u16 16),Z1221,Z1221⟩,(R u109 (R u107 Z2420 107) 109),Z3615⟩,⟨⟨Z263,(R (R Z5705 u124 124) u126 126),Z263,Z263⟩,(R u87 Z1616 87),Z2667,Z3848⟩,⟨⟨Z612,(R Z5812 u126 126),Z612,Z612⟩,(R Z1993 u70 70),Z2952,(R Z4640 u124 124)⟩,⟨⟨Z1004,Z6869,Z1004,Z1004⟩,(R u43 Z2214 43),Z3322,(R Z4902 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5380 u96 96) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z7393 u16 16),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,(R u49 Z2500 49),Z3671⟩,⟨⟨Z348,(R (R Z5745 u93 93) u126 126),Z348,Z348⟩,Z1756,Z2749,Z4031⟩,⟨⟨(R Z748 u16 16),(R Z5851 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2053,(R u64 Z3053 64),(R Z4716 u126 126)⟩,⟨⟨Z1039,(R (R Z6930 u16 16) u70 70),Z1039,Z1039⟩,(R u43 Z2244 43),Z3413,(R Z5013 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5469 u86 86) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1371,(R u49 Z2529 49),Z3716⟩,⟨⟨(R Z405 u70 70),(R Z5764 u96 96),(R Z405 u70 70),(R Z405 u70 70)⟩,Z1849,Z2818,(R Z4244 u124 124)⟩,⟨⟨(R Z828 u96 96),(R Z5871 u126 126),(R Z828 u96 96),(R Z828 u96 96)⟩,Z2080,Z3211,(R (R Z4811 u86 86) u126 126)⟩,⟨⟨Z1107,(R Z7183 u16 16),Z1107,Z1107⟩,(R u45 Z2299 45),Z3491,Z5042⟩⟩,⟨⟨⟨Z184,(R (R (R Z5506 u86 86) u124 124) u126 126),Z184,Z184⟩,(R u90 Z1441 90),(R u49 Z2588 49),Z3773⟩,⟨⟨(R u90 Z505 90),(R (R Z5780 u96 96) u124 124),(R u90 Z505 90),(R u90 Z505 90)⟩,(R u45 Z1899 45),(R u64 Z2857 64),(R Z4569 u96 96)⟩,⟨⟨(R Z958 u23 23),(R Z6767 u16 16),(R Z958 u23 23),(R Z958 u23 23)⟩,Z2097,(R u64 Z3273 64),Z4868⟩,⟨⟨(R u87 Z1186 87),(R Z7307 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u45 Z2332 45),Z3546,(R Z5260 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5301 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1225 u23 23),(R Z7349 u16 16),(R Z1225 u23 23),(R Z1225 u23 23)⟩,Z2479,Z3619⟩,⟨⟨(R Z272 u14 14),(R (R Z5712 u93 93) u96 96),(R Z272 u14 14),(R Z272 u14 14)⟩,(R u64 Z1632 64),(R Z2678 u124 124),Z3866⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5829 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,Z2002,(R Z2970 u26 26),(R Z4664 u124 124)⟩,⟨⟨Z1017,(R (R Z6901 u16 16) u70 70),Z1017,Z1017⟩,(R u43 Z2223 43),Z3327,(R Z4935 u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5415 u124 124) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 (R u90 Z1344 90) 94),Z7649,(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,(R u113 Z2511 113),Z3677⟩,⟨⟨Z357,(R (R Z5751 u93 93) u124 124),Z357,Z357⟩,Z1779,Z2763,(R Z4040 u124 124)⟩,⟨⟨Z773,(R Z5857 u124 124),Z773,Z773⟩,Z2059,Z3067,Z4743⟩,⟨⟨Z1051,(R Z7023 u70 70),Z1051,Z1051⟩,(R u43 Z2248 43),Z3432,(R Z5017 u96 96)⟩⟩,⟨⟨⟨Z150,(R (R Z5478 u86 86) u124 124),Z150,Z150⟩,Z1411,(R u113 Z2550 113),Z3733⟩,⟨⟨Z463,(R Z5768 u96 96),Z463,Z463⟩,Z1859,(R u87 Z2823 87),Z4296⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6234 u16 16),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2084,Z3255,(R Z4851 u93 93)⟩,⟨⟨(R Z1121 u30 30),(R Z7293 u16 16),(R Z1121 u30 30),(R Z1121 u30 30)⟩,(R u45 Z2310 45),Z3500,(R Z5049 u126 126)⟩⟩,⟨⟨⟨Z188,(R Z5667 u96 96),Z188,Z188⟩,(R Z1489 u30 30),Z2628,Z3799⟩,⟨⟨(R u107 Z545 107),(R (R Z5784 u96 96) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u109 Z1930 109),Z2873,(R Z4576 u96 96)⟩,⟨⟨(R u87 Z967 87),(R Z6774 u16 16),(R u87 Z967 87),(R u87 Z967 87)⟩,Z2155,(R u64 Z3277 64),(R Z4880 u124 124)⟩,⟨⟨(R u87 Z1190 87),(R Z7325 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u109 Z2356 109),Z3559,(R Z5269 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5308 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1253 u86 86) u96 96),(R Z7359 u16 16),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,(R Z2485 u128 128),Z3637⟩,⟨⟨(R u87 Z329 87),(R (R Z5716 u93 93) u96 96),(R u87 Z329 87),(R u87 Z329 87)⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2708 113),Z3875⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R (R Z5835 u124 124) u126 126),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,Z2021,(R u90 Z2992 90),(R Z4698 u124 124)⟩,⟨⟨Z1026,(R (R Z6920 u16 16) u70 70),Z1026,Z1026⟩,(R u107 Z2230 107),Z3373,(R (R Z4964 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5456 u86 86) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u94 (R u90 Z1350 90) 94),(R u113 Z2520 113),Z3683⟩,⟨⟨(R Z377 u16 16),(R Z5755 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1784,(R (R Z2784 u86 86) u126 126),(R Z4110 u124 124)⟩,⟨⟨(R u78 Z804 78),(R Z5862 u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,Z2064,(R u45 Z3108 45),(R Z4774 u96 96)⟩,⟨⟨(R Z1068 u23 23),(R Z7056 u16 16),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u43 Z2252 43),Z3460,Z5021⟩⟩,⟨⟨⟨Z160,(R (R Z5491 u86 86) u124 124),Z160,Z160⟩,Z1420,(R u113 Z2554 113),Z3758⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5772 u96 96) u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,Z1884,Z2840,Z4512⟩,⟨⟨Z883,(R Z6725 u70 70),Z883,Z883⟩,Z2088,(R Z3262 u128 128),(R Z4860 u96 96)⟩,⟨⟨(R u87 Z1178 87),(R Z7297 u16 16),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u109 Z2316 109),Z3506,(R Z5055 u124 124)⟩⟩,⟨⟨⟨Z193,(R Z5677 u124 124),Z193,Z193⟩,Z1575,Z2649,Z3820⟩,⟨⟨(R u107 Z557 107),(R (R Z5788 u96 96) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1964,Z2885,(R (R Z4580 u96 96) u124 124)⟩,⟨⟨Z990,Z6800,Z990,Z990⟩,Z2178,(R u64 Z3281 64),(R Z4887 u126 126)⟩,⟨⟨(R u87 Z1194 87),(R Z7329 u16 16),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u109 (R u78 Z2362 78) 109),Z3575,(R Z5273 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5317 u86 86) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1276 u26 26),(R Z7381 u16 16),(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u49 Z2492 49),Z3653⟩,⟨⟨(R u87 Z336 87),(R (R Z5730 u93 93) u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,Z1731,(R u113 Z2720 113),Z3886⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z5845 u126 126),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,Z2048,(R u107 Z3037 107),(R Z4703 u126 126)⟩,⟨⟨Z1031,(R (R Z6926 u16 16) u70 70),Z1031,Z1031⟩,(R u107 Z2240 107),Z3394,(R Z5004 u93 93)⟩⟩,⟨⟨⟨Z88,(R (R Z5465 u86 86) u96 96),Z88,Z88⟩,Z1360,(R u49 Z2524 49),Z3708⟩,⟨⟨(R Z400 u70 70),(R (R Z5759 u96 96) u126 126),(R Z400 u70 70),(R Z400 u70 70)⟩,(R u107 Z1815 107),Z2795,(R Z4214 u96 96)⟩,⟨⟨Z810,(R Z5867 u124 124),Z810,Z810⟩,Z2069,(R u109 Z3145 109),(R Z4797 u126 126)⟩,⟨⟨Z1099,(R Z7176 u16 16),Z1099,Z1099⟩,(R u107 Z2273 107),Z3465,(R Z5033 u124 124)⟩⟩,⟨⟨⟨Z166,(R (R Z5500 u86 86) u124 124),Z166,Z166⟩,Z1432,(R u113 Z2558 113),Z3763⟩,⟨⟨(R u78 Z498 78),(R (R Z5776 u96 96) u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,Z1888,Z2847,(R Z4556 u96 96)⟩,⟨⟨(R Z908 u26 26),Z6758,(R Z908 u26 26),(R Z908 u26 26)⟩,Z2092,(R u64 Z3268 64),(R Z4864 u96 96)⟩,⟨⟨(R u87 Z1182 87),(R Z7302 u16 16),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u109 Z2327 109),Z3522,(R (R Z5220 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5699 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1584,Z2653,Z3830⟩,⟨⟨(R Z587 u16 16),(R Z5800 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1969,(R Z2891 u128 128),(R (R Z4584 u96 96) u126 126)⟩,⟨⟨Z998,Z6842,Z998,Z998⟩,Z2203,Z3317,(R Z4896 u126 126)⟩,⟨⟨Z1212,(R Z7336 u16 16),Z1212,Z1212⟩,(R u45 (R u43 Z2394 43) 45),Z3591,Z5277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5295 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1222 u23 23),(R Z7341 u16 16),(R Z1222 u23 23),(R Z1222 u23 23)⟩,(R u109 (R u107 Z2421 107) 109),Z3616⟩,⟨⟨(R Z268 u14 14),(R Z5706 u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,Z1617,Z2673,Z3854⟩,⟨⟨Z615,(R (R Z5814 u124 124) u126 126),Z615,Z615⟩,(R Z1995 u70 70),Z2958,(R Z4642 u126 126)⟩,⟨⟨Z1005,Z6870,Z1005,Z1005⟩,(R u43 Z2216 43),Z3324,(R Z4903 u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5409 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 (R u90 Z1339 90) 94),Z7505,(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,(R u49 Z2505 49),Z3672⟩,⟨⟨Z353,(R (R Z5747 u93 93) u124 124),Z353,Z353⟩,Z1768,Z2750,Z4032⟩,⟨⟨(R Z749 u16 16),(R Z5852 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2054,(R u64 Z3057 64),(R (R Z4722 u124 124) u126 126)⟩,⟨⟨Z1041,(R Z6978 u70 70),Z1041,Z1041⟩,(R u43 Z2245 43),Z3415,(R Z5014 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5470 u86 86) u96 96) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1383,(R u49 Z2530 49),Z3719⟩,⟨⟨(R u1 Z414 1),(R (R Z5765 u96 96) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1853,Z2819,(R Z4248 u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5872 u124 124) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2081,(R u64 Z3216 64),(R Z4846 u124 124)⟩,⟨⟨Z1111,(R Z7184 u16 16),Z1111,Z1111⟩,(R u45 Z2301 45),Z3493,(R Z5044 u124 124)⟩⟩,⟨⟨⟨Z185,(R (R Z5507 u86 86) u124 124),Z185,Z185⟩,(R u90 Z1453 90),(R u49 Z2591 49),Z3793⟩,⟨⟨(R u43 Z519 43),(R (R Z5781 u96 96) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u45 Z1905 45),(R u64 Z2858 64),(R Z4570 u96 96)⟩,⟨⟨(R Z959 u23 23),(R Z6768 u16 16),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u45 (R u43 Z2103 43) 45),(R u64 Z3274 64),(R Z4873 u124 124)⟩,⟨⟨(R u87 Z1187 87),(R Z7320 u16 16),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u45 Z2334 45),Z3553,(R (R Z5265 u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5304 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1234 87),(R Z7355 u16 16),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R Z2482 u128 128),Z3620⟩,⟨⟨Z300,(R (R Z5713 u93 93) u96 96),Z300,Z300⟩,(R u64 Z1634 64),Z2681,Z3868⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5830 u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z2017,(R Z2971 u26 26),(R Z4668 u126 126)⟩,⟨⟨Z1018,(R (R Z6917 u16 16) u70 70),Z1018,Z1018⟩,(R u43 Z2225 43),Z3339,(R Z4949 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5451 u86 86) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 (R u90 Z1345 90) 94),Z7661,(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,(R u113 Z2513 113),Z3679⟩,⟨⟨Z365,(R (R Z5752 u93 93) u126 126),Z365,Z365⟩,Z1780,Z2772,(R Z4044 u126 126)⟩,⟨⟨Z774,(R Z5858 u126 126),Z774,Z774⟩,Z2060,(R u64 Z3070 64),(R Z4748 u124 124)⟩,⟨⟨(R Z1063 u23 23),(R Z7027 u70 70),(R Z1063 u23 23),(R Z1063 u23 23)⟩,(R u43 Z2249 43),Z3434,(R (R Z5018 u96 96) u124 124)⟩⟩,⟨⟨⟨Z156,(R (R Z5479 u86 86) u126 126),Z156,Z156⟩,Z1413,(R u113 Z2551 113),Z3735⟩,⟨⟨Z474,(R Z5769 u96 96),Z474,Z474⟩,Z1862,(R u87 Z2828 87),(R (R Z4358 u86 86) u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6236 u16 16),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2085,(R Z3258 u128 128),(R (R Z4856 u93 93) u124 124)⟩,⟨⟨(R u87 Z1175 87),(R Z7294 u16 16),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u45 Z2311 45),Z3501,(R Z5051 u124 124)⟩⟩,⟨⟨⟨Z189,(R Z5668 u96 96),Z189,Z189⟩,(R Z1490 u30 30),Z2634,Z3800⟩,⟨⟨(R u107 Z548 107),(R Z5785 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1943,Z2878,(R (R Z4577 u96 96) u124 124)⟩,⟨⟨(R u87 Z969 87),(R Z6775 u16 16),(R u87 Z969 87),(R u87 Z969 87)⟩,Z2175,(R u64 Z3278 64),(R Z4881 u126 126)⟩,⟨⟨(R u87 Z1191 87),(R Z7326 u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u109 Z2357 109),Z3561,(R Z5270 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5310 u124 124) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,(R Z7360 u16 16),Z1254,Z1254⟩,(R Z2486 u128 128),Z3639⟩,⟨⟨Z331,(R (R Z5722 u93 93) u124 124),Z331,Z331⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2712 113),Z3877⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R Z5836 u124 124),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,Z2043,Z2999,(R Z4700 u124 124)⟩,⟨⟨Z1027,(R (R Z6921 u16 16) u70 70),Z1027,Z1027⟩,(R u107 Z2232 107),Z3375,Z4997⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5461 u86 86) u93 93) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u94 (R u90 Z1351 90) 94),(R u113 Z2521 113),Z3684⟩,⟨⟨(R Z378 u16 16),(R Z5756 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u43 Z1789 43),(R (R Z2785 u86 86) u126 126),(R Z4112 u124 124)⟩,⟨⟨(R u78 Z805 78),(R Z5863 u124 124),(R u78 Z805 78),(R u78 Z805 78)⟩,Z2065,(R u45 Z3115 45),Z4777⟩,⟨⟨(R (R Z1093 u86 86) u93 93),Z7152,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,(R u107 Z2269 107),Z3462,(R Z5026 u124 124)⟩⟩,⟨⟨⟨Z161,(R (R Z5492 u86 86) u126 126),Z161,Z161⟩,Z1421,(R u113 Z2555 113),Z3759⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5773 u96 96),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,Z1885,(R u64 Z2842 64),(R (R Z4516 u93 93) u96 96)⟩,⟨⟨(R Z904 u26 26),(R Z6727 u70 70),(R Z904 u26 26),(R Z904 u26 26)⟩,Z2089,(R u64 Z3265 64),(R Z4861 u96 96)⟩,⟨⟨(R u87 Z1179 87),(R Z7299 u16 16),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u109 Z2323 109),Z3517,(R Z5056 u126 126)⟩⟩,⟨⟨⟨Z194,(R Z5684 u124 124),Z194,Z194⟩,Z1576,Z2650,Z3821⟩,⟨⟨Z565,(R Z5793 u124 124),Z565,Z565⟩,Z1965,(R Z2887 u128 128),(R (R Z4581 u96 96) u126 126)⟩,⟨⟨Z991,Z6812,Z991,Z991⟩,Z2199,(R u64 Z3282 64),(R Z4891 u124 124)⟩,⟨⟨(R u87 Z1196 87),(R Z7330 u16 16),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u109 (R u78 Z2364 78) 109),Z3581,(R (R Z5274 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5373 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1278 u26 26),(R Z7386 u16 16),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u49 Z2495 49),Z3654⟩,⟨⟨(R u87 Z340 87),(R (R Z5735 u93 93) u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,Z1742,(R u113 Z2725 113),(R Z4011 u96 96)⟩,⟨⟨Z724,(R Z5847 u124 124),Z724,Z724⟩,Z2049,(R u107 Z3042 107),(R Z4704 u126 126)⟩,⟨⟨Z1032,(R (R Z6927 u16 16) u70 70),Z1032,Z1032⟩,(R u107 Z2241 107),Z3395,(R (R Z5009 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5466 u86 86) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1361,(R u49 Z2525 49),Z3710⟩,⟨⟨(R Z402 u70 70),(R Z5760 u96 96),(R Z402 u70 70),(R Z402 u70 70)⟩,(R u107 Z1827 107),(R Z2809 u23 23),(R Z4216 u96 96)⟩,⟨⟨(R u78 Z814 78),(R Z5868 u126 126),(R u78 Z814 78),(R u78 Z814 78)⟩,Z2076,(R (R Z3153 u93 93) u126 126),(R (R Z4803 u86 86) u96 96)⟩,⟨⟨Z1101,(R Z7178 u16 16),Z1101,Z1101⟩,(R u107 Z2275 107),Z3467,(R Z5034 u126 126)⟩⟩,⟨⟨⟨Z167,(R (R Z5501 u86 86) u126 126),Z167,Z167⟩,Z1433,Z2575,Z3765⟩,⟨⟨(R u90 Z499 90),(R (R Z5777 u96 96) u126 126),(R u90 Z499 90),(R u90 Z499 90)⟩,Z1889,(R u64 Z2849 64),(R Z4560 u96 96)⟩,⟨⟨(R Z932 u86 86),(R Z6764 u16 16),(R Z932 u86 86),(R Z932 u86 86)⟩,Z2093,(R u64 Z3269 64),(R (R Z4865 u96 96) u124 124)⟩,⟨⟨(R u87 Z1183 87),(R Z7303 u16 16),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u109 Z2328 109),Z3528,(R Z5255 u124 124)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5700 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1588,Z2654,Z3842⟩,⟨⟨(R Z588 u16 16),(R Z5808 u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1981,(R u49 Z2902 49),(R Z4588 u96 96)⟩,⟨⟨Z999,Z6857,Z999,Z999⟩,Z2204,Z3318,(R Z4898 u124 124)⟩,⟨⟨Z1215,(R Z7337 u16 16),Z1215,Z1215⟩,(R u45 (R u43 Z2395 43) 45),Z3606,(R Z5282 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16329 ok16329)
