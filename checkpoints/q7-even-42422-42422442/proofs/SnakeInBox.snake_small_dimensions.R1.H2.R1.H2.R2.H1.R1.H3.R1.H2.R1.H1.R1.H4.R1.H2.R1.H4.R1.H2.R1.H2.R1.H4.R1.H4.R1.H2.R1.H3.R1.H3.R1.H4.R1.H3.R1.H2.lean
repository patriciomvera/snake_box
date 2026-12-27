import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s19560 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855392014166615818286) (lf 57349) (lf 57349)) (node (lf 138001528610987) (lf 846758097832951828) (lf 138001528610987) (lf 138001528610987)) (lf 15101305037) (lf 3244301)) (node (node (lf 87420906365067) (lf 14160068616) (lf 87420906365067) (lf 87420906365067)) (node (lf 6912811079) (lf 1071971067906097188) (lf 6912811079) (lf 6912811079)) (lf 7449960491) (lf 3424599)) (node (node (lf 4093878293) (lf 1062965522482430002) (lf 4093878293) (lf 4093878293)) (node (lf 8781650092566125297806) (lf 1153051255569743976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 70926084186193) (lf 14228676692)) (node (node (lf 129754989961386) (lf 104457765683212) (lf 129754989961386) (lf 129754989961386)) (lf 680007) (lf 114852675792889672121417788) (lf 1008893184392282140))) (node (node (node (lf 4630585349) (lf 14227767350) (lf 4630585349) (lf 4630585349)) (node (lf 68723570810909) (lf 7010609506107596963860) (lf 68723570810909) (lf 68723570810909)) (lf 141302345474257) (lf 3260709)) (node (node (lf 1140973577) (lf 122608163454988) (lf 1140973577) (lf 1140973577)) (node (lf 119311039013061) (lf 1153024867290284070) (lf 119311039013061) (lf 119311039013061)) (lf 110016382146554406048989228) (lf 3342697)) (node (node (lf 6509813789) (lf 1153037516237963332) (lf 6509813789) (lf 6509813789)) (lf 53331750395921) (lf 16846315699) (lf 927820693310242832)) (node (node (lf 131404458746027) (lf 1098971775351734284) (lf 131404458746027) (lf 131404458746027)) (lf 2023575) (lf 2089087) (lf 15033171996))) (node (node (node (lf 79791760533807327459983364) (lf 123158724870216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015911243935) (lf 9003083046053221351444) (lf 105015911243935) (lf 105015911243935)) (lf 1990891) (lf 3506487)) (node (node (lf 29139004497941) (lf 116008409694228) (lf 29139004497941) (lf 29139004497941)) (node (lf 44535388872717) (lf 846774593460338738) (lf 44535388872717) (lf 44535388872717)) (lf 9298240007368015970476) (lf 3391869)) (node (node (lf 10773348927598900822020) (lf 129749620129800) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 132506252353741) (lf 2023655) (lf 131951059927056)) (node (node (lf 102266595197074) (lf 129749620686860) (lf 102266595197074) (lf 102266595197074)) (lf 1007709) (lf 2105473) (lf 10603626526))) (node (node (node (lf 42333143965709) (lf 131955623329876) (lf 42333143965709) (lf 42333143965709)) (node (lf 97926681115941660810297348) (lf 936846584397053988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676933) (lf 3391821)) (node (node (lf 10671546503) (lf 116012436029478) (lf 10671546503) (lf 10671546503)) (node (lf 1062963875027697860) (lf 936852083566051388) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 140203773452495) (lf 10939924496)) (node (node (lf 8633913991695749628042) (lf 1099008059235991560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1990867) (lf 8255332411) (lf 11677319192)) (node (node (lf 11363716799950764670996) (lf 8781496933888400261134) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 2056395) (lf 17248952545) (lf 116559775957036)))) (node (node (node (node (lf 1335429) (lf 13422362676) (lf 1335429) (lf 1335429)) (node (lf 9224227824150620029082) (lf 1071938082556919828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16980353229) (lf 3293455)) (node (node (lf 113810124972175) (lf 122608163454984) (lf 113810124972175) (lf 113810124972175)) (node (lf 13490512007) (lf 140746079141924) (lf 13490512007) (lf 13490512007)) (lf 15906726059) (lf 3440987)) (node (node (lf 4228112399) (lf 1004410481660166204) (lf 4228112399) (lf 4228112399)) (lf 44535523156041) (lf 16175194349) (lf 15033983072)) (node (node (lf 61026049810471) (lf 129749620129804) (lf 61026049810471) (lf 61026049810471)) (lf 103367511432038938879508502) (lf 141304224719085) (lf 1080958476085461020))) (node (node (node (lf 2483200005) (lf 17046683702) (lf 2483200005) (lf 2483200005)) (node (lf 16912982202) (lf 8707709960891962720276) (lf 16912982202) (lf 16912982202)) (lf 1153045214564942040) (lf 3211559)) (node (node (lf 5435957261) (lf 14160822284) (lf 5435957261) (lf 5435957261)) (node (lf 118760746303684) (lf 7231970447087142141994) (lf 118760746303684) (lf 118760746303684)) (lf 139104127639725) (lf 3342703)) (node (node (lf 1946361873) (lf 140751649374312) (lf 1946361873) (lf 1946361873)) (lf 62127843385361) (lf 13724936101522781798452) (lf 1143993478645252112)) (node (node (lf 11745468561) (lf 855787287454646284) (lf 11745468561) (lf 11745468561)) (lf 5973385289) (lf 115457138711704186634616894) (lf 1080973869248479260))) (node (node (node (lf 1138699) (lf 113263388508236) (lf 1138699) (lf 1138699)) (node (lf 105015844126878) (lf 129749620146212) (lf 105015844126878) (lf 105015844126878)) (lf 1990819) (lf 3522875)) (node (node (lf 10000416900) (lf 116011093688356) (lf 10000416900) (lf 10000416900)) (node (lf 100344237589254090412032012) (lf 9445579740334361378866) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69826572574799) (lf 3506557)) (node (node (lf 10847144907794593103878) (lf 1071950177184858120) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 123709085524113) (lf 2023669) (lf 7600959357463881646096)) (node (node (lf 1089973376418857106) (lf 1153051255569743884) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 614427) (lf 70926889525345) (lf 112160789856286))) (node (node (node (lf 80999653353768227677749252) (lf 138553498501216) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 112713432342661) (lf 1153019369732063268) (lf 112713432342661) (lf 112713432342661)) (lf 7047274535) (lf 3359055)) (node (node (lf 1269787) (lf 950362886877184042) (lf 1269787) (lf 1269787)) (node (lf 1695823) (lf 1062952873401057340) (lf 1695823) (lf 1695823)) (lf 8855513644349823500462) (lf 1335320)) (node (node (lf 59926403964965) (lf 78067741605900) (lf 59926403964965) (lf 59926403964965)) (lf 102762974726248130400632900) (lf 16980599019) (lf 12482723864)) (node (node (lf 1531963) (lf 9445615749340171108366) (lf 1531963) (lf 1531963)) (lf 1810525) (lf 3252619) (lf 139649520484396)))) (node (node (node (node (lf 1204363) (lf 15033172020) (lf 1204363) (lf 1204363)) (node (lf 1548349) (lf 8707628896098669903892) (lf 1548349) (lf 1548349)) (lf 778271) (lf 3522841)) (node (node (lf 6420178585566483398790) (lf 129756532932616) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 40136939708425) (lf 1153052355081388068) (lf 40136939708425) (lf 40136939708425)) (lf 16846250155) (lf 3408225)) (node (node (lf 105014031999119) (lf 1062972120223285308) (lf 105014031999119) (lf 105014031999119)) (lf 53331750412361) (lf 141303419347153) (lf 79166716444688)) (node (node (lf 61026049777679) (lf 103358119854092) (lf 61026049777679) (lf 61026049777679)) (lf 2023641) (lf 141304224522429) (lf 1144009971319816220))) (node (node (node (lf 1006706695) (lf 116560715481146) (lf 1006706695) (lf 1006706695)) (node (lf 34638576148511) (lf 9445588731040941719572) (lf 34638576148511) (lf 34638576148511)) (lf 1892581) (lf 3162411)) (node (node (lf 82814444134824463330082835) (lf 140751649374220) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 5302231115) (lf 8781496949281563050026) (lf 5302231115) (lf 5302231115)) (lf 139104396091565) (lf 3482023)) (node (node (lf 303139) (lf 107756703023112) (lf 303139) (lf 303139)) (lf 114912858316945) (lf 16980549861) (lf 9664102416)) (node (node (lf 1974445) (lf 1062952873400696844) (lf 1974445) (lf 1974445)) (lf 5973286937) (lf 141304358985919) (lf 1008919572671741980))) (node (node (node (lf 10403045515) (lf 138552156323916) (lf 10403045515) (lf 10403045515)) (node (lf 565315) (lf 936842186350477348) (lf 565315) (lf 565315)) (lf 7315726437) (lf 3227973)) (node (node (lf 116558232961156) (lf 14160822308) (lf 116558232961156) (lf 116558232961156)) (node (lf 114912724082885) (lf 7231979464182001549372) (lf 114912724082885) (lf 114912724082885)) (lf 110621361578709332567834670) (lf 3408255)) (node (node (lf 90068884532266470469812234) (lf 103361072824328) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 8855378520966094717072) (lf 2007257) (lf 8855364976076177129488)) (node (node (lf 29140480991253) (lf 1062927584633061390) (lf 29140480991253) (lf 29140480991253)) (lf 1810635) (lf 141304359002353) (lf 131951999451166))) (node (node (node (lf 81000834017453136398098436) (lf 139654889193596) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 117111747289221) (lf 103361072824356) (lf 117111747289221) (lf 117111747289221)) (lf 16040911047) (lf 3490127)) (node (node (lf 10671579275) (lf 116009886089258) (lf 10671579275) (lf 10671579275)) (node (lf 100949364644900102929465358) (lf 9445795918614033694780) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856946281) (lf 1597468)) (node (node (lf 33538124849165) (lf 1152999578522468364) (lf 33538124849165) (lf 33538124849165)) (lf 134705007206597) (lf 17114816699) (lf 14227767320)) (node (node (lf 94905178124558541550600218) (lf 801722100888141844) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6510321693) (lf 3547567) (lf 109962840309806)))) (node (node (node (node (lf 7158066364012550996100) (lf 12482723894) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33539064438813) (lf 7674647256766074994708) (lf 33539064438813) (lf 33539064438813)) (lf 1826975) (lf 3490079)) (node (node (lf 1187857) (lf 14160265228) (lf 1187857) (lf 1187857)) (node (lf 57729796874249) (lf 936852081955274790) (lf 57729796874249) (lf 57729796874249)) (lf 68727060930637) (lf 3309923)) (node (node (lf 999903581552427150) (lf 1153044112770859068) (lf 999903581552427150) (lf 999903581552427150)) (lf 62127843434513) (lf 1153054011731837136) (lf 783705503086903312)) (node (node (lf 16040452267) (lf 936842186350477324) (lf 16040452267) (lf 16040452267)) (lf 1728663) (lf 9445872513900345000124) (lf 13422362652))) (node (node (node (lf 13355835527) (lf 139650460008506) (lf 13355835527) (lf 13355835527)) (node (lf 34638307647519) (lf 9002947938064399990804) (lf 34638307647519) (lf 34638307647519)) (lf 1876131) (lf 3522869)) (node (node (lf 12013723795) (lf 116008409153556) (lf 12013723795) (lf 12013723795)) (node (lf 15772278987) (lf 9003074050948594499626) (lf 15772278987) (lf 15772278987)) (lf 139104127393965) (lf 3449251)) (node (node (lf 1466531) (lf 846758097832804360) (lf 1466531) (lf 1466531)) (lf 123709085573265) (lf 1135041812513980628) (lf 112159850332176)) (node (node (lf 1466419) (lf 1062953972912341004) (lf 1466419) (lf 1466419)) (lf 15101272265) (lf 9445881521099733975230) (lf 1135039055815114780))) (node (node (node (lf 13624500363) (lf 131955220676686) (lf 13624500363) (lf 13624500363)) (node (lf 1613893) (lf 1098971775351734308) (lf 1613893) (lf 1613893)) (lf 7315693605) (lf 3408201)) (node (node (lf 2080563219) (lf 134155384815652) (lf 2080563219) (lf 2080563219)) (node (lf 130306155323589) (lf 882808888037507132) (lf 130306155323589) (lf 130306155323589)) (lf 140203907735727) (lf 3178881)) (node (node (lf 6862972516324592599178) (lf 1062963868517138440) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 696403) (lf 8523849851) (lf 109955994845208)) (node (node (lf 64325524299813) (lf 7231970431693979353102) (lf 64325524299813) (lf 64325524299813)) (lf 1826971) (lf 141304358904033) (lf 11543167020))) (node (node (node (lf 43433863553039) (lf 8855365009061525962828) (lf 43433863553039) (lf 43433863553039)) (node (lf 8412670170696942895236) (lf 1153024867290284068) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13282160193960349040712) (lf 3473749)) (node (node (lf 837756402512576650) (lf 1153037514493132842) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 131405666967695) (lf 9445795923012080205892) (lf 131405666967695) (lf 131405666967695)) (lf 62129856913489) (lf 12483584058)) (node (node (lf 11068532865973856010252) (lf 1062930883167813644) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 8117540287063797563540) (lf 70926889558125) (lf 17046683672)) (node (node (lf 103916399648939) (lf 81370840072212) (lf 103916399648939) (lf 103916399648939)) (lf 8389369933) (lf 3293449) (lf 131953073193006))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371900848231422787630) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816351084699) (lf 936830091722539028) (lf 102816351084699) (lf 102816351084699)) (lf 16980386013) (lf 3293453)) (node (node (lf 87420906365063) (lf 14160265224) (lf 87420906365063) (lf 87420906365063)) (node (lf 4899528711) (lf 1098992666072973348) (lf 4899528711) (lf 4899528711)) (lf 16040960235) (lf 3490135)) (node (node (lf 4093878285) (lf 1062972119552196658) (lf 4093878285) (lf 4093878285)) (node (lf 8781650092566125265038) (lf 1153052355081388136) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 70926084153425) (lf 15033172003)) (node (node (lf 1433647) (lf 107756703219724) (lf 1433647) (lf 1433647)) (lf 974931) (lf 114852675792886373586534460) (lf 11543085084))) (node (node (node (lf 1409392645) (lf 15033172022) (lf 1409392645) (lf 1409392645)) (node (lf 68723570745373) (lf 7231970434992514236436) (lf 68723570745373) (lf 68723570745373)) (lf 141302345441489) (lf 3309861)) (node (node (lf 44531361898505) (lf 116011630624780) (lf 44531361898505) (lf 44531361898505)) (node (lf 972891882211819716) (lf 6936777505910978658346) (lf 972891882211819716) (lf 972891882211819716)) (lf 110016824868412175078228012) (lf 3244397)) (node (node (lf 2080579601) (lf 116012436226128) (lf 2080579601) (lf 2080579601)) (lf 62127843418129) (lf 9224480056519836713138) (lf 1008885487810871312)) (node (node (lf 131403384971407) (lf 1153014971685486604) (lf 131403384971407) (lf 131403384971407)) (lf 9076798002143725928598) (lf 70927023792239) (lf 16107044892))) (node (node (node (lf 9740205138888510980100) (lf 131954818023496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 140200551866543) (lf 9445804903823055896596) (lf 140200551866543) (lf 140200551866543)) (lf 1925315) (lf 3359035)) (node (node (lf 46731190542357) (lf 1062965520469164052) (lf 46731190542357) (lf 46731190542357)) (node (lf 59928820162573) (lf 8707709977384637136946) (lf 59928820162573) (lf 59928820162573)) (lf 9298226494919463764140) (lf 3416479)) (node (node (lf 88255274414894044026257412) (lf 130849265975304) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 123709085556881) (lf 17114783987) (lf 138548129792016)) (node (node (lf 133053390676130) (lf 140746079141900) (lf 133053390676130) (lf 133053390676130)) (lf 680011) (lf 70927023841393) (lf 10603642910))) (node (node (node (lf 42334217707533) (lf 138552693194836) (lf 42334217707533) (lf 42334217707533)) (node (lf 97926681115943859833552900) (lf 97863514603556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443547845) (lf 3440973)) (node (node (lf 86871553228934) (lf 14160822310) (lf 86871553228934) (lf 86871553228934)) (node (lf 1062970472298815690) (lf 8707800054874742849596) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 140203773452463) (lf 9664225296)) (node (node (lf 1417261) (lf 1153051255569743880) (lf 1417261) (lf 1417261)) (lf 1728659) (lf 8255266875) (lf 426008)) (node (node (lf 65425170161703) (lf 9445579720543152078862) (lf 65425170161703) (lf 65425170161703)) (lf 1663131) (lf 1157564759124345056) (lf 123156845821996)))) (node (node (node (node (lf 1597573) (lf 13690830900) (lf 1597573) (lf 1597573)) (node (lf 9224227824150619963546) (lf 1153002877057548308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 794719) (lf 3358995)) (node (node (lf 113811198713999) (lf 116011630624776) (lf 113811198713999) (lf 113811198713999)) (node (lf 15503843527) (lf 1071986461069115428) (lf 15503843527) (lf 15503843527)) (lf 16846282987) (lf 3490139)) (node (node (lf 86441664369572064459407374) (lf 116011094048828) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 53331750412365) (lf 141303419363537) (lf 16107724912)) (node (node (lf 61026049810447) (lf 130849265975308) (lf 61026049810447) (lf 61026049810447)) (lf 1777875) (lf 141304224719037) (lf 11677319196))) (node (node (node (lf 4630814725) (lf 109963645616186) (lf 4630814725) (lf 4630814725)) (node (lf 16912982188) (lf 8781496937186935144468) (lf 16912982188) (lf 16912982188)) (lf 1153045214564942032) (lf 3227943)) (node (node (lf 5435957257) (lf 129756532932620) (lf 5435957257) (lf 5435957257)) (node (lf 118761216090310) (lf 7674692304856976687146) (lf 118761216090310) (lf 118761216090310)) (lf 130307900154029) (lf 3375473)) (node (node (lf 6509797401) (lf 1099008065611399276) (lf 6509797401) (lf 6509797401)) (lf 62128917192721) (lf 16980549875) (lf 86871082516496)) (node (node (lf 1433745) (lf 882808885621522444) (lf 1433745) (lf 1433745)) (lf 5973385241) (lf 115457138711704186097745982) (lf 1008918473160097820))) (node (node (node (lf 1006739467) (lf 116561923440716) (lf 1006739467) (lf 1006739467)) (node (lf 139650796044462) (lf 801734195516096548) (lf 139650796044462) (lf 139650796044462)) (lf 1597603) (lf 3350935)) (node (node (lf 116558232961156) (lf 122608163455012) (lf 116558232961156) (lf 116558232961156)) (node (lf 100344827885064449117683724) (lf 9002947954557074407474) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 69826572574767) (lf 3539325)) (node (node (lf 32438747488267) (lf 846774590507466760) (lf 32438747488267) (lf 32438747488267)) (lf 132505178546321) (lf 2105591) (lf 8855337954478412857360)) (node (node (lf 33538661834789) (lf 6936642382528994508814) (lf 33538661834789) (lf 33538661834789)) (lf 1007643) (lf 1729453183866896480) (lf 113260301500446))) (node (node (node (lf 81000833945388945089052676) (lf 139653010145376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125908377215173) (lf 855787287454646308) (lf 125908377215173) (lf 125908377215173)) (lf 7449927719) (lf 3408207)) (node (node (lf 2080612379) (lf 1004406082405629994) (lf 2080612379) (lf 2080612379)) (node (lf 61028331806735) (lf 1071960072790016060) (lf 61028331806735) (lf 61028331806735)) (lf 9372026984762365821102) (lf 548888)) (node (node (lf 33538124898317) (lf 765690004797243404) (lf 33538124898317) (lf 33538124898317)) (lf 102762089264516544363790356) (lf 16980598971) (lf 13422362648)) (node (node (lf 94902964506261946789871642) (lf 1071934784022577166) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 6510321749) (lf 3293443) (lf 11677368366)))) (node (node (node (node (lf 1597579) (lf 16107044916) (lf 1597579) (lf 1597579)) (node (lf 33539064504365) (lf 9445498659048394145812) (lf 33539064504365) (lf 33539064504365)) (lf 1843423) (lf 3490077)) (node (node (lf 7600842263877932630150) (lf 130856044576776) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 57729796874309) (lf 1153055653616320548) (lf 57729796874309) (lf 57729796874309)) (lf 15772246187) (lf 3473761)) (node (node (lf 999886538786652302) (lf 1071979319478042684) (lf 999886538786652302) (lf 999886538786652302)) (lf 62127843434569) (lf 17248952557) (lf 79168327057424)) (node (node (lf 61027123585039) (lf 801734195516096524) (lf 61027123585039) (lf 61027123585039)) (lf 1777815) (lf 139104664527037) (lf 426012))) (node (node (node (lf 2617319431) (lf 123157785346106) (lf 2617319431) (lf 2617319431)) (node (lf 69823216705591) (lf 7674728321559367811092) (lf 69823216705591) (lf 69823216705591)) (lf 1925349) (lf 3195179)) (node (node (lf 10134659219) (lf 140752454680588) (lf 10134659219) (lf 10134659219)) (node (lf 13893214411) (lf 9002857878166480322602) (lf 13893214411) (lf 13893214411)) (lf 139104127590605) (lf 3506545)) (node (node (lf 319523) (lf 130849265778696) (lf 319523) (lf 319523)) (lf 123709085573321) (lf 16980549845) (lf 9664118800)) (node (node (lf 16174653585) (lf 1071960072789655564) (lf 16174653585) (lf 16174653585)) (lf 15101272277) (lf 141304358887615) (lf 1144027563506122780))) (node (node (node (lf 11476787339) (lf 139651667968076) (lf 11476787339) (lf 11476787339)) (node (lf 1614019) (lf 93465468026916) (lf 1614019) (lf 1614019)) (lf 7047258181) (lf 3293509)) (node (node (lf 14228299908) (lf 129756532932644) (lf 14228299908) (lf 14228299908)) (node (lf 130306155323595) (lf 8707718990081450033212) (lf 130306155323595) (lf 130306155323595)) (lf 140203907735787) (lf 3441023)) (node (node (lf 90068884532267569981440010) (lf 1062952873400696840) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 8855446076609906966672) (lf 2105561) (lf 8855446040869469945872)) (node (node (lf 64324987412517) (lf 846754799298068494) (lf 64324987412517) (lf 64324987412517)) (lf 2056413) (lf 141304359002337) (lf 138549069316126))) (node (node (node (lf 1171471) (lf 7600977402648716738632) (lf 1171471) (lf 1171471)) (node (lf 8412670172896167502018) (lf 1062952873400696868) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 135255904018630) (lf 3375445)) (node (node (lf 12550660251) (lf 1062965521945559082) (lf 12550660251) (lf 12550660251)) (node (lf 100949364644900102929432590) (lf 9445804925813288452156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 70926084202605) (lf 10940039198)) (node (node (lf 59927477723173) (lf 765693303332175884) (lf 59927477723173) (lf 59927477723173)) (lf 134705007206549) (lf 16846315707) (lf 15033171992)) (node (node (lf 105016045559987) (lf 846758097832935444) (lf 105016045559987) (lf 105016045559987)) (lf 6241820749) (lf 3178761) (lf 112161863598126)))) (node (node (node (node (lf 1089541) (lf 13422362678) (lf 1089541) (lf 1089541)) (node (lf 68723570860061) (lf 8707664924895688933396) (lf 68723570860061) (lf 68723570860061)) (lf 1843297) (lf 3178789)) (node (node (lf 9346855575561) (lf 14965571596) (lf 9346855575561) (lf 9346855575561)) (node (lf 99135754527527676485877828) (lf 103361072824358) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 68727060930605) (lf 3178857)) (node (node (lf 8191210140077751713934) (lf 950373883738456132) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 62127843418185) (lf 7852679219) (lf 9663905808)) (node (node (lf 12819226767) (lf 93465468026892) (lf 12819226767) (lf 12819226767)) (lf 1827015) (lf 9445872513899808129212) (lf 13690830876))) (node (node (node (lf 108861718642823) (lf 112163608428616) (lf 108861718642823) (lf 108861718642823)) (node (lf 69823216672815) (lf 1153002877058088980) (lf 69823216672815) (lf 69823216672815)) (lf 1925351) (lf 3359031)) (node (node (lf 12013756563) (lf 950352989795991572) (lf 12013756563) (lf 12013756563)) (node (lf 13893197963) (lf 7010609522600271380530) (lf 13893197963) (lf 13893197963)) (lf 9298240007368016167116) (lf 3187075)) (node (node (lf 29140078338053) (lf 1062930883167813640) (lf 29140078338053) (lf 29140078338053)) (lf 132505178595473) (lf 8523800631) (lf 113259361976336)) (node (node (lf 32439284441139) (lf 1062963868517138444) (lf 32439284441139) (lf 32439284441139)) (lf 1843417) (lf 9445881521099197104318) (lf 1144046255204073500))) (node (node (node (lf 909820593553129611) (lf 138552290541646) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 46734412161093) (lf 1153014971685486628) (lf 46734412161093) (lf 46734412161093)) (lf 7852564517) (lf 3424585)) (node (node (lf 3691241495) (lf 140751649374244) (lf 3691241495) (lf 3691241495)) (node (lf 130306960662733) (lf 8707746011679214305340) (lf 130306960662733) (lf 130306960662733)) (lf 132507191861423) (lf 3211649)) (node (node (lf 8633913991695816810658) (lf 1153035862406725640) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 679955) (lf 8389615675) (lf 131948911755288)) (node (node (lf 64325524299797) (lf 7674692289463813898254) (lf 64325524299797) (lf 64325524299797)) (lf 1728715) (lf 17249050865) (lf 109962706092076))) (node (node (node (lf 43433863667727) (lf 8855392031758801862734) (lf 43433863667727) (lf 43433863667727)) (node (lf 8412670172895966150788) (lf 1062953972912341028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1621353597059760200) (lf 3490133)) (node (node (lf 15944730714125) (lf 846774592051052594) (lf 15944730714125) (lf 15944730714125)) (node (lf 131405532717199) (lf 9445804930211334963268) (lf 131405532717199) (lf 131405532717199)) (lf 70926084202577) (lf 13423370312)) (node (node (lf 12684992683) (lf 93461307228172) (lf 12684992683) (lf 12684992683)) (lf 9003002018649834406036) (lf 114852675792889672658419804) (lf 1080973869248479256)) (node (node (lf 103916399583387) (lf 1062930883167944724) (lf 103916399583387) (lf 103916399583387)) (lf 6241755165) (lf 3326217) (lf 138550143057966))))) (node (node (node (node (node (lf 1138821) (lf 442420) (lf 1138821) (lf 1138821)) (node (lf 7010609527555859234970) (lf 81370840088596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14832804045) (lf 3326221)) (node (node (lf 113809185431687) (lf 116009885581320) (lf 113809185431687) (lf 113809185431687)) (node (lf 13893181639) (lf 1153035862406725668) (lf 13893181639) (lf 13893181639)) (lf 16846266603) (lf 3359067)) (node (node (lf 85837127663780156267462668) (lf 1099000916571226162) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8781650092016033906830) (lf 9445804952201567518828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13577380161132323242064) (lf 15033720928)) (node (node (lf 34637770743847) (lf 114354578292748) (lf 34637770743847) (lf 34637770743847)) (lf 974919) (lf 141304224768237) (lf 918828887084204060))) (node (node (node (lf 2483134469) (lf 16107044918) (lf 2483134469) (lf 2483134469)) (node (lf 139100906021037) (lf 7674692292762348781588) (lf 139100906021037) (lf 139100906021037)) (lf 9445746397716005191888) (lf 3326245)) (node (node (lf 1140957193) (lf 116012436029452) (lf 1140957193) (lf 1140957193)) (node (lf 972891882211819716) (lf 8707664936990316838954) (lf 972891882211819716) (lf 972891882211819716)) (lf 139104396091627) (lf 3342701)) (node (node (lf 6509813785) (lf 1062965524495695952) (lf 6509813785) (lf 6509813785)) (lf 62128917192777) (lf 2007157) (lf 1080943082922541072)) (node (node (lf 131404458745999) (lf 846774590507466764) (lf 131404458745999) (lf 131404458745999)) (lf 1777753) (lf 70927023726655) (lf 16912449564))) (node (node (node (lf 9740205143287027277830) (lf 138551887888456) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 140200551866527) (lf 9445831925420820168724) (lf 140200551866527) (lf 140200551866527)) (lf 1925283) (lf 3391803)) (node (node (lf 46732801155093) (lf 116009885581348) (lf 46732801155093) (lf 46732801155093)) (node (lf 59928551661581) (lf 8781496953679609561138) (lf 59928551661581) (lf 59928551661581)) (lf 9298240007367613317292) (lf 3441021)) (node (node (lf 30239724199943) (lf 140746078584840) (lf 30239724199943) (lf 30239724199943)) (lf 132505178579089) (lf 17114783975) (lf 139647641436176)) (node (node (lf 133052920774802) (lf 1071986461069115404) (lf 133052920774802) (lf 133052920774802)) (lf 1007699) (lf 70927023841377) (lf 102265185058846))) (node (node (node (lf 42333143932933) (lf 139652204838996) (lf 42333143932933) (lf 42333143932933)) (node (lf 117111747322053) (lf 1062947375842476068) (lf 117111747322053) (lf 117111747322053)) (lf 134156258156740) (lf 3457357)) (node (node (lf 1677893641) (lf 129756532932646) (lf 1677893641) (lf 1677893641)) (node (lf 1062970472097464516) (lf 8781587031169715273788) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 140203773255855) (lf 13087408144)) (node (node (lf 33538124898341) (lf 1099009158747635720) (lf 33538124898341) (lf 33538124898341)) (lf 1744981) (lf 17114833147) (lf 123151745187864)) (node (node (lf 11437512784544503578646) (lf 8781505941087655018510) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 2056347) (lf 3187075) (lf 131952938975276)))) (node (node (node (node (lf 1138823) (lf 13825065012) (lf 1138823) (lf 1138823)) (node (lf 9224218816401005428890) (lf 6936741465019331723284) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 778319) (lf 3424537)) (node (node (lf 113810124955787) (lf 116012436029448) (lf 113810124955787) (lf 113810124955787)) (node (lf 13893165191) (lf 1099008059235991588) (lf 13893165191) (lf 13893165191)) (lf 16040943819) (lf 3318163)) (node (node (lf 87421577519247) (lf 122608163815484) (lf 87421577519247) (lf 87421577519247)) (lf 62127843434573) (lf 17248952559) (lf 16912769148)) (node (node (lf 34637770711055) (lf 134148203511820) (lf 34637770711055) (lf 34637770711055)) (lf 1827033) (lf 141304224653533) (lf 918829986595848220))) (node (node (node (lf 13221666949) (lf 112162668904506) (lf 13221666949) (lf 13221666949)) (node (lf 1564735) (lf 9002857866071852417044) (lf 1564735) (lf 1564735)) (lf 1153045214564909264) (lf 3309863)) (node (node (lf 14026940559) (lf 129757338238988) (lf 14026940559) (lf 14026940559)) (node (lf 118761216090308) (lf 846770195413827626) (lf 118761216090308) (lf 118761216090308)) (lf 139104396091621) (lf 3408241)) (node (node (lf 6509797393) (lf 1099008066416705644) (lf 6509797393) (lf 6509797393)) (lf 114912858317001) (lf 16443662549) (lf 94567664025616)) (node (node (lf 1974447) (lf 936852081955274764) (lf 1974447) (lf 1974447)) (lf 6510288969) (lf 115457138711701987074490430) (lf 1080976068271767580))) (node (node (node (lf 2885787659) (lf 123158993305676) (lf 2885787659) (lf 2885787659)) (node (lf 139650796044446) (lf 846770192460890148) (lf 139650796044446) (lf 139650796044446)) (lf 8929278100447367282850) (lf 3547567)) (node (node (lf 14228299922) (lf 116012436029476) (lf 14228299922) (lf 14228299922)) (node (lf 100344827939109294114947084) (lf 9003074055346641010738) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856700463) (lf 3359103)) (node (node (lf 58827831894059) (lf 882808885621522440) (lf 58827831894059) (lf 58827831894059)) (lf 132506252353681) (lf 17248985305) (lf 7600977371862391160848)) (node (node (lf 33538661834773) (lf 9445399576558056931342) (lf 33538661834773) (lf 33538661834773)) (lf 104576584825608356753915930) (lf 1729453183732678752) (lf 116558836432926))) (node (node (node (lf 81000834017446539126980612) (lf 138554572243056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 117111478853765) (lf 882808885621522468) (lf 117111478853765) (lf 117111478853765)) (lf 6912794663) (lf 3440975)) (node (node (lf 3959660571) (lf 950367284923760682) (lf 3959660571) (lf 3959660571)) (node (lf 100949364644900102929465414) (lf 1153024867290644540) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9372026984762097385646) (lf 1597464)) (node (node (lf 59927477723179) (lf 846754799297871884) (lf 59927477723179) (lf 59927477723179)) (lf 102762974726248130400632852) (lf 17114816755) (lf 13690830872)) (node (node (lf 94905178124558541550665770) (lf 9445795893325266255886) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6510321741) (lf 3350935) (lf 11677384750)))) (node (node (node (node (lf 1335443) (lf 16912449588) (lf 1335443) (lf 1335443)) (node (lf 33539064504349) (lf 6936777493816350752788) (lf 33539064504349) (lf 33539064504349)) (lf 1827023) (lf 3522845)) (node (node (lf 7600842271574581174410) (lf 140751649374216) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 44535120437257) (lf 846770192460890150) (lf 44535120437257) (lf 44535120437257)) (lf 1941613) (lf 3490145)) (node (node (lf 999903581552459926) (lf 1099000917242314812) (lf 999903581552459926) (lf 999903581552459926)) (lf 44535523123217) (lf 16175177937) (lf 9663873040)) (node (node (lf 12819226795) (lf 846770192460890124) (lf 12819226795) (lf 12819226795)) (lf 1728711) (lf 9445872513900345131228) (lf 442396))) (node (node (node (lf 2617368583) (lf 131953878499386) (lf 2617368583) (lf 2617368583)) (node (lf 34638576082975) (lf 8707800032884510294036) (lf 34638576082975) (lf 34638576082975)) (lf 1990885) (lf 3506477)) (node (node (lf 10403094675) (lf 950352989393338382) (lf 10403094675) (lf 10403094675)) (node (lf 15772262603) (lf 9445579735936314867754) (lf 15772262603) (lf 15772262603)) (lf 139104127590573) (lf 3277173)) (node (node (lf 352291) (lf 846754799297871880) (lf 352291) (lf 352291)) (lf 114912858284177) (lf 16443547861) (lf 102264245534736)) (node (node (lf 1974417) (lf 1098981670956531724) (lf 1974417) (lf 1974417)) (lf 14564368585) (lf 140204310388927) (lf 1080980466318344220))) (node (node (node (lf 13624270987) (lf 116562057658446) (lf 13624270987) (lf 13624270987)) (node (lf 1630403) (lf 1062942977795899428) (lf 1630403) (lf 1630403)) (lf 7047258149) (lf 3342661)) (node (node (lf 1237015) (lf 129757338239012) (lf 1237015) (lf 1237015)) (node (lf 130305886871749) (lf 9445588753031174275132) (lf 130305886871749) (lf 130305886871749)) (lf 140203907735783) (lf 3473791)) (node (node (lf 102816082665643) (lf 1071960072789655560) (lf 102816082665643) (lf 102816082665643)) (lf 8855446076609906933904) (lf 140753999134936) (lf 3489890328)) (node (node (lf 64324987412501) (lf 6936741461720796839950) (lf 64324987412501) (lf 64324987412501)) (lf 1810587) (lf 17249067249) (lf 139648580960286))) (node (node (node (lf 25840603766799) (lf 8855355999663247949896) (lf 25840603766799) (lf 25840603766799)) (node (lf 7822338331541218279556) (lf 1071960072789655588) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129454227529) (lf 3391829)) (node (node (lf 12550627475) (lf 1071972721200316458) (lf 12550627475) (lf 12550627475)) (node (lf 100949364644899552838074382) (lf 9445831947411052724284) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129856946257) (lf 13087522846)) (node (node (lf 59926403915789) (lf 846758097832804364) (lf 59926403915789) (lf 59926403915789)) (lf 134704470204565) (lf 16846250171) (lf 16107044888)) (node (node (lf 105016045559979) (lf 855765297221894164) (lf 105016045559979) (lf 105016045559979)) (lf 8389369941) (lf 3211529) (lf 113261375242286)))) (node (node (node (node (lf 872488965) (lf 13690830902) (lf 872488965) (lf 872488965)) (node (lf 33538661785629) (lf 9002812830075578630164) (lf 33538661785629) (lf 33538661785629)) (lf 8657838161) (lf 3195173)) (node (node (lf 1140973581) (lf 116009885581324) (lf 1140973581) (lf 1140973581)) (node (lf 99135164195684672269221896) (lf 1062952873400696870) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129722466349) (lf 3211625)) (node (node (lf 2080612377) (lf 116011630919748) (lf 2080612377) (lf 2080612377)) (lf 44535388905489) (lf 16443662515) (lf 900799095143366672)) (node (node (lf 16040583343) (lf 1062942977795899404) (lf 16040583343) (lf 16040583343)) (lf 2023623) (lf 9335178535360133824700) (lf 13825064988))) (node (node (node (lf 40133852274697) (lf 113263120072776) (lf 40133852274697) (lf 40133852274697)) (node (lf 69823216672799) (lf 9003074038853966594068) (lf 69823216672799) (lf 69823216672799)) (lf 1990887) (lf 3408183)) (node (node (lf 7748434236364146507923) (lf 950362885400789012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8634004080183119200394) (lf 7231970451485188653106) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9298240007368016167084) (lf 3219847)) (node (node (lf 55528894341157) (lf 103358119837704) (lf 55528894341157) (lf 55528894341157)) (lf 123709085556937) (lf 2023667) (lf 116557896908816)) (node (node (lf 30240126951443) (lf 1071971067906097164) (lf 30240126951443) (lf 30240126951443)) (lf 1777865) (lf 9445881518900173848766) (lf 94568603549726))) (node (node (node (lf 24740957888523) (lf 139651802185806) (lf 24740957888523) (lf 24740957888523)) (node (lf 55530505183301) (lf 846774590507466788) (lf 55530505183301) (lf 55530505183301)) (lf 6778560549) (lf 3457353)) (node (node (lf 3691175943) (lf 140752454680612) (lf 3691175943) (lf 3691175943)) (node (lf 130306960629957) (lf 8781532987974186729532) (lf 130306960629957) (lf 130306960629957)) (lf 140203773485263) (lf 3244417)) (node (node (lf 8633859947400709554314) (lf 130849266532360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1745107) (lf 8523833451) (lf 10603446296)) (node (node (lf 64324987297813) (lf 846754802251038734) (lf 64324987297813) (lf 64324987297813)) (lf 2056403) (lf 17249050849) (lf 112161729380396))) (node (node (node (lf 81604190059559036492267526) (lf 9371900865823608832078) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1630279) (lf 1153029265336860708) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 3539285)) (node (node (lf 33537051025421) (lf 846774592856358962) (lf 33537051025421) (lf 33537051025421)) (node (lf 8781650092566125297862) (lf 1153035862406922320) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 70926084186217) (lf 13691805772)) (node (node (lf 15906218155) (lf 97859890610188) (lf 15906218155) (lf 15906218155)) (lf 729171) (lf 114852675792889672658419772) (lf 1080987063388209176)) (node (node (lf 105015911276715) (lf 1098959680723779604) (lf 105015911276715) (lf 105015911276715)) (lf 8389369885) (lf 3178765) (lf 139649654702126))))) (node (node (node (node (node (lf 1204357) (lf 12482723892) (lf 1204357) (lf 1204357)) (node (lf 9224227824150620029098) (lf 1062930883167961108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16980353237) (lf 3162383)) (node (node (lf 96217938927759) (lf 116011093688328) (lf 96217938927759) (lf 96217938927759)) (node (lf 15503794375) (lf 129749620686884) (lf 15503794375) (lf 15503794375)) (lf 15906726091) (lf 3391835)) (node (node (lf 1302559) (lf 950367286131720252) (lf 1302559) (lf 1302559)) (lf 1712209) (lf 132507192107217) (lf 15033172035)) (node (node (lf 25841409253391) (lf 6979616780) (lf 25841409253391) (lf 25841409253391)) (lf 581655) (lf 141304224768189) (lf 1008900880973791260))) (node (node (node (lf 4630618117) (lf 16912449590) (lf 4630618117) (lf 4630618117)) (node (lf 12685099180) (lf 846758100785922068) (lf 12685099180) (lf 12685099180)) (lf 1013431976714764496) (lf 3162407)) (node (node (lf 44531361882121) (lf 122609505796108) (lf 44531361882121) (lf 44531361882121)) (node (lf 114362699792580) (lf 7010609518202224869418) (lf 114362699792580) (lf 114362699792580)) (lf 139104127639757) (lf 3285391)) (node (node (lf 6509813777) (lf 1071972723750453328) (lf 6509813777) (lf 6509813777)) (lf 53331750363153) (lf 68727329169461) (lf 1134986279256293392)) (node (node (lf 1433773) (lf 1062947375842476044) (lf 1433773) (lf 1433773)) (lf 6510288981) (lf 115457138711704186634747998) (lf 17046683676))) (node (node (node (lf 9740205143287027277828) (lf 139651399532616) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 140200551768223) (lf 103358119854116) (lf 140200551768223) (lf 140200551768223)) (lf 1990851) (lf 3506491)) (node (node (lf 46732801187861) (lf 122607492284452) (lf 46732801187861) (lf 46732801187861)) (node (lf 100344827939109294114947140) (lf 9002857882564526833714) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1957999) (lf 3473789)) (node (node (lf 56628540203047) (lf 846770192460890120) (lf 56628540203047) (lf 56628540203047)) (lf 132506252353737) (lf 17249001717) (lf 7527172381168909221904)) (node (node (lf 1089973376418857106) (lf 1099008059235991564) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1007691) (lf 70927023743073) (lf 109961766567966))) (node (node (node (lf 42334217805837) (lf 131956428636256) (lf 42334217805837) (lf 42334217805837)) (node (lf 125907840344261) (lf 1098976173398310948) (lf 125907840344261) (lf 125907840344261)) (lf 7449944167) (lf 3490125)) (node (node (lf 10330573011789929414664) (lf 950357389318963242) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1062970472298815684) (lf 9445669817824467091516) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 9372026984762366017710) (lf 286744)) (node (node (lf 24741897609229) (lf 1153052355081388040) (lf 24741897609229) (lf 24741897609229)) (lf 64327135043605) (lf 16980599027) (lf 442392)) (node (node (lf 11437512784544503480342) (lf 8781532962685419290638) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 9224371956932425629850) (lf 3195139) (lf 138550008840236)))) (node (node (node (node (lf 1335431) (lf 14227767348) (lf 1335431) (lf 1335431)) (node (lf 9224227823600260169882) (lf 7674611227969055965204) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1040479) (lf 3490073)) (node (node (lf 113811198828687) (lf 14160822280) (lf 113811198828687) (lf 113811198828687)) (node (lf 1646665) (lf 1153051255569743908) (lf 1646665) (lf 1646665)) (lf 16040943787) (lf 3375457)) (node (node (lf 105014032031895) (lf 1062965523153518652) (lf 105014032031895) (lf 105014032031895)) (lf 44535523155985) (lf 16175194321) (lf 16913031292)) (node (node (lf 61027123585063) (lf 140746078584844) (lf 61027123585063) (lf 61027123585063)) (lf 1777863) (lf 141304224653501) (lf 927837185984806940))) (node (node (node (lf 13154549893) (lf 113262180548666) (lf 13154549893) (lf 13154549893)) (node (lf 34638576148527) (lf 9445579723841686962196) (lf 34638576148527) (lf 34638576148527)) (lf 106994141370981130044981282) (lf 3326247)) (node (node (lf 13959831694) (lf 130856849883148) (lf 13959831694) (lf 13959831694)) (node (lf 1663051) (lf 8707709972986590625834) (lf 1663051) (lf 1663051)) (lf 139104396091597) (lf 3457393)) (node (node (lf 6509764625) (lf 103358119641096) (lf 6509764625) (lf 6509764625)) (lf 123709085573325) (lf 139104664576213) (lf 95667175669776)) (node (node (lf 1417361) (lf 103361072824332) (lf 1417361) (lf 1417361)) (lf 6510288921) (lf 115457101795695841518534718) (lf 1135019264605519900))) (node (node (node (lf 2885804043) (lf 131955086458956) (lf 2885804043) (lf 2885804043)) (node (lf 139650795946142) (lf 855777391849848868) (lf 139650795946142) (lf 139650795946142)) (lf 1876069) (lf 3195205)) (node (node (lf 116558232961156) (lf 122609505796132) (lf 116558232961156) (lf 116558232961156)) (node (lf 100344827939109294114897932) (lf 9445831941913494585394) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 69826438094895) (lf 3383707)) (node (node (lf 90068884478223274941366282) (lf 936852081955274760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8855446076609906966728) (lf 2105589) (lf 8855355968876922372112)) (node (node (lf 64325524299827) (lf 846754799298052110) (lf 64325524299827) (lf 64325524299827)) (lf 1810643) (lf 17249067261) (lf 123155906297886))) (node (node (node (lf 81000834017453136196747268) (lf 139654083887216) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 125908377247941) (lf 936852081955274788) (lf 125908377247941) (lf 125908377247941)) (lf 16577847527) (lf 3457359)) (node (node (lf 10671579283) (lf 950373881993625642) (lf 10671579283) (lf 10671579283)) (node (lf 100948774286038799349235726) (lf 8781713131959281877052) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1974385) (lf 1335324)) (node (node (lf 59926403964941) (lf 1062927584632881164) (lf 59926403964941) (lf 59926403964941)) (lf 119311307415701) (lf 17114816747) (lf 13825064984)) (node (node (lf 94905178124558541550665754) (lf 765693303332306964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8389402717) (lf 3514795) (lf 102266258800686)))) (node (node (node (node (lf 1597587) (lf 17046683700) (lf 1597587) (lf 1597587)) (node (lf 68723570860085) (lf 7010564470111323176980) (lf 68723570860085) (lf 68723570860085)) (lf 2089183) (lf 3473695)) (node (node (lf 7600842271574581174406) (lf 116008409006092) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 57729259970569) (lf 882808885621522470) (lf 57729259970569) (lf 57729259970569)) (lf 62129722662989) (lf 3514795)) (node (node (lf 999903581552459918) (lf 1153037515701092412) (lf 999903581552459918) (lf 999903581552459918)) (lf 62128917192783) (lf 17248952529) (lf 1080943082922508304)) (node (node (lf 11745452175) (lf 855777391849848844) (lf 11745452175) (lf 11745452175)) (lf 2023635) (lf 9445872513900345131196) (lf 12482723868))) (node (node (node (lf 10134610055) (lf 138550948364346) (lf 10134610055) (lf 10134610055)) (node (lf 69823216705567) (lf 8781587009179482718228) (lf 69823216705567) (lf 69823216705567)) (lf 1876163) (lf 3506485)) (node (node (lf 12013707411) (lf 116008409137172) (lf 12013707411) (lf 12013707411)) (node (lf 13758980235) (lf 8781713122063677227050) (lf 13758980235) (lf 13758980235)) (lf 130307497500845) (lf 3252619)) (node (node (lf 1400995) (lf 1071934784021839880) (lf 1400995) (lf 1400995)) (lf 132506252353743) (lf 139104664461525) (lf 109960827043856)) (node (node (lf 131953073684624) (lf 1153024867290284044) (lf 131953073684624) (lf 131953073684624)) (lf 1777877) (lf 9445881521099734106334) (lf 1080987063388209180))) (node (node (node (lf 11476885643) (lf 123159127523406) (lf 11476885643) (lf 11476885643)) (node (lf 1663171) (lf 1071950177184858148) (lf 1663171) (lf 1663171)) (lf 7315693637) (lf 3375433)) (node (node (lf 3691192343) (lf 130856849883172) (lf 3691192343) (lf 3691192343)) (node (lf 121510062301381) (lf 7674728343549600366652) (lf 121510062301381) (lf 121510062301381)) (lf 140203907735759) (lf 3506559)) (node (node (lf 129205167055019) (lf 1153024867290284040) (lf 129205167055019) (lf 129205167055019)) (lf 8855446076609772716176) (lf 2056315) (lf 229400)) (node (node (lf 33538661720085) (lf 7010609502809062080526) (lf 33538661720085) (lf 33538661720085)) (lf 2056415) (lf 17249067233) (lf 11543150636))) (node (node (node (lf 43432789811215) (lf 8855365006862502707272) (lf 43432789811215) (lf 43432789811215)) (node (lf 8412634141899923931268) (lf 1098981670956531748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1621357445551800420) (lf 3424597)) (node (node (lf 12550627467) (lf 1098994318964588586) (lf 12550627467) (lf 12550627467)) (node (lf 131405666967751) (lf 9445669822222513602628) (lf 131405666967751) (lf 131405666967751)) (lf 70926084202601) (lf 1335348)) (node (node (lf 59927477723149) (lf 936830091722391564) (lf 59927477723149) (lf 59927477723149)) (lf 9003002018649834406084) (lf 2072701) (lf 16912449560)) (node (node (lf 138001528627387) (lf 936830091722522644) (lf 138001528627387) (lf 138001528627387)) (lf 6241820701) (lf 3227913) (lf 123156980039726)))) (node (node (node (node (lf 2483101701) (lf 13825065014) (lf 2483101701) (lf 2483101701)) (node (lf 68723570810925) (lf 9445534687845413175316) (lf 68723570810925) (lf 68723570810925)) (lf 106390194929471084095537232) (lf 3227941)) (node (node (lf 44531361898509) (lf 116011093688332) (lf 44531361898509) (lf 44531361898509)) (node (lf 114912455614661) (lf 1071960072789655590) (lf 114912455614661) (lf 114912455614661)) (lf 68726792233005) (lf 3309929)) (node (node (lf 2080612369) (lf 1062965523690389572) (lf 2080612369) (lf 2080612369)) (lf 62128917192781) (lf 16577880243) (lf 918813493921284112)) (node (node (lf 16040452239) (lf 1071950177184858124) (lf 16040452239) (lf 16040452239)) (lf 1630359) (lf 9445872510601273245884) (lf 14227767324))) (node (node (node (lf 9739988966106397196292) (lf 116561655005256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 69823216607263) (lf 9445795896623801139220) (lf 69823216607263) (lf 69823216607263)) (lf 1892547) (lf 3424567)) (node (node (lf 1220629) (lf 950373880517230612) (lf 1220629) (lf 1220629)) (node (lf 1679437) (lf 7674692309255023198258) (lf 1679437) (lf 1679437)) (lf 8855504637150434525356) (lf 3375485)) (node (node (lf 10773348923200854310916) (lf 107756703219720) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 114912724066449) (lf 2089207) (lf 123154966773776)) (node (node (lf 63225610018867) (lf 1153035862406725644) (lf 63225610018867) (lf 63225610018867)) (lf 761931) (lf 9408965512754617893054) (lf 95668115193886))) (node (node (node (lf 24740957921293) (lf 123159530176596) (lf 24740957921293) (lf 24740957921293)) (node (lf 97926681079912863791333380) (lf 855781789896425508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443613413) (lf 3375437)) (node (node (lf 10671546515) (lf 116009885581350) (lf 10671546515) (lf 10671546515)) (node (lf 990906280989769924) (lf 9445615774628938547260) (lf 990906280989769924) (lf 990906280989769924)) (lf 140203773485231) (lf 9663963152)) (node (node (lf 8633913990596238000266) (lf 140746079141896) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1728707) (lf 8523833403) (lf 11543085080)) (node (node (lf 11363716799950764785684) (lf 8707709957593427836942) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1728667) (lf 141304224686305) (lf 113261241024556))) (node (node (node (lf 81605370723237347941498886) (lf 9372026969911710318676) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 5302198343) (lf 1062963868517138468) (lf 5302198343) (lf 5302198343)) (lf 7315742763) (lf 3359063)) (node (node (lf 1946329101) (lf 1004406082942500914) (lf 1946329101) (lf 1946329101)) (node (lf 8191291231262545068174) (lf 9445804936808404729936) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129722695761) (lf 13826023502)) (node (node (lf 15906349229) (lf 103358119837708) (lf 15906349229) (lf 15906349229)) (lf 974937) (lf 114852675792889672658288700) (lf 10603446300)) (node (node (lf 105015911211163) (lf 1153002877057531924) (lf 105015911211163) (lf 105015911211163)) (lf 15101305045) (lf 3195149) (lf 7822347324439237607470))))))
set_option maxRecDepth 524288 in
private def p19560 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e7620b8b9c967b04dc59e4b2f826e2cba58cc417163119c620a867089db04dc276427384a609ca13cc25304f1148e1b08522817b0d8c05e4159826e0562215c4130855109e2098426884b104c212437986ba0de215ec257057909d6129827484ef094c13b42ff882a0bfa216c4130859058609b816082b704dc0ad415f826e057a0aec13702b90c0620a830085fb105417e4303882a0c0a182c415060916fe20b85be8b6f105c2db45bb882e16ea0e4c1390391071609c81c4838304e40e049838272260a08cc4190231044e20c8112822b106408a45b9882e16e22dec4170b7919de1dc8676971315945db45438a862e222f2c1370bc92c5e1dc8b16961f1064587442988260ee42144bd588260eec214411b8832046a5e9c28707452f46142833505552f361de85db0aa92f2e0438b7781e6090408bc419022d19ee20c8b768aff149c2bf467788262f2a331c413077a17845e6436b87520d641fe849904b62f441b5867b0cee1a5c35c86c90cc6160408182ce97a30ff408080ff0b020b3c36486678d2e199a2bfc35907fa08842bf4bcf97821b225b1c27f16460a7432cc6590cc115fe2bf80c716c519d633a829a979b0d1c21640818102020c00c4bcb88020cf42134bc98ad2159c226465b8d72196a252c4ad094918563268614977f100c5df4ba388062e8a252c4a508992f1e20984030bbe10a2366c6cf081e1b342d44b7988262de25acc55f081e08cc29d85a88c8b2d643224bc58abe08cc5d0472d82521cb25d1c41317452e1620c8285066a2e1232bc6690cad2c7620c808f16390dde1ac836a84d70ddc5c0826b097d2f0e209842886f70edc1bd45eb84b60a6a001c0030d1a17aa5e0c6970cf519a6367866896eb04dc5ba4bbf8bbe2e9a1bdc35d06f52e061ae8b80969f0d745a746af8d621aba5dec5410aa92eee2048594977315ac1228bb7882e173c29f85b886f714cc1bd4b0988322c225b6c5db16d92ed6095875e97670acc1f34bb1842e15fa5d7c2f9001918f631e86c30c892eb61ac825b06d12eae2ac8b688c771b3c31d4ba984fe19fe367867f071115162a1854508992e9e2098347077210925d2c6d50cdf1ac43374ba3869a10aa5d0c1bb16252e7e20c824516112e762e98b79880610a211fc40f047e2de25cdc3ad064a107a5ccc08916412e5e2b38598972b0cec1814b93894a15a42ca437b880e0dea5a0c35d16812e462008343084d2e3e0ec8a68971b079431fc6b90c7d183635c860c9717150429e844c97130d842b68522970f105c2b882450b7d2e1604482fe97070d741bd4b8184ca0dda5bfc35d06ed1a5634b869496fb105c12384d90b79138e201859889bf137c271844c96f7134c26a844c96f3132c2d54b7781e202040894b75891205725b9c68f16e31b3c3664b6f8ad62db620484af0b352dae07984191612082406f81c496d3103c29d823d0b512d4e2098b5296cf0a141554b65964a15fa360c6c30d812d8e3628b5d06d92d8633b857f0d721b125afc1bb03bd19d633a86598d8619625aec6b90ced2d6e3608b598d861b425a9c3bb16a52c9659286c096af0d7429a848b08992d5629585310899186634b861896a7100c2ee842896a315642bf44c18826130209fc02b027d2d3e202826506f1189e02186270d7617ca0e3c48f09cd02ee22084450176071a103c137040e2ce40ae460f8d2e183a5a6c05707cd2d2e0ca848902b52d2622f8598968f120c0c04037806e0e8a5a2c12d0ead2d0e08f875696830ffc1bd4b3d80a62cf2131c251058a098a59fc1390a420712329c68d0ca52cf60cb815c90f30a1c155487788d211ea251c47f09450a26144801890eb013403741c38272070a439c57704511d4627784ba8d6b0ed41d146a788aa24fa246c02d0919184624184bc8bff1af42ff45f1881216622f3c44109cd0b762f3800285ab0b7416a83e68b3f17c430845978b2e0f4c2cf427b84a609ea352c6a70d6917b62f686a48c571aec31344c5898a189a2f4c5e90c551d3625d8633890a121c1f346318c521af431942e78d7618c2170c2e707a20b82301c68d0c051d2e30086518d6e194230fc6b70c3d1796249805902bd13162f2869b08ed13061ff83b3084d025e26084330989025609a8035030e0522006c095001a025a3a4c74910f21d3418d83090ea11d26439874d0e960c343a4487390e621d4187887690e70c8c18c887290f30ca418e831510f11d363a6874f06261d1a4fccb3d13f2076c5384b3d83b207745134b3b806611a40a44b3980b20f9a32ec6b10cb92cde20983b90692109a59ac413077617842144b33891e13a2598c5b509d52cbe248815c965b15d42b9844c96572c3c08d82ad81e20062153c2ad071e0a9a246c25306ea118c13d448b891a122c1f34b298d222c9e361867480b703c402d4b258d861a42591c2b1059119c615d83048bdf17bc3384b21882a0a14159832d05fd2c7e2b58155044a082a58ec28506052c6e142841306660bfa58cc5710b752c5e209833d0802109258ac56b0b3913b6247816089d713b421d84ea962703b410a81ee9623124c1f3420783f6015c0af4205840e0f941024b0f81be03bc08d4b0d894e12cc2264b0b895212d42264b0981e60452583c0d7018a039a27ac4f909ea2ba24c1c0b7038924fe098813e926324fc012801f126124fe4c1801d127d) (ReplayFast.packedGroup 6 0x101c2998b7e80b7023402d4c6d88be1552633c76b17021db25f4c4c90d4214ec5f44aaf83320572551c6af0d25292e203840904f5264e23084630b2d25f64be8a4b154605c44c94a4b82ca059c4d2497d949629740b5897c94a329445378167135929460b5816513092666555899902e229424cec99d155e26540b4897e955f05bc633499d936229cc0b38aae931326240b5817114a926264ce8165131131ae197842498d326dc0b38ab498cf05d45264c6583322a96247815a934f2a94632816902ce269a632ca6502de25f2552caa5149605d44c94c6387f6019c0824c6187fe0ecc5e14c5f825a1d521f6c3ed081531761f6831f0815316e21984e898130ac426482cd1812169a5edcb7f17b62e0a62ccb8316fe02dc5edc02d01910d2e1a582aa86070c0c180839f07c6046a5a7c3b5169d0ab6267827f05622f6c2d74081989e0204070cc4f0232045c07082ac98af11e462ac6870c49314e079811698a30e4c1cf82a8810b0a3404282fe989f03bc06f8114989b073c0f246558caa094205ec0ef0179312e20484b90b35312623c8c47808631162fc869e98872f143228b5898830be41a94c3f861630f615882f0987712c42cd4c3982aa081261bc3e10b752f6607a81c4976b03845da46a186360ac413f86a08d870c6c15886c317b130ce2008c3286d70c6c1b54a178796041243ec1cb142d200e43e84cd10052ea62068ba8986b0ee41a4842c98670d0c2154c318ab612642c04c2f87720d1c2164c2d84fe10ba615c441097d30a60dd8231042e2aea31bc6850d91077e1b6863703bd309e30f860096bf18dc5af4c2587262f0a611c02d04f52f3e1f982b10cea13f45ec4b738b5a2dcc2054b8f979e308c5c78ac89847073c0e98a78979f2a4c6118af481a7034c205491584b60dda482cbcf16a123fe1048b2f0409236619b842a918f231c48a88cb03a623fa463c8d9120a076446348d9839e072c46c4c2383962b3a5e0c155041518de5e0863696bf085c5af4b8d96b208cc06b81bb0a761b365c686d28c7b035c0dd82330a762f1431e81e481a71b3434740cd81a6001c0664c2187522f6260fc2f906a930762ac857e983714542124c1984ae0f9a60bc4d705f92ec62ad8bb0982b15c410443c987920b3232ac6550c49304e27084dd089930462308276981f031c33a4c0d80ee1f6a605c3f316462e741b44c098cce1b5a603c527018e08845164c0588c609ca365c1ef0c9319243654c03856e0b92600c5710b7d2ffe19a8bfd850a0bf2599c1a316652fee158868297f3118c13c4bf784fe1aea5fac27908c20b8a5f9c5cf0aca2fc629f85b697df14ec5ca4bed8cde1a4a5f5c28506a51e0e5b886690ab213242d3838505e51d7e24184be8e5b0e74182468d8f061d7c346872c97d319bc36a85ac8c17103c06b853b0c161b5c2d34be785da2e942d34be5874204525f1c3b9084d2f861fa80c50a4e0db25efc3e105c92f761228bd18ae216e230bc66f0c2d1fa615a844c8d2f0ecc34b47e781e6046a3f2c01101911f7e2b883e685f7122c17d82bc8fbb2ef45e485988fb709fc17747bd856a0f9a346c1b50d191b3e1dd85e108591a36367868d0fce1f743af87e506360c343ed87df166e0f445c287bc8fcf1b3c3f1c3bb17211f861dd85dd08491f5e1de8bd08f7b1ef408e87828d1b1f8c36783430fba0ce43ef82b106921f6c13f875f07620d343f283bb16a61f9c1fc84990fae2f643f083ff178617042eb87e90ab213243468bdb974a0bb25ecc25b06ee0b1c5cec6650cf11ace1238b888ceb0fcc12d867506ed19661d98b9c8bdf17bc359429b8536196416347d78ebe1f5c0608782976b037c00c4b958ab210425abc1191697044c079824a968712642824b2b88c609da594c073015d1f8e3af86cf09821f841d587e2960f133417947e389821f841dd8b53085a1f9c2e085d70fd21e0c2ac857f0fad1f66594836c8d9f1f8c5da8782817b037c05e442f8cfe19ca001c003085d1b0e27882ec8d7b15942db46bb85620bb235cc3c70b011ade01682768d630acc17f46a9899608ec2d646a189920bb211fc559047d09be1378b7e8d33117c2308555073a0a8a34bc3ff08491a362d3853b0fb11a2e18684990d130b1c17686690cbd19362968b5684d70d7413545a988322caa091c1231685107e1d58b0684c710545ca413f88ba04fa12fc1371695053e22b8262829304cc0a44135826a053a0a8c13502a1054e09a815284a3094412f426184a209820a1c13102850bbe20682ee86db0d641b6436986b20da2205c40b083d104620785a88217104408545ab881e16aa2d3c40f0b4d16be20785ae85eb103417a42f3881a0bca176c40d05d90bc620682f0828304c40a046498c9a192231cc64d0c711a1634b86848c171a5c30546138d2e184a2fbc6b70bed0b7635e82dc8c9f1af4327461d8d7a1872332c6b10cc90e2635c83888d031b0c34046618d861982341c6cf0d0502c636780b08c871b3c321464b8c961aa2343c64b0d41195632586548c131a3430445f98d1a17e2303c6bb0c0d10be34c842e879b1a241e646858d160f32341c68507991a0634383cc87131a041c4460b8d060e22058c60b01612e6e2058b9a97af07f40ad844102b200440e44bb78a3a02e605c81c497030ed42028b808b5b103c2d64b9188262e425d1c5df1745)) (q (ReplayFast.packedGroup 6 0x34c64ab829715bd34be14382a89a5b0ef41dd83569a57014c0b04bd1848a03cc5e88b19074222bc08d4d2980a60562693c36306ba0342692c51d0385348e018801d0136010a690c45108d20a6427f847884a3114c09982510c9e18a2248c49102bd347e26b8565168534762b284030ba6166268dc49102b5346605a80c89a2f0d741b08538955f022455783d107aa0bfc68ac39f02250bd62d68ba505e9344e2b885b69a231e4c40881210f81343e14b82509a1b07f42764d0b813233f4420832910cd34261a686ce99c70eec2eb8bc28927124c0ae4c0f8ff617243fc426f8a6a0edc1374b67861a2d9a34cc3bd0d3124561d4891481df03bc1ad4bcf86262f3a156c30905592dae1d48c0e96c70c245b1472d99c62daa361c30d0d8516f639685bc9a0f14cc5c04d058e8a171c3a04d03850e0a8a121c2431801136626c8b4292272e6c3b548ad915a244a680c5590b012db62b58b6c99ff0d8c1b081c499ef1754679c53f0aa9306660c88710b9221ba60cc5c70b8a21b2590cb21033e33da188cc190622210a60cc32519e5206624d8580846b08d440c435f86be306267eccfd0e6e0cac4214cfd864e0c943a04cfb8972167267ccb250b012ece20a8bb299ef0acc1968bfc86230c941884cf5843220ca679c317107933c609086ee86170c7c1854cef84321a32676c4c90f3933ae061836c99d3030c4074ce78012005406443c586361a8426482b104fe19b45f383c507113236192831f10750c46188885881cf118413d40bf817e039a11bc237191a20a2325c64b0c5d339620484b9198d338e09c81370409136e04584db04c51f7e15b80f70fbd338613f83090539337e090879a99bb118422f8b7e96c30cc43584b0782421e62085c0db02151926324858087eb09fc583403987ea2d8201bc039006d054e0c5815299b717646174bf597ea0b7a66cc3430981335e1e88b1a8d0b1a143234cc785660cc4171434188020d0421348d9858e331c2bd439d91b2135c19b83d107a60bf41ce85b697ef0c245fb4cd5865e109a669c34909810bde17b83a299a30fe42c083c7058d1b1e35786c6846f08f411b4ccf88c209ca606c6d50cde30322f4c5e90c0117ae18d85ea999b0ee41998424857b124c15e4b23861e2c8a665c6ad0b05303618e82b1181930ee21884e896830ecc5a0428984aa0a222efc5df187517fe2ff85f49993127416648d98bb22362663c2590a4a32ba662c33909812d860628b60998715642ad883899830ac40224627826600cc3134617861a01ec085861716cd2ec6337867887030ac4334868307021aea365c6cb176110ee218843a94a310fc12a844304ae294265fc17d012d0f361c483cc9857264c139444588be1aa21dfc439088a12fa167c43518550b2e16583bf059d10ee21d84ba871b0e341f34cbd886a110425d4c3d899e01e461e4cbb8912056a65cc5650b3532de045830085f7105414282fa86170c2c42c4beb85522fac15340d38ab2034a65ac4611845328e1808305050a0d5a59cc4170ae22ce4105426b876a09aa2f7c323099a2d9c2f7858296cf133461e449787720ccc5b34047893a1412022c35907e61a02000c0450002011a12ec31b092e09741634c6b8b5a2e9461e4c3184822c22612c11702320f546124be187720ccc2134b3b89920c342824aaf8672109c1c7839305fe0f8c089491587e624523f0c3f918611e0e2e187828ceb0ea433a46a98912328a290c53b0d510d6e06f8112847f170c11f40b186b602c21f5c3eb16750aee2008c6a84bf123c557405b8576016a09fc3ab17c104c6098813e829f05f412f4027804e053a28fc51f088210f427485210b7d15f61d9857c8d6b100c3f042fb86ba1ad202ac3e700aa0bea344c2b10d111a2e15883f90d1532ce07984190ad610241f3492d81e6044a481c90311aa074c4964b618a4e2d841b64cb18da21b042bd4c09861a3022657c3b307fe2dfa656c2570886095421f833905fe022c27382fc94a3139c182499994a22662655c99d02e62622654c1ff07cd305e19d825704aa305a638cc71089a1bb409586f0994705f425f4c718e121132071c0e307452d0e2ea8bf0890b31bc25d84850b6d1b0e13f83fb0762096c06183770cea19cc33486c296770e9c205458386462d0a2bec3ff06f107b61218bd083d707b41e581ea878315f41e0858291af126c28248af80a6123c63848ad915e05c446b489b9946228444d81731159148e291844c826704cc59d4c5598aa11da651cca302ea05c44884ca7808617e43114ca5887612fa651c8cb02ee2352650c4170826145c2f14127824e1e8264dcc9b0f9d1bd638486f502421bc20a1cc93028504963d081250ead327e08e8c9d82421dca64dc12b0eb932663e6825b0f8d08de11b8818992f1fdc09087be80ef1fd403b872e894311f42504c958fee17143fe4529813600c401f451b88b6146c2944c93984e01a2648c23d04661f12647c10900f932060198c80991b08c441c4c8b825a1f3a644c29908f1321e2338478990b00d40c88c809907119c23b4c8188d6052263fc4ef18dd12ae255844c98fb1c54395811d0e35142e28584ea98f7014c2764c7988f21a1c317474b804e09443a5806a98ef007c49f4c75891205f459e4c5788ce115462b8c73804a24fa638c1a302b916ae26785aa98df120c25d408d876e) (ReplayFast.packedGroup 6 0x13e423b869d0c3a05040ec81d311d207244734d5188d2237a694c8f7072e14941c5855484a30a5c1284c1b879e0e2c2898c1a91ef146c47b8c7b11d21a340b8889c8a371a34479817511390d861b083630a3607144734d0d83a633fc4734ceb804a2272656c5090a53120c2744001913a14a445a88bb01fe02940008711015a23ba63dc59318f507261b0836303e60722655c3db06ba0f3c5fa8274871b0e2c1c64ca9990a18b4304807e99370b1448d4c7b88be345a63bc4310866139a48fc2c3123d2eb61d48bac85fb0f4417e4c71852a354a5a3c84504b6218a318c4e7038e2d1a09ac481031232043188134988308046544c21803a029c0214c17936629d40ba8aee982b1dcc39f81290f4130160798c1497db30142aa4bcf98262fca59cc3370d9d1d4e2878c408b07170c2c14143804a050a128c02104a104c613f8752805700ac0984529803a14a23eec5db0fb91916119864486ef0eac1bb451b83a6146a251c45909452a4e29f8d8094a30eac67541a1834234323f7ca5108851ede6568442857b016415e449380b2124a137c40504dd1df660b8442878b103c1e24381881a0e022f7c0790bdd1d4e1d48bce8e4b03dc59c471787e630822efc4030bbd19565d282f28263117432a8130819f00b4067470b8e161c3e6138b4a8e170094161809f00d91af635e87530efa04a43db46bd8d7a1c5c096875a8d7b04bc35e470183a2075454946ff88320f9c1cc811481c310cc6a84013826e0014009805301c103c6694815901e2045a37ec45918ed1af63a9812b0e49068e0d18c7a824b1af464f81248d7b326c3bf439189ca1fba1afc3a70afd0b261c886bc81f7101c1af404597ee19ac33083fb0562103412d8d49008a03ec16446fb8a7e175468946f1877a0aa2372c4c90a76169a0f6c53f03d9005e29f85d517b9002e20382530016005c06483788c6f31745f68bf68897156c20682b10c6d111e37286ed02521bc2221c6fb086d05b6655816c887f086c3f044378886111c225843f086e31c237dc6ff07761bb437886fb0dfa04a46c646fb9b121c0437686f1002e002c06586fb02521b9237dc2bf0186110c21b8d0916a612ec385870f061a12643618a3506921bea6c6cb910dc9362e32f8673058e0da62bc836886830eec1a04d8984a6002c00b80c90af90d7e2b5841901e60d7a6c3c17b02b1361642e84cd0ff92dfe2038b7e9b071004212400181560a640004d818776175c2aa471984fe096c345465780ce018c38c42ef84fe096c1588ce10cae0bba3eec7dd04a602323eec3b70fb935fe51780e512ad35f647f815d088207126bdc409176535e62648b1e9aef044c1f18b849aeb1b543378bf69ae70aac1538269051135c618386b4873b17641ce4d6f869a13026b6c19f036d35ae32f82cc8c6f18dc3f04d69811e2dda6b3c53b0b590ab629d823b055935961d48c0a9ac7120c61d875e978b065c69446458a76157c5e286450b5d2c46588820e8be3159c2f882ce99ab008466a4b5f8a4e2d7a6b0c3d319c52d8e12d8b629abf00b413a47dd811a14cc20389930fb92d7e0628b5f027d35762968b7a9ab70f4c5e14095830e00d404a8d5980fa18243164d578906142425f4c798bee00fa34dc46708f21a6c31581890265115e23482970042115c1288133093a31e2262c469098935563a780670e49354e16080a70e8d354622085389a9f149462c4d499a922452179c27f062a0bca6a6c409097227f21bbc0c306ed352e203835d06f614cc0468595005a0b546084d498ce619a45fb4d478b82318202acb9f048a15c41d08055022d33ae1fb8cea986f14fc5ee45bd986e16f26a2c2410fcd350e26785ae96470fec0308b229a8314fc2eb8bdc9a7f101c1f34d3d8a5a14d426f4d3b886214e42aa4d399a7234645a74d3987c60f5419f826905bd34de1de82aa9a1f0be42754cd588a6343a581c0f30ae2091410549eb955a2a6c0c389dc898b13140a449e793d6279c14b893692cf259c581829715f524c6010893099170eec2164c1995e62ad40c48aa08fdf091c04785bf07c20f94182839f02351fb639f85c50e891ca62e287288bcb17942448b4d02bd050e025809d02ea11640a142318fde1efc11887ec96b7145c0db44f596b613d457084f115c52d6e5728aeb09fe2bba5a5c45902ea31ca2c1c4c9063215642c186ab163f19a45b886bb070b0e142d34ac78802335240cc3fd0446206253bcb5b0fc1299e59283ec83df156c10d80ed03dd28760798a1c8f7b1ef42264a1d84822c7a02ac0550b7d1b2e2ad81bb042e1b2a4fec56b044a166a4f8c5590b86169a0d2c5b3034a13aa4cecc1910ce21ac2e1886888ff058c25f415188fe05424c4cb4b049d25ee08f8798824f25ec4c481270e35262608f81210e7d25ee3bf8c8b0e55072e4ce897b131207640e58a1c933b26744f88a7703aa29724f8c1cd03b6299a4cec9f113e6073c4fe498992f628540e98a2c92f707740eb81d1158d05b64ce898902ee05b44bd402988b6077401481409a6b11540a04c5f86920ee4212429b89ee0a6a1c1c49905620ff42648559081e09fc3508be70cd60e0c33086c10d020b3407e8580955f0ce455747658ee604b438a44a382d2128a389c76518be1c4a5f5cd2d17d60d5a699cd331a6a27fc0e68a689a6b075c0e58a1e9a6729e451781d11591))) (q (q (ReplayFast.packedGroup 6 0x1f12441c3f3175914be20385670a5e16623e2c2550f8a110a440c40d198121ce1ae8d3e8f8b0cec17f42cb8636096c16547858b8e31723bdc2b10e2d0b261648b788eb3125c27544a18b8612822f3c43d0bcd08fe2ac8cb1047d1c961028b3f04151c2e2b58605881233ea2fec53f068a16e22fbc3bb084d12865ac821b14ed056e2b285cf0b3503de0ae849302b603dc1f3423582ea1c2a118c231046a08bc11c87c4846b08d43e1444f82b61c940ae41c9877a33da0d2ccaf0d6e2d020a8c2451809045627884a080470e8c0da81a5004602b42278881015a00b444b80e5022a07244558881114a0aac45484ff05321dea08ac881005a225c07280ad114a09a445482990ed5008e0d283a3022a008c0168d268047008c1e780ad07b60b8c63a8001009a0afc04c81511106059c03686010c3e1a9c4474151879e02b41ed82e30132054422744a3995a02240924151804631d4000804d057e09a40a880330946008c02688bf116e23040b3829900da17fc61044a381ca03fc0358c790c01054645c88e111c6039407f82990eb104560d283a3015a113c0168115015a072405681510946039407f87568947230c16188be82a322341618890822b0e8c1e781a5015a113c0168005036a109c0a88125010e1e6c251811502ce000208ac3df024a03fc0818115117a07d46c344a381fe22da0a8c151015a0d741558273086606bc59e4151815a113c00d80990002013403685fd05ce0542227c2ab1955054604c80ad00020724445804d089e220c448802500da18142f68150889f026400080ad11160724026801d00da1804302861f0bee17b422788cd079e109c15584a311a1113e04c835d02a2113c47244a385321e12227c033008624fc147844f04e505460a884a303d221ca445c1c903021a32442c16702d623223f0c43119490a960c48626834b02b41d18885111a246c1ed83cf05be0a940d288e71075069605683a3110a223448d81b50fc20f6c1e782df054a109c1ae81a51116228c4738840914702b444688a311cf0a5c49148a39146237e58387c6914702b404480870fe220f42668927035e358a445c86104b6210a442c3a3036a02b41ed83cf05be0a942138785110a222c14c891c910b0a54149888e8fc302b41ed83cf05be0a9421388a51102228c14a87859076210418f88428ecb105c20a84ea8d0b10241714627803a189a291cc0f0fed068609b81a10a45194e2028bb28b63100c5f0456f867232da226c5c9089915b65ed80cc830b2ad40c28aa088ef0ecc5ed444d863e299c3f04345868a1d9c6b083450ca604ac411434587a6338c1a2435f845e1d821a2c78511be15c42b681c30aca08a4329847707ca155c1e983450b6230a41af87730f9e2d7c08a844d10bd0d7e61485c102560d7c3ae8771022a11361db80df0a9e2f6a1a2c5710ada070c32984770f0a086c2b2822911be06ec47d88fd0a7e03b41fe856f0aae2b24092844d0256172420e87650eea2afc5be834506761d843b6876f045e0ac43428ba0889b06ec10d87090e0a1dcc0608b5f142a217c1db88850aaa11345608375157a34bc4a582971081237e32987631ac204ac40848c598c2033245dc0c701821dc23f2c0050fc922d663e8129023e1d7244ec3b711091e162b883d30f0a338c41948858a6a15523c2c653025615c43b446a599f2102a34fc6770f31194e3ab83d319c61e843c984770ae21e5c10b8565045215b4092812f0e361e540e181bb16be1e7c3298ac90b9206d43d146538b62153c329469d818a1e7a329c3e507a60454627839317b511de2b284770f49188608f87428a3704743e9447788ee15943bb4477825615946b0886888b714940ef44258bae31821b1c18703162a7a1b0c4990f0906960d28c9b1249008e0128023116d07261ae839507160aac66741a58582247a067c0c50e79000646288f100022214052889c8003221400f83610c4617e430180cf0392058c1b188ef084a23d40d2850f051e227400082bf00da012c45a80ad183d0006442829711da0a3c1ae8d5f117603940004425910a007c22a83610c4617e4312868706c623bc23381a50a3623cc278847686c70a640d2c0430066237a067c885003e07240d381af06c223c446f8623006611a42fc80cf11de0a64610889c819f109400f83610c4a1a1c31185f908aa116c1ae83630c4223cc0d2829711da2274052803f01ca033c45d41a587be0f741ed83cf08f2010c27880a111ea22d417c81a50dfe0032212c01f06c2189434386230bf211541e7838b11f2109423b84fd11e6188644e851b014a010a28dc35d051e0a5c47682d9199d116e00f84ef183623cc22c88f106c21894343845b0a1a145c47a88ef08ce322222dc8f1183623cc22c84ef079e0e2c212850f190623d21b0c1c902c624fc22a88f0839333ac47b88f106c207240db8183110a237c09986290c3a343469a41c9839234a41e7838b0a2e109a1b0cd29113a1a340ba83610a2623ca1b0c1c9113a0d841c5817511e62e4404b43619a521a3428d889c8393221447b845b003e072468681410aee188435283608a3705d40b888f30b1e23a20e4c51b1a5223c428985e3012e0afc0e488ed1aa223dc22d869d0ca61a7c23d829711091a7666a8884839334a4289809719d6354447b845b07ba0e5c23082d9097a23bc24188f50b7e) (ReplayFast.packedGroup 6 0x81c4e08bdb18b200b43858b150a96037c1068c1105f60af2400c3c516a630523ffc7ff099613243fa47ff90b2133c3fc47c582521caa372c0c3145d169e5b886e4878b0b4434683c5025206bc39f456f86260f0a1e2c3c50f821f4c3ea855900721f34094872b0ade1f2454d87d109ae33143e5456f8f8204a43958559007233643e643c587760f1440a881707fa15640948731155e2e44684880d1016204c18684c909322c7c2b743c3876214ec1e143c5877603041e083c5019a169c43181290e862abc5c88d0910b62144436830d09921b0c4228349144a28dc1148bcb09d5169e1e085590072033406083bb1042310c41881290e7a2abc5c88d0917962154425886109d61ffc1868383100228da1e2c3c10b4e0eec41380d70a7604a43a18aaf17223424669885b10a221b442283b10789169e1e0855907fa0ffc0948b350a861f1440e8b370e661ce429d849909ae160439d86bf06662dc42d38521098e2c74397481d903a1cdc41d8aaf107a135e18684d6903b15641fe881d155e1ccc39c8c4309321cd42c086bf16e22fbc290822d0e5e023c629481d8ab20ff4260830706a21fbc40f8849093216043608c430da220bc2908bcb0fe91fbe1d8855909920e0c13f88c110391f1625588250e82213c5578cd31796216442182ad0ff1150e1ff8b350ab20eec2098cd90e661d0429d8c430e6a03cc2a187370762130456383070e760f0e264827f07850f061dd88710f8a219409f852716ba04a4362874507822e446848853093221ba3e2c3ff10e20ff41dd8829153621bc0948c6109821d1419c834310ba214c3e28229107203b40dd844b11f6349462c47c590e221bc42983ff166e211c42e827f17961ff4266868b04b2153c657464b82521cc2168c2d116a61dca298c81110be031c11284b10bb62db45788597145e21342988c2315be0b144db457f899e0c3c03c8c6a85a30b4434644778ab615fa168c2d10ee611dc2684563906e2054621882685fb2f84142833305f911de3b387770ec61de43ae83fd0ab209045bb8c4f00e6023c3b784770ee2149c60e8b5107521afc3b58b710cc61b943ba447787fa0ffc2608477166a0c1c292877516a21e0c35f42d18ee60b4426844ab902612ac41a44d18ed21d8c3b38c430ef10b463ae80f30eee1d8c3b087670ef20ff41dd853b047615645ca86d10d8216045a884950a4a149c3b883ff17b62cd4627877509320b443b641f1888602243e287ee8293052432584d0829b158c0a681f0828b156440c40dd828a0372583c2c515e1037606e81e691eb0fdc1fd884a91470d2415147bd865e0acc3de411588a2045211ac04b04691d4e05687528d4f15c447a42c98ba60b2226ac01f0d4d0dde1fb837689a72fcc26984d51a3e110c5aa4637833e02b45d74045861201121d6c3ad0c6d025602780948be317c42cb4039875600e21c1c5c30705015607980548107133c04147db85621f6a12bc25504ae228a447c53306f6101c2ed8b930ad6223c2ca4abd8baa14fc44e852d16f622ea168ccaf09820ffc1ae841305a231041f381f703012a6e2f08c6094ef0d1426c49278a660edc29f85cf0aa9236629f85d5117633dc44e8d5c8fb70c243ed4205840a2f64105489186f617746c489268a8736242a147bd8482023c44882fe8a872d3c67383bb067a09945c0852d1a06083a26fc54309bd083e1ae826f080a2cb43de4207876e0d742b584070a660f9c62c88d9041e2c4411282068b57133c6ba85aa94cf0d7466e874c93830dec493cce712470dec299840706ba1064079856b124616642ca82250c66223c135492582da1a3235cc4990d71248e20c80f30ad6352a48fc33f1a05247631984bc91df23bc21342ef87520c2417747e9899235221edc40d17f50f3e1e783db05c912ae621882485c32f2c092426789560b8417182670fd1246e66b8ccc920b03cc1208bc091fb16ac44086d086db24141b644ab896e12aa33ac27f061219d245cc313117123e658781c48233091c1c8808f0742046247bc24516311f9e5ee824507421f9a47ac24501e6083a479c5d50a7e2f7409248e9887a23a226fc4e50886137a478ca9b09fa2a72477c3d5022523b61de855491d3110427448e789722eea472c08916c121ee1a18d8290072d4c09246b9863e14122b7c6bf0b010bce2eb84e50ade0f845f8408380f20bca01dc083007510fe1228c5287030c3421f84cd07011aae28286ab0d5a19a436086b905e10e061c086be90030d2441f47ff9006200443d84cb0ffd238e199842c90ff0ce46454803900621fa1c1c30d0705200626784c91001121629f8c6d09092386651835291b30f841f1820891a30f441f085989187019c6644655899e01e432a48c18a760f0a363c8190d8e235a45fcd1b17e11a961f7855b042e1a9245ec12b0ee122ee1a28b42917301ec1fa48a98b8e1482385c2250e15228e182844291230e7c3f3469d97a22c0a31fc63f0d3a29c40bb89868d3b05cc0ba89ae8c7f2704543817115d10af615e8c408af7156429d80db047a2da436886d30d8218fc2bd8c4d0b010f0e5f383c30c15135e264855907f212641588b1f0cbe1afc46c433b91761a743ab421b900e205410d879284c7135c044833b0602098c1f18d14911f12b4257808d171600b45e68c10911b00cc2348c48911715ac10647c584ae)) (q (ReplayFast.packedGroup 6 0x117c3548ab502ce29e2034c603014a01a21dcc9b712ae029438d429f8096026c034424d98ea278a11ecb27110508c617c8b32830b213442f825b1081032e435823d104501de03b80cb1a121c6c3cd81b10309032e06581b500ed032e36381b100ef01dc3d080cb186a318414f8aaf049a08c40d48b5306c10a7e3d687a90f6a096c56f8d5f1afe1d6a143c087048e3092126c0cb186a31841268542846f33b43d341858d021a320a1c7970f4e08cc3ca40cb8f46032c0a1864b077210a45bc83d3030a1e6c38d87a70f3a160c3d24185848e30940cf85ba8287023c11b407980f21e72088c7970f1608bc3ca40cf9a622bb2065c7a3030a192c11883b9085210b45bc83d307aa032c3c580cf17ca16e2067c23102222bcc067879a822313343ce40cf8222245c48c85b507460a1c14f8cad15be2c1c4db40cb98c2278c089878b0742037c2db8aa1030e2ad42768cbf000a26dc53c8af1019602740a18a2f019e1c420c2c2370856092c56a878b09b22bcc0d1818489b31e2c26587a6885708dc26c8c610ac610ac20185428ac7136463082f90592150a26cc3b911c508de63089e3123608dc38f87110e7a1c7412d8adf1abe35fa11bc09d136d08c62758af302471b3426484cb0f1d01de2b180770462342409142318ac608c453b874880ef158c3c08231046e0eec6ad84d880eb1b9403b807500f61cea372c72b0f9601e43df4237846e1b923a4c2370f9d158e4018562849b34742998793019a0cec5174237849a08dc56a46e58faa09343e18c9115a91b363dd8791099a1eca124c167136d08c6118824915a91b1e3c387ab0e461a0603189b68c971d241a88ae68ac704941c28c3518c2150e3cd87a50f461e7c3cc849904b62bc46678ade893f0fe468043c18f9212643e943858efe048e091871a86c3025c57883610f121eb424f87b886c30d84346849d0f5d0d8624d836086d7114426242ed87f60ff442842d58ab20daa168cc990f910a4615884c9061a0a4215ec30d163d0a4620786810cd61b441c282ec840f1cac03087c882db05b41e08207041a05b415e80c1145e0334074829118c21f940b189b700ce213416884a714f2059c0d5815d15690b46578817514f10a460608a2f019a318460a416d81d205b42ee881082db03a4106820705a20334203835d0fca058c04685330bb60edc0168c591a32231c0b6858508c20a420b6c163162a1674248816c85a3081c15e820d01d2030416885dd0bb621ac43382d50b1228b44f981d303561fdc41180d70a76148411d86cc85ab030438442d181d2177460a429185aa0b42074c0e905220f0610682bd1022318406686e5101d03a610382bd041a0a440608a2f118a033448b891902c621a443583fd0ab20f04433849b10322bc436480970c2629e4202826f097a247424480e9156a059c0824291857a081c10682910bc60f060da8c1485230a441e08563019a203c06183bb0bc22e442a1456387820a4440a816307661784409849b1722202c04b84ab80ce26c21e0c64b05230a4406680c1077617842a183c1172212ac3a2811f0fa90f061e087e30955150e0b1884b0d8d12ae09487430a961cf2148c3ff052222443e285e10ac612ac094854310522cdc40e489185220ffc54d84d1023a17dc59b8cd90fa61f4418383390f8e1fbc3e547c58522058c2f087c519b22abc5e5884b012e1ffc2758aee8f8b1784079816307fe0d74209882904de24740b681b702ae2cf45bb470993e628a40ba897485230f0417a420d85220834103860d82c608aa2a5c55900710bd608e87d48523081c0b1822704560af406087c510d61c24411853b023a1f3c60a82911382217c0668bcb0fee08ec51881f503e6284c50f82f5082329140e989fe85eb0fdc292859314a228fc0b784108523081c15e87c510d6208c08e87cf182a035c29d840f02c608ac113858b0b22176c43385530a960bd442f835907562f2c3fb85210da21b4c593860d07120ddc20f827d04b20a44154884085eb04743e780f3083214ec2b5835d06f621cc5ed82af016630c41d187f704fa08ec265811300e6022417a88568f8b058c5a9822a89a304743e242bd857a1dca208c6730cfa2dc430a8a1708210af63bc820709a22d4c15e42fb890e2ff215ec2fb02c608ac4148d0907760af43b1482982c620a444842fb87762e4417d44d18ef2134410348919002025c4d8884b9096126c24e8850909721b424f884e90530d042f08801136d13460b1875d0ec613443b880cd06762d4c3bb822b183a28bc1d485e10ed61dd433b849b0d8f025c51444d187fe20a43bb84c1166a0c1c3ba85590d8e132c26487610ede023c5bb84d09053224426848219086096c427480180be019c39c453194ea26cc0b38ab085a318cc25f4207840e04743b98b5305a10bee08f871485a3081c3b187790a620eec15e811f05f634243a18c2f05a115ee68487148a630eec2f082bc878b34243a142fb9a121cca168c34117561b446308d09164e1cf439b87390a4e220a15ec7770ece1dd41fe857b023e126438a8b910ed9081e1e28207041b2d4c40842078d1a0f1416880c116a61f3c400886b0e12208c6218833044a28743fb8207019a217c2988a2f10ce153c26585210e1628ac368884d09d62c9c3eb89151081081e50e822501e615ac20c835d080e0edc1bd808d0a66) (q (ReplayFast.packedGroup 6 0x1a3431f84fd136229cc4a9818f0f521bf40fe874b01921c2407280ff03a21d520c7c4fd0a46189c2cb8533051e0a5c5fc8ada829300940d7868d036a219c0a480ad083a192a0a4c0250d0206d40d581af01321fe4346863f0d9a1ea4247825f18ca1bf4002805704021c9c346889b0926052448789b112a603dc00e888d051e0a6414b8ae315b60b5c13a88730f4612ac42741498e4e1a3444d8493031e068c0ba801d1192223407b828f05320a5c31b814914d9068e393868d1136124c44f897f01ee007c446828f05320a5c31b89ab02930b5c13a887310950096340814908f214043a48025019f033c0d140258e9206640db81630a02187c57489b113be29cc393802518e6188c30185f90a32254a30fc749033206dc0b1850109fa27744d78a711696009431186030bf2254428cc04b0136348c036828f057e0d5a262c565189511e60a486bc83ff0a3c1ab41498d0206c40a48ae903fe2f1445781ad136211e430f812711ee2444487849318822cf421985190d1a13bc5398727004a254c052888d051e0a5c56d82d7100209cc203809088f31a3439786e50cae017c5b7878c83ff277c4d881b10d1a06b42778a730e4e00944a9809b0e5e223436682990a1e2b8a0a4c1ad03621a0427784c5115e14645e28b3d0866014c59788af09261a3431f889b182e11a4393818f0066052437e81fd03fe1d2c09388f708f202944bf889f003e0f9c35b8c551a691ade0e881d312ea26d41b980cc88f31c9c44d86b702ea0074464888d07ce0a3c14b8a6d05ae09cc400840708f11ade393889b12fe227c00f83e7111a0a3c14b89ab05ae09cc35b83710e12072c0728712898b06c434684ef0c7e1c9c0c784c50a1e18dc0538299111a007c00e897e898b1c3c01a87270d9a13122d2cb451829029e05389ad0136276a053c0a7014625b223ec9db030e2aaa0c7c93d02ea24ba0a4c47d0b4a063c0a447118e2225b4050892e8f53063c0c68c17115e1c3a055c0ab125d1e4629f8bf1033a16e23c7c3d317bd12ae42584aa8227044c092478986761d8a3c3c7fd0b8e1fda3c0c41d10cd1d6e5f9819d17111d3e20e8c148e972b0c4d2817514b90ee669683b917d516de29f85b68e931d1c279cae909e62baa3a3c4f709fa2bba280c50115c613f457045018a02140c57446e58dca01c2394cadd152e06444ec409f929e24bc04f89348c3f2bbc54e818f15a50a5630f8a9885270a4c56c829912990a4e149829512a11c9e228845514e51c7620e87f68e23027405289348d471a8c4c84189936626440c489948e1f277c4b68175139d1bf65358ad30df705d44d446cd8d461b340ba8aef0322277a2dbc5b71a26346a372c6fb117d135622a8c5509a91b3653a8191139d1b1e4c88175148d1a8e4d9819112d91a060c089248c972b8c31bca6f02ea26b21b1c363153e2a540c589d286c718dc1b1818913c118de558819113a9187e572819113b518063ba85c30eed17a63d285bb8f4e170c3d145b598c214e2276c43d08de34ea246c7450b861d0a08dcbb5023511ae3f68742829311ac0a444798e461ca43934453803a010a1dcc48d0aa90d8642888530b8a213214fc34517e102463d087a50b8a1e9a03bc38f0aa901c664a87fa80df0a3c13b406b81320242024c04912ad01a6241850902fa066465d80f70ad615c463b84bc809329e40248ab5136e059c1dc8aec8093012463a89e300ee26da024ca7900d201ac57889b7004a05d415f8b4b0c46180c14f806f00e22ad4024804b033213b44f18453019f066428786370462343c2378bdc80d7033c53c836100d6278c63a8c6880d729e455080cf15e601a415f806a80ef2bb403482bf12ae026c03b82991a620b64573406b936e0934012809d00d50d8653c8069057e2bb422a8361156a26dc22cc29f184e31ca1dcc069057e13543118603053e26da1b0ca7915da11540678af318ea278c5508c850c52187463989b6819f033c5788a79069b05d44db40cf95e22bb40678af2853f009443a40cf80d20afc08a86a30c3e29e45a589b680d732142f4806a80ef00740258d230bfe01aa034caed12ae01a457389b7014e0a7c1268a7905320ee41618adf08c211e2034c95714f2007c14f8515136e01dc147806902c6059c23c82cf156a117c63a8af515da278c69185f50c3a34d40148b8f130628ba03bc29f136e093428a895714f201dc20d835701322bb4161816302ce025c55a86a9019e1e62161c01f1926135214fcaf1136e0a7c57382c30f350a7e4db8957003a2bc403b8a7902ea11641b0834d015a278c387829e88b326dc22c8af08b072a8c62e45638a0e1d7a2a1c4f1190d11e653c895702c6059c6ab8ab515e631d435489e309de2bb422a84671a46311423c445994f205d44ab801d051e01dc20d845915ce2bb426a86230c060a7c4f1875315e613c462b445994f205d422c8957003a029c16180710c02187c49f445381522b9a034c24d15da1354034862287730a4c16084530e950d86277895706c22b9c2878af315da119c228895714f205d462a86fc86c3029c1618361036a1d1a1b0c29915d90936026804b049a2ad21a6c41b06ae2b9c05382c30e9e0c943a3407780ee1e82067c993019d01de1dc8077069a322a03bc07706c206bc1dc44d980c61eb2215c0a5136d0d861b084030ad616644db868d0b36) (ReplayFast.packedGroup 6 0x1e9401c813f0cfa167c61787950f3200f420f42eb8f4e00e410887a50f26152c161cc610f3d0b061b280c30f110af61ed873a854b09fc344403f807e21b214fcc6110c90a5642385c310890a4e200803917a909ee300877884eb170c3d3419b833606da0c5c7e30315095e08f87c884a70fe448a871716ba0f1c3628580807f21c4431884510b61fa44284025804a00fa126c0c5147902fe3ff8d848073175c12687a70eae1e4c2f087a30b8208442ee83bb0f4a156401c879f098202fc5c883390f36135c3ce40bf8b821d5c3c985dd0f4a156401c879f07fe0eec3d1871b0f2a035c129879d158e2f843cd8799026a0ec401e86c90a9e183c05f425389820c1c2ac84d707861a7c3cd424d8b82106c10885d7041908de28d877683fb0bd43bc407f80fe1d120c5c77f0f361e9c5578499093e15643ce8237057a1afa0a7c6610d82334209ac499093d02fe05f8b40814f0fcc5b1406d80da1d0a03fc1290ef101b63bb81290f4901263e587d5099e1efa012c02502d2059c4e2403f956e267c0ba8a56804b2a2c0b7898a803f01c44ab842b00e229e40388957004a00fc63a8aa100da30645798c810c5a17e40248ae700662ad400f807f008607f43a0406d80e201245738957006600fc0128aed0532029c3a0873f1ada0c7c0b189b7049a007403685ff08a5029e038802518ea2ad453c807f835e0924346404980e2255c012803f18ea2ad402480ad136e1cfc12683f115da01fc57982a5026a34c416c880080ff02b43a0830700e6125426382f90ea635b439d84b90d561d0a01fc071154201c44ab89e315da01fc01f8af280ff01c44f18957004a01fc57380a7156a05f40cc80af036d029e14c8071030e189c4db407f80e2278c0248919122e00944db824d00fe060c0c6818715aa2ad40a7817d00d21a340db82db00ce1aa46b1884d08c231dc19a81211a621f9c3e3407f80e2255c04d8033004a04cc313862d051e34c430482d900fe0ba41a7403f80e2009402489b7003a026c12681910066320431685f90c12029c01f411585260a7a087ca75139e062c52640cb93aa059c4e740ab84ae24ba04fc93d127207444a5407180e2027c2848024813f02ac0128071013e032c08780a90229043e0cf8025090606bc25e84310945032e0cf8483015a0be43a984e906aa0b6423886f0813f032c055853f004a01c40878253013e0452129c483035606bc04b84bd086231b4656838f0d61043e03880ab004a043c38881158e82045439f410f890606ac0d7827481ff219c0c787a28157032c038802506c6043c63a8253036e12e43a981b702c603fa054c2c1015202aa07fc927019a1d3c57089ad14de2aac4a78a25009a029407f82c284a700940878c75035e02b43468999083a0a54433410f84a600941b1810f036e05f404f872f05d61d02129c071004a0d8c08781b709720d4c06584e109720d5c25a853f07722fac067837b04a609ec29580091615043e05780cb00e206bc087836118c9043e0388025035e0d8c1b38d63019615942048599090613a423785b905a611c434684170aa212ac09283a3021e0f9a1b3c1af019601c401283311aae1594012845f0b320f5429f8c6d0726044a1b1c75b01950d8634e812485d727ac281847d153109d604b84bd066230ea0d1caa9141a0d9c55940cf8a7e23b2065c1a3004a01c40678c75033e13ac6878275035e02243468999049e107410080cb0f9d09d60d18478831306242d240cf80e2068c012848305d6139c23884eb04ea06bc067427584ea06da175c1a30356033e38880ce858326b4052894e853f2b844a7829715ad0a56281823484eb2d843f04257928e059c49e4209955a059c53841a3804a14240384181876e14b42aa4071853e01c203bc48906c632ea038c071133a01dc0c0802518ea095c0be8071091204dc17581ab16ea32ec00880570ad607141048989074209d203bc181004a31d40be8071091204dc4ce80cf05d6095c012809f034612cc16c8077161a2e2c2a88d2f08e60a2c1aa40cf9a0a1cfa038c1b5004a14540c08c7500e212bc04f846a80e3033c0128181091214540be8c75098611840d6836100e21a8c14a82c10e5112b6496812484eb0e4c1cf82750aa9033e01284b1095a060409b851518ea1f740d681b509262dd4180800504f6027c15380cf0e5e1a8c14a8c710e510d8e2b580f6831304bc60a4181831206d40d781ab03021a341b180ad0a62266427d878083130a7c0c4847880ef129c2598b0d171601dc23944ab8002221444f41a391c2068c1e883e1169111e660a86bd1a0a171c09687a685d714ac2f841a3897e121c470418983621a3401285151332062401281ad03621a3428a871d133106260d1818884eb11cc5aa423594e226bc0b38aac840329ac55381671351068e20e80a90e7d06063fc852317e61e1a08ac5c90e85029e08e807c813f029c04f40cf929e255449a809f05d61cea012c02512ae00944db8aed00922a845788a7902ea2d2c3468625036206bc0c085ed0d0e068c69089e315ce033c57984f1022a01843a041fd864a1cfa0d1cb4b0c4617e43018175003e08d428c8ae6831f04ac3ba414982561c52012c025153a063c0d78148831f00940c788f10d79063e0128a9d03620526363868c804b009404c81b5035606bc34081490e92097c6328011000a))))) (q (q (q (ReplayFast.packedGroup 6 0x9562eb8c8a83e3110c59c82550886111c26d877d03e21bd2146c8311056096c41640d387de034a145c867093a2132109c21d04261e5a141c2b70d090a06032816c84e309c44b4817713a109c60b9817112dd052e202814a84db099419f82a684cf09941b3410b81d6042a131cd25172e070a12ec42906a1083611d857e8237046c1cf828d0b51046e338830507c6046a0fec2110419023e2548b8b0aa9002e1ae83b7080e14cc046837b0a5e002c2cc859717b6339c0168b0b07ae12e460880b3011d071e17f83010516071a0f5c07102d903a611080e883430c5c1958720829b29ac0e88aba829709945c08367067e14b41334147899627c2096c1e9044e33bc03840b1811235da047c54117a5019620d8065029102061ae865280cb04ac1ad80810b8230dc1ad80810b821d9c37586e7083e0fc420d83a507b61da407682150376068419d8771025a0e9c3b78263011e33942fe81470eea1d843b68c8d045a1dac48a86730cf219f432186650c2a07ac589814d020a052c1e3856100ca1c5c12e84fd16d60e1c14082830162000a0d0c35b0102106c49383a4825b1d9c3b481bb042a106c1ed83a50b820d141f8833b0ee20e9c5f884c7028e1dac6a4812d0ed9051e22d80ce825b1d9c3b481bb0b82116c473408182560d6c29f841f0dd21bb43b3808101120e443b0812d124e0d7c3bb8775028e10fc3b4414787e2156c1178ba10c8e1f5c34a8912825b0d6c29f80810722022420f8099020e0cec3b880cd074e10fc3b087670dda14fc1a28769037611dc3bb85cf17122fcc4e68a1f09c2070c0e08d25086a004450581a1028e0254509408186b614fc37486ed025a0d7c3ba81fd170e131c12280f30ede0d1420c83f107262e7c629808100e609c43b683ad0ed609b46284271898e1dbc3ba831706ba1014138848b07ce13a4157836705e21dac334868f17350d7e1db88d883fb0d6c09689270eee1da420f8767037603b41148221076e1dbc29f83f103fa1db4202837d06be06ec11685b30d96353c564435f924e08a43b483b70ece1bb43748c4f03822f6c55d8d3d06bd0df60dd80ed04420d142df822d048e1b2c3b08525099a3164562412d883e0d6c1f8833b0ee20e9c1be8bb9002e1ddc3ba85270fb204b21bec0cd0ee20cec3b38769042a06ec23b87770b9e1acc5f98a2f143e089c0e1843d088206cc27441fd83fa0df4226435b836a0d6a20fc12b0ec50f6e34682270787087403843a5845201c410d8221071f085441b435b82561d8c3bc83c306b61d9c62183930ed10d6e3ba83c30ef21d8c1f8876109960e3c3b38c430a421da436886d50dae03cc360866f0d2a04b45cd83a50ed6107c3bb84071a0e14cc3b68bdb07b60d6a20fc22116a204d42928c66883b14ec11d8d42881735f439243f38b8e214a1edc073011230fc3b7412d973604b21e1c7750b8e1de21c7c3f10eea1d843b387790ee222a429d84cb04760e9c1c743b98b8e20e21c9c41b179605221c7c6d716e61a54192812c82630ff40984383861a35e205fc4ef017d0e061d485ea827f0c2409f4189813206221b6c4510a8505162e1814486cf0ef448f41818a7a06021b1c0390bbd068624781a086c315d458840558832015207dc0fb12450d2e2e184d685eb172435c40718b8201c2176c5c70fa904b662e876d025a1daa15eccf10de504b6096840b0e2a0c5c5cc876e853f03b42ad83fd070105260c481490e350a4e09087d284a700e409241fd87f2112a0f6c75d0fa21f343e586c30f8d00e65a9803880c31cc401fc1290ec500e60fe803f053e0a4c01c8229057a30dc0f685fd045a0eec2428c6104a60184075811d0eea1d9c3b080db0c2e322c175c3390edd0186066875d0fa21f043e680c1078228fc61a8c8b0672018215ec03f03fa08a46a088b4811f091c272808f0b790a7e0fe829f057a1d7408f857a857b3424268429f807e0d1401c8d41053e08a2115c75b036d07f65a981fd035e08aa152c27d069507f65a981fc853f2fc428786b483fb00e401f8229186e0e1209fc25b07e60a92098c55b01da1a0a01fcb53007d01863e887cb02621f1a01fc13f052600e401f885303fa0a7c3bc807f155e30d4684885d108e1b0c437403f852604fc176803908360844106803f00c20d9c30082bd18c2062a15ec2f50a4e08da030c03f027e342403042538f9204743b64061852600e4129806118c20baa030c66305da0d641b0855900c21cac398873701d6031c48a867316720af2030cb3900c20d941b18527023e322c3e587c705a20c1c6b24363823e1f021b0c6210fa500fe09f821108360834149803906c20d8c5578c3519163184183803f0c010d8e09f8211083608341b0836305850d9e40a85c310250d8e094860086c306c411542578e6e04a43b5425384ae1ce201fc361007e215441f88630706218201fc361018600fc2ac83630b86126409a82530d7e206c2d3883c86c70eac1ac840f104a208442188590a76035c616837686c3213c41d88511092170c3f741358b8604d217ac3ab023a030c3e987d10b860db2175c73d023e1f320c5c8630b86218209fcb530f4e04fc14982110f361e9468487a30b76062c09a86bf16e22eac3ca42c7856209fc184867f0cbe0b1a09fcb53027d029e1d480a6827f04fc3ab42c3891a1d0209fc2eb0e3617a401c82c30f26) (ReplayFast.packedGroup 6 0x173418383370e6e149439e85690db21b6c39d83a91106302c1ac86070ce619e4334865d0fb62fdc67080310096168c267801d05ba01f406c8ba88963142425842ab872a0e2c19f82aa8b4f01944348811180e217a0b2c1651131128e2d38a4f02e2128a2d3c20102d6128a298c53102ce05ac4f94531941a05c44f7432b863e0cac38f44a38402265c0b2898088d7236c46e83e6878f14c41e3816b0b4d092612484a314b605c423545a782ca262a072c9f301ca24f225bc575024d043663b84b681e329ec4dc817115a5004e24980f1002611dc08644e189fe13e42dd41a189c2068418c87b089c3068439140cb819616a21a8c58509c108d611a835102d6169a2dec45f096d16ee4e28aef02e22a2a2dcc90f115605c446945b788260d741ff81588b5325ac4b4816512d9169e0b289868b2700e420185928b4b124c6208158894709244d141598926128c5a6815886a30d444cd459f84e21c3a2c9c35b0b3500fe01f87928b071e4c01f803b1a121cc22c0c915173a0b2a262c5cf098911662eb8bf087eb059c22c42f18b920bc21f8c24507e1034e2e280d286130c243bd421f843a087a189c31307e9159e2e884d319e50b1e20682c68247048c0054449877600e41c38597177a159c22444e590e213943d3407980f21e2a297c223043a2052272c0e9102d12063cd822110a10e1607487c082a722d41c2404f8902013c0a9426781e6089a107c2670a5e34e41074483890613920e4c451039115ee109880704321e4a2bcc82300ca1e522bac73f00ca1c6a2b4c73d0e6e096c39c4391847a164c2c783908ac711342aa4561871631ec2aa4545917a217a17bc41505ed0e461c88a690a8a2b3a2a1c543150629840ea89f68a87150c56581d1147115160ee8a1e8a8300e44118833047a15043b9863d10d5150e0e981dd143110de043814886430c8439f832310cd0c86190831f0e810486090879c848710dc121454180721e82090c1210f9514f6185884d061a215a185c4ef061514de29b885706321cfa29bc32b062e1cea297c52d17010c2e18583171091148e433830b109d146601c814886bf14fc600423d807200ee01d8810827f2fdc09f866b0af208f201dc03b0f8201943c9403b820e0d7a00cc447007600621b0c36101ed143e67a87a0883f107c3d245038f2a1e9c3ab8793171a1e5a20fc06510d10a4e66f87c8831f21a4032829280171e8c0c7800a808b1774022416382c6107a1adc16306b514060b186108297052c34644e998721a32096c16302590f6e0b183da8817058c205419b82c6066a115c163045501de0b1807689cb058c2db44c5898a1a32271c1630ac513860b1891c89b7241434644d982c62dd226bcc4b0d1913460b187e081ef058c07b44c399ca1a32227c163089d03c60b180f0897f058c2f244bd8c621a3225cc1631ac512de0b1875e896b058c6ab44b182c635b2257cd4d0d1912a60b18b5a894b2874346449182c61242251c1631a35124e0b18492893f058c47f436386c61a32246c16319750b3e0b182ce877f058c1df448b82c63192241c1631549097e0b1825e88fb058c457447982c62f5a23bc163165d05fe0bf868c844b0894346417d82fa1a320bdc17b0d1905660b18158836f058c0db41b383661a320d8c1b10d1906a60d4868c812f058c04b415f82c6057a0aec16302b911ce25b868c88df058c25e422782c6089a0d3c1a70d1905560aa868c879b1814346426b89721a32005c00b011f1e8c0948774808b1a5c1ff83b300720dec299808d008a0e1c2cb802d0ad20b64608808f04d5011601c89930a6e32ba005c8670016170417a874110de01146308860808b1f442e08c3510860ea4557885904fe30cc42782b10f460fdc207835916a621b42ac80450b461ffc5e58835104a1dd407680d707990bd63d180c1823a1dd2005c7410eea219c1dd80390f46204c0b680c105ea0854110868d106a21b420185dd0d6a317c43d800b13fa0c1c19c8843109e218424a877b10b111ae0388ab488b7278c2d989d683e301c45784141994e05020a5c1f10295023e0f8808e823707c408d445383e2223a228c1f11579083e0f8820e889b07c45c5444b83e22f3a224c1f10949111e0f88bb4888707c4609444183e22f2221cc1f10c9910de0f88544885707c4586401983e20062214c249156a268c0b88a5a875b192c1d6817302ee2612064c0c9019a00b45bf421f843e1e9220fc25f0d010c46188884110ae0c4c433414982923052208ccfd1a161cfa1f8cc4f038a1a9a086cc530dfe043458443c794ae05c44cf4249878e059412443c794f205ac4c7434d869a29e44c78177151d0d361e3834d15e10f1e0b9817113910eb653f817113750e9614b862682df2964546816f13190e4e46688cf07cd017e6aa805f09b10e1e01c84e2857b14fc125401589621a32004c009002a04e603286ee802b0af4004c705002a175c00440d18a2a1a0200ac6f70e0a00e409b81390dde005437980090b820a0411082150e1a1be4079888a80131bdc6308008802b1bbc08e86e8801300e400a8009027203441c381ca87231c042084387889210e45a9853886fb1c2c346420d8a7608321b3c43118b50d7e20d8d1086b715ac68d435182e2294a17ac21d02d90bc62c182f4856f139416441af835e1a320f8c43703e2111c22183390f6e)) (q (ReplayFast.packedGroup 6 0x163c2c88039042217042ed85cf001612740928bcb05021e6c66384eb02460092033c58f0b0e16442c5823d012a146411380b703f2240c0d581d500cd02de11e80950b1e162c06e810503a6269c05b80cd01920dbc04641d59256074c48040958a32163c0ea8a55044e2a1c01c8099024a041c5e585db0b9e002c5248469012a2744056808909d6077a0eac2270b1e234c46a85870b2200e403382e10291061e0c383a483a307540f08acd03a228f20f0c1dd03a6286a0eaca8d13f6075453241df83be13fc27c8a8a83bf29fc2788a80837f15ec03841bd804e20ca0bfc3430d2d05be3ab80650ee503760b780dd02ce05d455c40df81be15b20bccc4f024904f619780270a1504ee001816c825b14bc10f8792820b04140b38ab903ba2842082c0dd03ba25e40b4897281bb26840b489c680bb01742e380030f4d031e3168609191d019e0fa81f903f60d8202ec7a1000713bc0c5899d00ce0a1c408812d0a66217c29287070e0621ac41181790fee132c3b9823b0a76087406383f706b2103c1d58a5101ae077c339867d037a06fc31d8b710cfe18e430a80dd03ce16bc23681e10796157409e813b020a0174001417984f6062c14387cf025a20441e1826707b6090408b818b050e09ec21b87ce825b062c058c1af0291019e143818b0ee6019c13d87cf025206bc2ba4067843208b40c582870e0a09ec3e784ef133a170424e812d00ce20cc07d885f01620ef43b98217108102c60c5828701620f0c40840b183160a1c2e084ef133a1c1413d87cf025a20cc07d885f043208b4033849d02fe21ac108823d018e1604420828d0c6a190441185550a760e843b980cd1862035c3fb8149099608ec58480b102f2079459881d314810a3603383fb0c26199c1e48c6284330864277818b133a0a1c2e0828d095e150214ac1290ee50a3610c823d03160a1c2e084ef133a1c1413d87cf07b603ec42f80c7081215ac2ca817f051a0b4c066854313ee25dc0fc8167141d0a3613d818b050e1f3c277899d094e1c14259844d047a0f6c2e08561196505fe0c5828710d609ec3e784ef133a05fc10c823d051a0c4420882b311ca130c1ca8cb307b50a3611e84fb0e0a170414684af106619142bc428d8b820ef411e840907b615ac2ca84b3094e158a0bfc30704f6062c14387cf09de26742e0822d06360c84186884110ae2e141e883e111a20ae42ca817f0d3211fa143c27b00ca0bb213dc18b193d0866277818b133a10242e080710b2e1664135856b04320ee4287422d83160fcc426418b8b8209ec0e48c3516a60eec2e0827b03920a540c583390859062e2778d4716a6062c1dd85c104f6072443d822d04b60c6c1d483f7050e21c442e84990e320ac413f829a850f096c18d85c310b61a8413f84c90cda1a2432d84fd070109ee2778b53025209ea0c5c18b10c9095626b826b0f1d090e1e384f7046908b642985c310a1085e12d82cb173a0dda100cab302ce26d20f6c4a3040107260a980d58aea2d4c0e480d50e3601943a180e90e6107260138574834b174c65c40db9002036a0adc3410291055e2b584908263145c28983ac81e305cc4c540db8e36018c3cd40d581aa1d1206cca8502e226fa060c13702ae090a05cc0f1013f027c0bb81731301027e37d8a6a80c300243068453044d009e060815b02620d1422c809f004e018204fca930012175c29f889d0a5a110a013c15b02620eec1a28459152614fc12a802719fe147405c82f6804f03040a9815b0262175c06080270072033469980d901b606dc6a0833b013e04fc036409f944e027c4f98a29140211a427e84d482b7175c6b0879082632d4c01385d7068a116447483670b6a2a4a030c0610f25036e01c813081b3175c1dd853f18da2a4c004802705761214295844a8183109401385d716a62a4c0608287155e338c1e980da818309541a485d7068a116426381a5077621ec1798b53004e03640e480c1023a056c3b641a5834a175c43f41a59ac206920e4c1ed0f9106960138b531526036e22c88e901b5056e08e8c350ee21ddc3b587190edd04c6201815a81b70d9c29c40d98f321e6c3d287a30f3e1c643ce40c181821f42013c0d90b06036c01383410bae14fc1dd80390cc62fb4684873d0e2a033406285691445036600481c901b1036e06d8027077600242c1856704420f1206dc0271a121c6a013c53f0cc6175c1dd834101b22fb41ce803901b6009c00b85831176033419d84c719ee349409f8a23145e28541468131037604a43b3413f842e08843cb40279176009c28386ce804f29dc04c839d00ea22ec263800d0bae17f4116858301b615dc29f866307760d0406c8bed09de00e42d0813f019a009a09fc45b13d225c44f682c50901009e01c841b0b961b7432881310442272c4ef896d13b2031c01341318f3a1e6c3cf813f0f31036e33180d906820e741dd80090b0622ec2b3833b098e218c42d88451a92214206cc3410bae14fc44e81a50012114206ac4b70b4203545a982c281ab170463085c119161cf41ac80d90e860d0439c840f060e0cdc1a3873b0e6e15a4158813f0752168c267872f058e035406d872b0e360b7433481310fb61cd40398d4485bb0fe46c542c787520d641fc8ba9058e19cc1b440db81b61cca06cc3410e721b7c37084ef0072106c2e086e30aee1ad45df84490fba) (q (ReplayFast.packedGroup 6 0x9431f43db804a1c921e9c025089d0f3601284bc82a300940a843cb804a1f720e5c02503950f260128d32878b009445643c3804a30aa1dcc02511350ea60128992874b00944cc43a1804a25f21cec0250e590e4601289f8871f00944c84381804a291a1bcc02511950dbe01288a086d300944d74361804a24321a6c02512150cde0128a70865700942cc4321804a26a2185c02512110bde01289aa85e700944ec42ed804a2b42174c02515510b860128ad885bb009454b42d7804a241a169c0250b390b260128596858f00942cd42c3804a276a15ec02515b90aee0128ae4857300944d9429b804a2bca146c02511910a1e0128a7485030094526427b804a25fa13bc02514d909d6012893c84cf00944ba4253804a2b02121c02511d508f60128abe8467009448c422f804a28ba116c025144908a60128886844f009448b4225804a222210fc0251359086e012892e84230094537420f804a253a105c02513a5081601289dc83ef00944e741f5804a25b20f8c02513a907560128a94837f0094556419d804a26520b5c025156503d60128ae681c7009457640bb893600d2059c84100ca1e62042c06510ad017601280f30482082a000c02503aa07d400085c100ba0d045b781be80730ef443c400182d607d405d802509de05940fa81d50002266419881ab03c1000601284ef03aa08d427c802503aa0f1c0b581f50aa60c1c34084a7001212cc22685850b1200040b280b303ee10ac2388205033a07c401c87650566021447280f501c507de01281d5078e05940fa820e816700940ea8681000205940fb81f50166083e0d585e681670094253800909661134204842b08e2070c46381cb074602cc2b6416b804a10a40ea416596a60522000c025000212ac0b5816483ef2d4c01d41f596a604940128b5303aa2c0c2bd85cf004a01c412441738aca05ca0e6c5d310f505ce2e981730591053601281cd029a28820e6c1f513ea073452f41f583ae21f20f8c19d09d50756012826b0d010376286819d01b907463c98065102106ce22a8876834b009421484d900ae123424984090ad611ac0b888b3116201da088c11100ca15e43fb822f1065048e01281d4806b048c01a81c8824700944a98025014a26c2063c0a50391012e03081b6806b009454e8025035e06940578953006a2ba434089df1362012c0da809903ea2b4c063812303e22bc42c981688247009448781af12a600d434089110b4a06d42e084210bc6153c09180cd08f2093c0e882810f25031e012890f035e254c01a8681122202640d289df1362012c57481f515a6169405780c7036507d6018818d0212356409941b3804a06ca063c02512a62ba40d289df1362012c0da80990b661084577819103ea0e9431382e915b60a3c16b834e806b00940d289df0d022a7401a819515a6066457781831362012c04c80c7190107d601a8191195107ce01381688367009c0f841a5804a29cc0bc8953136200740568099035e11f40128ae315d213d414c8455111a2a720bcc0250d0105ce0128c3308060e1c5d185bd034905a610b800a80bb002c5a9805c81f700941a640df827e086a069c0250b7205cc0bb889880c3036c0a44039821a35ec2754025804a06bc28c4025807204941138025186e018205bc86700ca1e8a048c057016d02061cd84710871018601c814902d2094c004802503e603ec30681b304a6018403287a7004a00240b481f301f61e942ac83ef007202440b783af083208443d180d30f36101410780810f3214945b28b9a81a704d459287848103094c03080650f460094004816903e603ec3d2860d01e61e9c01c816f075e0edc5c18bdb01be30c43c587950a7608ec0bc80d301de07dc04041f384a601840328169007207cc0d0850283e7087c114406182d200e410887a100c205b20b4c03902d206840da851882d308b4108825305020334012823d007205240b7879f0f4e152c3d285030f2a08945e5878b047628c40f981f5142627fc1c88169147d08b619d823c80c300e40d080610361087e1db8009004a03ec1bd85330192155462781ad0579086620d802702d9085e001827500061e920f3ca3f148613c451d413f827e0e3c3d24181887a10d422083cc81b7036c1dd8bc681b706b42f08341077600e420981811a12036c1ae83ff03ce1a5c1bc8b41174e1a0419b8b2b0b6e00442d28005081603cc10b40db8b060604684821f0b060d0401c80db067625d20c0cd09019a17840d6803908260d741ff81e70d2e06043408337130605642d2821701e61f9424f42178072003403a859e83fb14bc09d41fb848610a2008c0110926056423b80f507cd07e6244846e83cf1454289869683cb00e400581e189d602fc1e341df86920d0c13b41d58ba2165a0d0c05d001505ee0a180650af221ac119883282c317042fe414b804e0522091c35d080e169206ec5b309d5009612980250c1a037401c81b302910416661855f106d037601280390bc6037421f822881bb00e401285e30a7e08a43068b870292021c04488e902f60fc2040c0390102022406e40818342020419540dd801200e4188814b061502ee2ed800a816f02ec0b04025816e173c01285c1044a140a05bc5c1016e04ac2e781fc816f00e404ac16f193a1d72033c0650f3d009611385190b2200940fa82531796004a012c0670a32) (ReplayFast.packedGroup 6 0xb22027c01b006a03fc24d884b009e01f40bc80a3015a0cfc1988429002e216c3e9810900f6027c0ca822e814700d41d684ff07e1013e00d8035109610041a182e302f206ac249404d803600d407f8463009a212c0bc804f0082058c00280590a9e007c58b817f03be10045fa404f89e20fc2026cb530a9e007a020c2b902ea0a1a00dc04100360134016837a809b01840278461014611fc00d835d00820c94026821f0c6630441da82f50b122e0c05a80c880330a2400c40a3808201340004041809a02ac00d8061012e099402a82d9009a01041d2404f80c20724027809705b202a203ec5e3003d013e030822b03920fcc0308325009a006c0cd835d08c2000410f81ed08fe18cc027812701e605ea027c0090089013600d806108c231d40fc86a905b2099402a804d0392013c115800a809b118403086a905b231d4057401b80c2118400d805504f209cc00282d9009a31d4244815d0332057c060800b009e017e0d581c8809f0ca410780a306520b0a026c055074a02ac020c299046900a60ea8167071d006e0308461051e058416c84e3012e13441df847f0d52039c65a83250882121c20280ab000a001c00d821f07ce00a413d80c704f60a0402680ab078e026405680cb021e039401880410be60b9c303804f00fa07a408380f88053025c19286a9015608d4271828f08aa017c1338029013202b417a80cb0b1200c410081dd028100a6354819d046a02ac22a809709c60f1c0db8183071e04cc34d862903f618742c480290401017e11a80ab012e0c94147843902ce07c40b5858905ea07ec02f41f182ce00a430d86230c5617e469181f1015a06dc0c1813303a9087e1b7824302ce0de20b0c25708c201841af80af01fe31d4000850102c1028e051809b043d0d861f981c886a30f741eb83e506a10d7e0308461096a025c23f86a9064a121c1d28bfd06be1ad429e435f874a2f8c2914357836a07221a7c2a900a90d3608e87c0868b2d4c42543258806163400f430b86c20c2c14b822485af08a416b829706990c261a185dd012d0bd662f801e8527159416941bf837e0a5c1744061836a01840d8426f8b4a0f4a12bc0a90391091e28885e2845f325c3c54115854e045402a41c1892e01520dec28500a901c603880ff8016009c07f40b7801603fc20080b705ea1f420ddc741063a213a00acc1b082600542018076830b06d40a4415b836a056a068c0d1074904e609c870482a31e9c032886a829721340d0829282330c246a484f10ce904461538054816f2cdc00bc027002d019e1ac80d7085e0dda00bc0710af202dc11781190622091c033801703d2313c08881d101be07040dd823c822302dc1178119002e07a41a78247189e14fc00481d1068a17f40e085bf0a9e137c13780cd039502de033841f016e044424d80b0822307440a5818300ce00ec20f80b7002e01540f4816f0af204441d881bb02a21e8419286a482a3156c1fe86491625052e033801701ab07a406f40678b9e249c038802701aa1acc03381a1036e10aa033c4110076015415f83c306ae2bdc0c2825b00cd03560138071002e1acc0d7803b03d2120c1244017802e03543cb8065037903560138bb9083d005e0a580d502a209142b88017179610fc044851f073903560de806504ae03543cb8055083600ec122835f016e0fbc5cd86930d5e0c9426388d7035d035620d80d5025e05ba12bc01700ca1e5a059c1510a3e15c41ce40558ed6110c39b825701661e642248845089e20ec1db87c7155e20f4225883f06ba0ffc6b78c61108617041a5829f108e0154415444b889e20ec05984430e6e0edc3e38aaf107a0ac43cc8449108a0ff41ac844b108e1564684884302d2126418682910706197c35f82cd01fa3402227c4430e6e1f8c059444b804e02ca12bc25708932d4c059425784ae02cc2218d090e6d110e3b581290f31095e3f8879904ae210c22187c7108a2f2c415881b01661e6401387e3108e128441d4443908a02cc20d8799004e110c0748808888725ec39b80b3004e34240b443b7823a1e62059c8410166237a117c7f700ca1e2a109c3d501e612fa091cd09039101c62ea81230a7e15542ea8009004e160c228821300e2033419d822e842700240918567004e23cc06f41238246005c013812482470edc2ea80270b0600242248123019a0cec10984428893160c01385d5076e033406f833b088701c41174123802a134c091436d988e0db20d0c79b00ca21320b0c3a5078e13e411a403b834200ec092807102c2091410980b0846701940924227912e05c445b41a5844e06941194227800201dc0d28226853701c407a40e3806a038c278829a887b27244f6809b12c5060621e8442804b00940c04115804a04520f0c02503c107ee01281fa81a3009406840cb804a032a04fc025013d110e01284f2887b00943a343c7804a0f1a21cc0250a6104c6012813081cb00940724201804a080212ac02504a909260128248886f00942d34235804a08d2216c0250b7510ae01284c4885300942cf4425804a10a205cc0250171108601284e0815700940554419804a136a0d1c0250345058e0128162875b00941d64263804a098a205c02509d107ae01281ea80e30094038401f804a007a0f6c02503d9101601284aa84130094104410f804a043a054c02501510fce012871087e3)))) (q (q (ReplayFast.packedGroup 6 0x49a011c2b300c60002008c01100aa008c0e48329062a01440308341036e216415b800a80c706640cb830080c30144008805500460724194832702b6219a028c01100aa008c0e4806d0022015401181c9062a0c7419481bb16722122011c023036a004418380ff0d6a0182011c1b5060e008c141800104be0fc421080b68047008c031803b060e011c25981b506a20f841eb83dd0022014418840638046011c25981b506a230ca028c047000206940348cb68047014400d81b500220c1c07f809b1ae20c446bd82b307160e641cb839500460bfa028c3e307b20f7c0da8011060e011c028800109b201a465b86b5062101461838051015d0046031800100c6020c155806301520c1c023849305be09a404181b5016e006c04d80a3002201dc14182891a6d026e2098415013502a60d58082814704dc000409b8136087440683171021026e3ce83170f41020e031830702b606dc590822b0d6a14dc0054063860e011c5f18149008e2cdc0da80ff0fae14f2023c4090806011c1838063036a03fc29e8061050a34da036c327063a2132030c055191a0c6c4264047880600ec203840907aa0f440368083013603ec0bc851700c202b400d827102e205dc08180a3032a03fc01d814b0f3e1e843c583eb0d261abc02381911491028e13880b9022e04243bf40618a2e018204dc09b0b1a020c201803b08120ea421285150d51026e036801b02e21634201803b07aa10944a28a7d18ea2a2414b805518a2044a041c40300760eb42c680d901e901b62018149080600ec203840907d20f440da80ff00da1e7c3cd87a107d6127434886930cc21abc16682cb0a0a0ac402a84c717fe1e72036c01b036a03fc201840708120f44041814b020215142c0806d00aa026c42b8b850249026e2048403029600ec1f482b111861984356850516761334435875b0fed020e0da840308120a2c036c4030465018e201814880c312a41a981970332328a02fc7a5031e026c030887100c621b404188510146216c02f806d03920834413406d80c621b403088710146216c26487a501062144186805f030613ac03683490576040c4de40a380da028c055819f01522c6a055c2fd00d9028e036833301462ff4054c3d117c1028e03080630eb201b2041c67700db1e94041885b00da2abc11b408380aa018c436809b00c221c402f80a90392028c04140a980c621b4030805f10e2026c3f188510d42028e33786d50a42209a031c06110e21e9459c85e100c5026e3d285c1007601840b488711672018e42d8063035a1fea031c34110a234240e4830f187a19ac3308b23185e31845a340618f4a009c0c7405f88361e943fd818b00be072408f87d3102a05b409f841b03fa05540798241189e0f6a02fc8270eee21c43d2805f1796146a02fc18b106e04140768b590ade1b4402a867719a621444408862809f020c02a404d804e00ea025c33300a9010e096801a8077061401d404188c6345a019c76319d21e4a018c1090f7d00a64528171072500863788054803b0604071401b803a00840258029006207dc04d8281003609dc11a818707010076010804b005200c40fb809b03920a341bc801d00c2010401980a30612010c0548096806700840258029006207dc04d805e806300c4014802100c2012c00d8033039206dc05a809b00c6060c1058251040900ce00e80310912018400d803303561364051849300ae0c240218097064a0d6c1c6804d00aa0aa41ca839b01ed013600d830b05ae01da021c48900360b6c19f805506160b5c03b826f048d00ce01480ae806300740308033057e025c19282cf0042012c01480cb013607240b3801b05d211744988031037e0154021814105ea17d42c4864f02d609840e981a313060e82019c021009600a4065809b02ce006c1748931006200cc2fa81bf008500ce3278cd5041100a6010801d0096006c63a80330306010405681c900c6013c0b38029009a0ba2027c06304ee0e04026c2510411010600d81148067018400d81b7015a0452010c01d004207d400d82f704f60184025838f022a0da40568297036e12c40c182b9190218bc34381b280430134025803100360bdc13d845d003a018449881c9004206ac019828f067e0cd402184b906d217ec15c868708ce11ea019c055052e0da2010cb290391007600d8115003600d4010817900c2012c1f8829700aa010400d83f1009600d4010829702f2018400e801e80430bdc0ba8276803b008417b82dd05c202d4019801d00aa026405683350c4e0db4179818d057a0374176402180aa013c04c80ad067e0cd401082c50295008601081f506d20e3c018845706da063415c80dd0641013e0db81830332065c05582b903ea0da41c784f10062013a055c1b7032e060c0e480ab0136115c10540418692010205ac1c9036e026c0cb82f2815707240db809b032e081203ecc2f00a9012e02580aa809b01cc1f9404b809a006c08a8515044a08a402581ab09b212340518309016a025c03e82db0fbd02d6112822901530c9403b40a3803e30cc04b844506b60e1a025c04d18ea0d82020c1c9014606da00dc01b02f201040e4804b0147065c1f9404f86d60da2026c035043605d413a4041836a006c026804f02f20b2407f80350b9e028c16983f109e201040b18199000a31dc52540a382f206ac1ad409f8bba) (ReplayFast.packedGroup 6 0x25e1a181c881230ce40e4408b81160722043c0870391023e0d781c8811302240e4408d8aee0e1200bc23b002d020e2bb80e880ff080c04840258002009203ec00104a901161e5804480f7018c34240778002010a03ac001025901b6000837c80d300042524067800212ba032c001012d018e000826a80c30a3c1aa405b851e09ca02ac2a300a9015e196805480a30a8402a40138026256a005c13b0015013e40b82151071013603281d1042a07aa024c0550692072201cc499061a0ac41fd855905220e0c07e8d6a8047011c0118ba5083900661a38054802f133c6b34005800a005c00c800b009200e401d4049802e00ec002801900162ce41a085c10ece1de43b6876f008e0ab403e40478aae156402f800106c5008e1878c3c8033013400bc005008e01240e4808f0032011c0118cdb002d008e0238005004601fc024cd0901fd011e0118019000a01c40a84023800a16840058185004600142d0800b167200e43b74023800a1684005801900461d9c0b783410eda08340914023800a1684005801900ca008c41180398252048a011c4cf000a1684005853b047616b436a866f0046017c0c28ba3177e013c0e44023803200142d0800b0aee168403280e90b0500660028183024a009c1dd800b0bc20d0459c8c611786100c02f8019023a1f0c3ea80490f921f2c3e680470a7615642d5857f06b20eac3058055054a072200cc12507760014013800b0bc22f0c201805f18c22ce41a087670eba1de43b6876f0ee208e4075855911f90016002802700ae00e400c802300a21f343ae87d506b20eac06b840f0a76148436886d3164e0e241bb827d00b60b44094805d8fc6072202dc6d1164e0ddc12c83bb0252228c0e44051804600640028027008e060c127803900b6015408e87790a421b5c30c810b00a201cc03d83d116361dba02dc019000a015c01c811d0776009c3b8877902a62e445a9876d05aa017a02bc0390032001401183ff00ae0154013805b023a1de429086d50cde054c2fb88b905d5016e013841b09de1bcc022838500bd0166110821880af015c33b800480af0064002805707fe00e459b81c9023e0f043e4805f07660ffc27781c9040e17bc19187cb066626ec66e8c6f05f612ea028c4ef17c2014202bc00507fe006401184ef0306196412780470b62014659b80bf09d6003403a89e4808f08ec11c87d4807300e40024019800a006401cc02700050066002801900672d4c02f40198032072409480050aee106c01380e90ec500660028027000a006459b840300be30d42e08cd30fc62abc20d802301d2203402f80e911ea139429d85210da21b044058559093230240818134803300143f18aaf0836008c02a801700062d4c02f801909ca08ec5f485590ade1db200cc003000a106c02f80e91019001609280050046054401d85210da21b0400c81c900ca0a5200cc1510032017c0a281ae803300040d7400582920014493805f024a01940c1803310ae005c01d84ef04da068414f8833048a02ca002c12500ca1dcc0198857099a005c42f8005060e0cfc0d080190de209f435d866b164e294429280cf019a173c21b401985620fdc12c83770cf2199446181ae800b060c011812500ca00cc42b84cd000a1dcc42f80c30756103400b8d37054e00e41cf827d04b20ddc03386730c8619a400c80cd017a011c0dc81e301de2e7c039883316ce07bc0d0802f00bd011e2778a051412280c27f8529140d006600b81390cf60062002c0650ee6217c0198857002e0ef409c8005000e34dc13e82a71ae609640d0853d06ee2ec435d40338fae005a00dc223003500c6000840904d60a4a017c0010855008e011802f16a615e2017c02300ca15e402f84ef004e05a4074880480530cf402a40238f8604743b34015817e002a009cafd052e2bda008cb0112c60a5c57c4001800206b4008804701a20d6c09882c70a2a0054014829a8003000400981788003004c00080110046004c0178031035603fc25c8bf303c100c61a983a4805f17740098023006200bc0f28173036d00c601d8248805f004c0118011008e06ac1d2825d06a5004e00981ab02c9004e023835b0026124c26c8057000a122407f802f004600c407b88730036349c113833b006500c620b80bf078900a626c805706b6124c0238393005205c445380768027011c0db802f0022006c06983ad077202b42d28429002602e4018810903261dfc216810301e100be023848b091e06643b2856b01ee00bc069801a805f06640db8047091615ac12f805900ae0e34011836709d61aa40e6803b0b9e0692011c047082a008c0db802f06b6016c198801b00ba123c07b80d3088a0144086405d804606dc02d8339015a00bc2498415008e0c141cf8395095a056202dc023005e0d6c008804700b631d41d6405b892610540e382ff060213741ca80f680a3173c195402f804606dc0288331066a02b419c803b02f210941df85cf024a016c02e802f005a0dec667402f811a00ba02ec44716ad00be066802e80a300441d240238356008c5a9805d033206540cb805111c20f8c08b812680bb2d4c00d803b02f21094093858500ba15ea028c199032a065c18181268047028c1598023065e0cc40008199032a065c182839500a2046c093405186620cbc20a8047000a055c6bd8051058e153c16940518426)) (q (ReplayFast.packedGroup 6 0x15e0d680fe80a713bc0514023804603fa028ca9b01fd013e2778064809335a4055401f89de007a01bc4ef0bcd00ae2778764805313bc1e640199a2602aa00ac4ef087500462778cbc801f2ddc055400d8d9e03fa001c4ef09cd000603b81b100ee003c239817900ee003c00384730006014c2328077001e01240038473000600540d3800d0002328400883cf0a9a151c01b809300d60cbc5c38018802b0be40cf8366802310cc6958178801b000c03b800f08e610cc218804902f2069c1188d2b002200a402b800d11ee0052008c00f000601dc2398179086208c4003804f009203fc0038967002213c44e180a512bd000e024800306820622001c049031201dc003800f065e069c1b3802901fe0124001805b13cd003e024800f0311005603b8007009e012415f801500c213ac57d802b1521003e007802900da0122027c5c100fa0142007c02708022f5403b800f034e04f2007c029068203fc0318475084601dc0d3832f08020d042098077000e012415f80151266224c04e8937001e05f44a1804f1291003e02482e518060ad4049800f089a00da031c341065e01dc0d3813d002a2572028c03b068207ca025c189009301dc04740198002178a003c1a7000e0144058801901fe018c024804b00522d4c07f805d00bd018e2e08b790059016e01284cd0099001e04780070311005e01284cb005d001e5a98007036203fa003c007012e0cbc0d38027009a00b4012802f002e00fa003c007011d00b60138216800f019c03184ef00be104c0d380070a4a118c02d835d07fe00b40bc84950e9a009c0b480df01e600e4012802f00260fe411f402d89de017c65f802d00aa00e424c806d1282075c49d400780ce00b40038b4100b610d402a81c50395019e047805f00721264037846108c6018c018803d12c225040ec805480c7018c277805f060e0964033832f007212640d38025004e05a4017814f0996332a033c06304b2069c026827f00be0c1c0018025062619b4337865b0daa019c036c03d0061019e14e837f004e051c017406380be096404b80910072013413f868b01361334012405d807201342f7802480b3006407f4003800601e202ac0030f25013e00183f4809b000c3ce404580061e8201fc0030f2900e6001879a806b000c3cf403180061d5a017c0030f4d0096001878a8027000c3bf400b80260442002c05f00ea02ea000c0250006002c0028533005e1e4c0008067019a050c0a681a7049500962a7800a80370dd4066400b8006018c16485c100da00c42814005800a019c2048262800b153c004802500da070a001c0b9000602ac076803f003600e41a0841b0016037c0278215081e157c407835907ee1d8c00286730d060abc01a8129012d00d603d8038800b00fc00180ab0036106c01c83410016085440780df00c62944292809e8007006c01c804d0006006c01c8341006a106c0028577018602e404187eb008a1d8a001c01b004e006c01c83410836002c00180ad04420132001c01b0072000c026c05f0bba019a001c01b083600e41a0800b044203fc0018763011a006c01c834101fe00fc20d800b0442203c3b180030aee13941dd83ab06b2156401a805d0f7a10641208085016e15cc47c831900e61e0c339837704b220142b7860b005209f402a403f803600e41a0841b007e017c061802701061d8c094805c808b02fc046403f803600240224039803600e400480450072017c01f804d00b203fc061801b0836009c04280830696205a02cc05f003600e41ff83b30b0608840438bc2809b202c02f80af017a006a01fc03f00362ce401a80c501be05540bc801b167200e402680c501be1d8c1ff83b30826299c079834c809b00fc00d80bd00bd00fe00d8b390186017c02c80ac8073006c02680ff012a15dc06180c7101e202c1ac80c90172205c01c880d07761d8c045804b007e006c20d8089011b0474046408b818e013407f80950aee030c40580c90172203c1ac88170072203424c87630582033400287eb003604a418d825b0e2e02440458a3514660abc180846118dd03262bb80c581860312063c04d012a15dc06180590035031610c801a810f006c20d85c10bb205b2026c01b024606b402640358036021c06d8034810f0004043801b06820864061c1f30035025604a805e81832ce407f4089884e0f4404482ff073e23ba01ac08700360d1401a405d80ba006a034c0ab00d2017a05fc241081502e6013801a812b2d4c00d404d800a04a43b0401b812a04ac09480b5009a017c00d809a809b04743e780b500d202ac026811d0f9e1acc05a4087800214ba042c76f023a1f2c094802710ba021407f80b9010e2d4c5bb881f10b602ac250805d1091021605f812310ae021409040bf82521dba05ec027083608840d6800a817300143fa40138652004a05bc8170992203205ac7f7000a1e82057c79b000a1fca056c793000a1faa055c0ab106602b43b440ab816a009c41c8769015620c40578807018a02dc35a8049012e02444168119105d02de02f821701be152a055c0af004e02d437c804500be02ac41c40b5815e02ce1ab80fe806b019401a40af8ed204a43cb40178caa005a056c12b0f2d02ae2608091012e20bc1a5882c81530a5c1a74099813207fa030c09900c1028e04c835281270264049400d8132003204dc1a90391) (q (ReplayFast.packedGroup 5 0x15e2002c03b00922d642bc4003806615dc000c00500060024016805f0086001c04781a70026005c000805112b201b40e0400583120024002808e80070024001800b006a32bc0228031000a04bc047400b8012017c009805100060d940068365019a00c41268054801300240058011001e0cdc02a839103a6260c129400f801600240088055072207640e7898314c5003601a852700a9002602a805f0016149c006803f000600540078008802b002c008804f000e005410881db039e27dc4c18a60802b07640ee81d3045a260c11e400d8016013c00a800708c2016402a8019001a0aea00cc04f011e005e0118012802b000c02f800b00120154293800f806a32bc0c4400d83b22a02005c009002a013c016805f0006069c00080310312009c0e08029002e00f44b24009809e023a001c54f0aa200b40018041001d000e02a800d005a153c2a8800901c20084001801d00d2075c00d400380ee017c26384ed0016000c0138013006a02d41d38066801301dc02f800d005a15242a7853500320164004800b8136067c00980510879002602a80770a9e002c01580090a92153c2a88371079205e45db807f01020e8a00cc077034e002c0038697003e035400c8013008a005c01c8afe801715f4005808e80372a245488057151d0036021801b0a6a0332005c00d0015006e023854f003600b404781a70016003401380370b69011e00d802d0a9e014c023808f034e002c006802700be004c00b80511609014e07083730a9e154400d802d011e002c5e1800d80b60032016c02d0075008622f8046801b014c00381bd00410006006800100b9005e00b800c805b00b4006405b8002016c0064053801a00040294005800a0032005c00b0019007600e800c80d3079c006404f8002013c006406785e20032032c3830019007e00f800c80c322a40064037806e0032015c02b001900a6014800c802b0034000801480230004008800c80b300340008c7e80af13c4006405189320032023c0010ea2003201fc4f9001900e618f800c80470c8c006400380060032009c0010071003e1ca8895124202a4494400d8002008c0598071007200bc0068061009a00fc02b804700b2003c0098c0d16d1003e000800d00ae0164059803900e200bc0118061009a00fc106802500ca00c401e800f00e60bbc02840658002003402b805900c2013401c8071005e00fc0118b590daa19bc3ed80b3013a0284053805180a200d2031c55f0ab201a2030c0c100ad0036059800d0311015e0c480b2804700ec0138001005e00e401d80c1009a02cc02b8025004600fa000c04b080200042fb4047808e03fa02dc4ef0131) (ReplayFast.packedGroup 1 0x802f004e012a000c03100022d4c0928013000600ec0228039075e0fb43478b71000e0094031800500ca0132003c04500c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19560 : (runProg 6 (evenMask 217) (s19560,get4 s19560 0) p19560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h78 h84 h88 h92 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u83 := (R u92 (R u88 (R u84 Z1020 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1026 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1032 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1033 84) 88) 92)
  have u24 := (R u88 Z1201 88)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19560 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5573,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1507,(R Z7206 u83 83),Z1507,Z1507⟩,(R u109 Z2357 109),Z3375⟩,⟨⟨Z328,(R (R Z5954 u68 68) u70 70),Z328,Z328⟩,⟨(R u43 Z1792 43),(R Z7476 u82 82),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u49 Z2694 49),Z3719⟩,⟨⟨(R u16 Z683 16),Z6518,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z2046,(R Z7845 u116 116),Z2046,Z2046⟩,Z2854,(R (R Z4568 u32 32) u96 96)⟩,⟨⟨(R (R Z1146 u70 70) u82 82),(R (R Z6938 u70 70) u82 82),(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,(R u43 Z2216 43),Z3182,(R Z5068 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5666 u32 32) u91 91) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1538,Z7257,Z1538,Z1538⟩,Z2475,Z3493⟩,⟨⟨(R u16 Z358 16),(R Z6068 u70 70),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1874,(R Z7538 u83 83),Z1874,Z1874⟩,Z2757,Z3800⟩,⟨⟨(R u16 Z781 16),Z6650,(R u16 Z781 16),(R u16 Z781 16)⟩,Z2064,(R u113 Z2937 113),(R Z4761 u78 78)⟩,⟨⟨Z1189,(R Z6969 u70 70),Z1189,Z1189⟩,(R u107 Z2240 107),Z3211,(R (R (R Z5152 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨Z163,(R (R Z5756 u32 32) u96 96),Z163,Z163⟩,⟨Z1612,Z7290,Z1612,Z1612⟩,(R u113 Z2515 113),Z3578⟩,⟨⟨Z471,(R Z6214 u116 116),Z471,Z471⟩,⟨Z1956,(R Z7700 u116 116),Z1956,Z1956⟩,Z2784,Z3874⟩,⟨⟨(R Z907 u20 20),(R (R Z6789 u68 68) u82 82),(R Z907 u20 20),(R Z907 u20 20)⟩,Z2089,(R u124 (R u107 Z3033 107) 124),(R (R Z4864 u32 32) u96 96)⟩,⟨⟨(R (R Z1301 u90 90) u91 91),(R (R Z7027 u70 70) u116 116),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,(R u45 Z2300 45),Z3264,(R (R (R Z5237 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z262,(R (R Z5775 u32 32) u96 96),Z262,Z262⟩,⟨Z1755,(R Z7438 u82 82),Z1755,Z1755⟩,(R u113 Z2554 113),Z3672⟩,⟨⟨(R u107 Z556 107),(R Z6378 u83 83),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1992 u70 70),(R Z7782 u116 116),(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2830,(R (R Z4010 u32 32) u96 96)⟩,⟨⟨Z1094,(R Z6879 u68 68),Z1094,Z1094⟩,(R u109 (R u107 Z2140 107) 109),(R u45 Z3124 45),(R (R (R Z4969 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z1333 u28 28),Z7142,(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u109 Z2325 109),(R u124 Z3307 124),(R (R Z5467 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5608 u32 32) u90 90) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1515,(R Z7212 u83 83),Z1515,Z1515⟩,(R u109 Z2363 109),Z3388⟩,⟨⟨Z335,(R Z5996 u68 68),Z335,Z335⟩,⟨(R u107 Z1819 107),(R (R Z7482 u82 82) u116 116),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2714 113),Z3737⟩,⟨⟨(R u16 Z732 16),Z6576,(R u16 Z732 16),(R u16 Z732 16)⟩,Z2050,(R u88 Z2870 88),(R (R Z4572 u32 32) u96 96)⟩,⟨⟨Z1161,(R (R Z6942 u70 70) u82 82),Z1161,Z1161⟩,(R u43 Z2225 43),Z3195,(R Z5098 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5671 u32 32) u91 91) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u96 96),Z7261,(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96)⟩,(R Z2484 u80 80),Z3500⟩,⟨⟨(R u16 Z368 16),(R (R Z6082 u70 70) u116 116),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R Z1887 u68 68) u116 116),Z7598,(R (R Z1887 u68 68) u116 116),(R (R Z1887 u68 68) u116 116)⟩,Z2769,Z3825⟩,⟨⟨(R u16 Z788 16),(R Z6686 u116 116),(R u16 Z788 16),(R u16 Z788 16)⟩,Z2068,(R Z2968 u60 60),(R Z4767 u78 78)⟩,⟨⟨(R u88 Z1230 88),(R Z7001 u70 70),(R u88 Z1230 88),(R u88 Z1230 88)⟩,(R u43 Z2244 43),Z3234,(R Z5161 u78 78)⟩⟩,⟨⟨⟨Z194,(R (R Z5761 u32 32) u96 96),Z194,Z194⟩,⟨(R (R Z1619 u91 91) u96 96),(R (R Z7407 u82 82) u83 83),(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,(R u113 Z2519 113),Z3596⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z6314 u82 82),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1965,Z7704,Z1965,Z1965⟩,Z2795,Z3878⟩,⟨⟨(R Z959 u20 20),(R Z6815 u68 68),(R Z959 u20 20),(R Z959 u20 20)⟩,Z2093,(R u124 (R u92 Z3082 92) 124),Z4869⟩,⟨⟨(R Z1306 u91 91),(R Z7033 u70 70),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u45 Z2310 45),Z3278,(R (R Z5269 u32 32) u96 96)⟩⟩,⟨⟨⟨Z268,(R (R Z5781 u32 32) u96 96),Z268,Z268⟩,⟨Z1770,(R Z7443 u82 82),Z1770,Z1770⟩,(R u49 Z2579 49),Z3680⟩,⟨⟨Z618,Z6414,Z618,Z618⟩,⟨Z1996,(R Z7787 u116 116),Z1996,Z1996⟩,Z2836,(R (R (R Z4082 u32 32) u76 76) u96 96)⟩,⟨⟨Z1102,(R (R Z6886 u70 70) u82 82),Z1102,Z1102⟩,Z2176,(R u109 Z3139 109),(R (R (R Z5002 u32 32) u76 76) u96 96)⟩,⟨⟨Z1466,Z7157,Z1466,Z1466⟩,Z2329,Z3322,(R (R Z5472 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5612 u32 32) u90 90) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1519,Z7223,Z1519,Z1519⟩,(R u45 (R u43 Z2395 43) 45),Z3439⟩,⟨⟨Z347,(R Z6014 u68 68),Z347,Z347⟩,⟨Z1841,(R Z7487 u82 82),Z1841,Z1841⟩,(R u113 Z2725 113),Z3759⟩,⟨⟨Z767,Z6588,Z767,Z767⟩,Z2054,Z2880,(R (R Z4733 u76 76) u78 78)⟩,⟨⟨Z1167,(R (R Z6950 u70 70) u83 83),Z1167,Z1167⟩,(R u107 Z2229 107),Z3200,(R Z5114 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5711 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1584,Z7271,Z1584,Z1584⟩,(R u113 Z2506 113),Z3517⟩,⟨⟨Z429,(R Z6098 u70 70),Z429,Z429⟩,⟨(R u45 Z1892 45),Z7602,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2775,Z3830⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6724 u68 68) u70 70),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2079,(R u124 Z2983 124),(R (R (R Z4828 u32 32) u90 90) u96 96)⟩,⟨⟨(R u88 (R u84 Z1240 84) 88),(R Z7005 u70 70),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,(R u43 Z2251 43),Z3241,(R Z5173 u78 78)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5766 u32 32) u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7417 u82 82),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2523 49),Z3635⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z6330 u82 82) u116 116),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1970,Z7769,Z1970,Z1970⟩,Z2809,Z3882⟩,⟨⟨Z1067,(R (R Z6851 u68 68) u116 116),Z1067,Z1067⟩,Z2098,(R u124 (R u92 Z3094 92) 124),Z4885⟩,⟨⟨Z1315,(R Z7078 u82 82),Z1315,Z1315⟩,(R u109 Z2315 109),Z3292,(R (R Z5273 u32 32) u96 96)⟩⟩,⟨⟨⟨Z273,(R (R Z5788 u32 32) u96 96),Z273,Z273⟩,⟨Z1775,(R (R Z7456 u82 82) u116 116),Z1775,Z1775⟩,(R u113 Z2613 113),Z3686⟩,⟨⟨(R u109 Z659 109),(R Z6430 u116 116),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2020,Z7793,Z2020,Z2020⟩,Z2841,(R (R (R Z4152 u32 32) u78 78) u96 96)⟩,⟨⟨Z1112,(R Z6900 u70 70),Z1112,Z1112⟩,Z2198,(R u109 Z3147 109),(R (R (R Z5015 u32 32) u76 76) u96 96)⟩,⟨⟨Z1490,(R Z7191 u82 82),Z1490,Z1490⟩,(R u45 Z2333 45),Z3339,(R (R Z5542 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5653 u32 32) u91 91) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1527,Z7242,Z1527,Z1527⟩,(R u109 (R u107 Z2421 107) 109),Z3465⟩,⟨⟨Z353,(R (R Z6042 u70 70) u82 82),Z353,Z353⟩,⟨Z1856,(R Z7533 u83 83),Z1856,Z1856⟩,Z2748,Z3773⟩,⟨⟨(R Z775 u80 80),Z6600,(R Z775 u80 80),(R Z775 u80 80)⟩,Z2059,(R Z2887 u116 116),(R Z4754 u78 78)⟩,⟨⟨(R u88 Z1178 88),(R Z6965 u70 70),(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R u107 Z2234 107),Z3207,(R (R (R Z5148 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5716 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1589,Z7281,Z1589,Z1589⟩,(R u113 Z2510 113),Z3570⟩,⟨⟨(R u65 Z446 65),(R Z6178 u83 83),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u109 Z1930 109),Z7628,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2780,Z3861⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6755 u68 68),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2084,(R Z2997 u90 90),(R (R Z4860 u32 32) u96 96)⟩,⟨⟨Z1254,(R Z7012 u70 70),Z1254,Z1254⟩,(R u107 Z2273 107),Z3260,(R Z5188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5770 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1731,(R Z7421 u82 82),Z1731,Z1731⟩,(R u49 Z2529 49),Z3653⟩,⟨⟨(R u43 Z525 43),(R Z6344 u82 82),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1981,(R Z7777 u116 116),Z1981,Z1981⟩,Z2822,Z3887⟩,⟨⟨Z1089,(R Z6870 u68 68),Z1089,Z1089⟩,(R u45 (R u43 Z2103 43) 45),(R u45 Z3108 45),(R (R Z4912 u76 76) u78 78)⟩,⟨⟨Z1325,Z7138,Z1325,Z1325⟩,(R u109 Z2321 109),Z3298,(R (R (R Z5444 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨Z310,Z5819,Z310,Z310⟩,⟨Z1781,(R Z7460 u82 82),Z1781,Z1781⟩,(R Z2651 u20 20),Z3712⟩,⟨⟨(R Z665 u78 78),Z6446,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z2032,Z7829,Z2032,Z2032⟩,Z2846,(R (R Z4514 u32 32) u96 96)⟩,⟨⟨(R Z1121 u24 24),(R Z6913 u70 70),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2203,Z3169,(R (R (R Z5020 u32 32) u76 76) u96 96)⟩,⟨⟨Z1497,(R (R Z7197 u82 82) u116 116),Z1497,Z1497⟩,(R u45 Z2337 45),Z3357,(R (R Z5547 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5576,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1509,(R Z7209 u83 83),Z1509,Z1509⟩,(R u109 Z2358 109),Z3378⟩,⟨⟨Z331,(R (R Z5970 u68 68) u82 82),Z331,Z331⟩,⟨(R u43 Z1793 43),(R Z7477 u82 82),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2708 113),Z3722⟩,⟨⟨(R u16 Z685 16),Z6520,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z2047,(R Z7847 u116 116),Z2047,Z2047⟩,Z2857,(R (R Z4569 u32 32) u96 96)⟩,⟨⟨Z1148,(R (R Z6939 u70 70) u82 82),Z1148,Z1148⟩,(R u43 Z2217 43),Z3184,(R (R (R Z5092 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5667 u32 32) u91 91) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1539,Z7258,Z1539,Z1539⟩,Z2478,Z3495⟩,⟨⟨Z360,(R Z6074 u70 70),Z360,Z360⟩,⟨(R Z1884 u116 116),Z7579,(R Z1884 u116 116),(R Z1884 u116 116)⟩,Z2759,Z3813⟩,⟨⟨(R u16 Z782 16),(R Z6654 u116 116),(R u16 Z782 16),(R u16 Z782 16)⟩,Z2065,Z2942,(R Z4763 u78 78)⟩,⟨⟨Z1190,(R Z6970 u70 70),Z1190,Z1190⟩,(R u107 Z2241 107),Z3216,(R (R (R Z5153 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5757 u32 32) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1613,Z7291,Z1613,Z1613⟩,(R u113 Z2516 113),Z3589⟩,⟨⟨Z472,Z6218,Z472,Z472⟩,⟨Z1959,Z7701,Z1959,Z1959⟩,Z2785,Z3875⟩,⟨⟨Z908,(R (R Z6790 u68 68) u82 82),Z908,Z908⟩,Z2090,(R u107 Z3037 107),(R (R Z4866 u32 32) u96 96)⟩,⟨⟨(R (R Z1302 u90 90) u91 91),(R (R Z7030 u70 70) u116 116),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,(R u45 Z2306 45),Z3266,(R (R (R Z5248 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨Z263,(R (R Z5777 u32 32) u96 96),Z263,Z263⟩,⟨Z1756,(R (R Z7439 u82 82) u116 116),Z1756,Z1756⟩,(R u113 Z2556 113),Z3674⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z6382 u83 83) u116 116),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1993 u70 70),Z7783,(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2831,(R (R Z4011 u32 32) u96 96)⟩,⟨⟨Z1095,(R Z6880 u68 68),Z1095,Z1095⟩,(R u109 (R u107 Z2141 107) 109),(R u45 Z3125 45),(R (R (R (R Z4981 u32 32) u76 76) u90 90) u96 96)⟩,⟨⟨Z1378,Z7144,Z1378,Z1378⟩,(R u109 Z2326 109),(R Z3314 u96 96),(R (R Z5468 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5609 u32 32) u90 90) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1516,(R Z7214 u83 83),Z1516,Z1516⟩,(R u45 (R u43 Z2383 43) 45),Z3401⟩,⟨⟨Z336,(R Z6002 u68 68),Z336,Z336⟩,⟨(R u107 Z1827 107),(R Z7483 u82 82),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2718 113),Z3739⟩,⟨⟨Z750,(R Z6582 u116 116),Z750,Z750⟩,Z2051,Z2874,(R (R Z4576 u32 32) u96 96)⟩,⟨⟨Z1164,(R (R Z6943 u70 70) u82 82),Z1164,Z1164⟩,(R u107 Z2226 107),Z3197,(R (R (R Z5105 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5708 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),Z7262,(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,(R Z2485 u80 80),Z3501⟩,⟨⟨(R u16 Z371 16),(R Z6086 u70 70),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R Z1888 u68 68) u116 116),Z7599,(R (R Z1888 u68 68) u116 116),(R (R Z1888 u68 68) u116 116)⟩,Z2770,Z3826⟩,⟨⟨(R u16 Z790 16),Z6694,(R u16 Z790 16),(R u16 Z790 16)⟩,Z2069,(R u124 Z2973 124),(R (R Z4774 u32 32) u96 96)⟩,⟨⟨(R u88 (R u84 Z1233 84) 88),(R Z7002 u70 70),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,(R u43 Z2246 43),Z3235,(R Z5167 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5762 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1620 u91 91) u96 96),(R Z7412 u82 82),(R (R Z1620 u91 91) u96 96),(R (R Z1620 u91 91) u96 96)⟩,(R u113 Z2520 113),Z3613⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z6316 u82 82),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1966,Z7721,Z1966,Z1966⟩,Z2796,Z3879⟩,⟨⟨Z1056,(R Z6830 u68 68),Z1056,Z1056⟩,Z2094,(R u124 (R u92 Z3085 92) 124),Z4872⟩,⟨⟨Z1312,Z7044,Z1312,Z1312⟩,(R u45 Z2311 45),(R (R Z3289 u32 32) u60 60),(R (R Z5270 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,(R (R Z5782 u32 32) u96 96),Z269,Z269⟩,⟨Z1771,(R Z7453 u82 82),Z1771,Z1771⟩,(R u49 Z2588 49),Z3682⟩,⟨⟨(R u45 Z622 45),Z6416,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2006,(R Z7788 u116 116),Z2006,Z2006⟩,Z2837,(R (R (R Z4083 u32 32) u76 76) u96 96)⟩,⟨⟨Z1103,(R Z6888 u70 70),Z1103,Z1103⟩,Z2177,(R u109 Z3141 109),(R (R (R Z5012 u32 32) u76 76) u96 96)⟩,⟨⟨Z1487,(R Z7164 u116 116),Z1487,Z1487⟩,(R u45 Z2330 45),Z3325,(R (R (R Z5511 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5613 u32 32) u90 90) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1524,Z7226,Z1524,Z1524⟩,(R u109 (R u107 Z2409 107) 109),Z3456⟩,⟨⟨Z349,(R Z6018 u68 68),Z349,Z349⟩,⟨Z1849,(R Z7488 u82 82),Z1849,Z1849⟩,(R u113 Z2726 113),Z3761⟩,⟨⟨(R Z772 u80 80),Z6592,(R Z772 u80 80),(R Z772 u80 80)⟩,Z2055,(R u88 Z2881 88),(R (R Z4738 u76 76) u90 90)⟩,⟨⟨Z1168,(R Z6960 u70 70),Z1168,Z1168⟩,(R u107 Z2230 107),Z3202,(R (R (R (R Z5117 u32 32) u78 78) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5712 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1585,Z7272,Z1585,Z1585⟩,(R u113 Z2507 113),Z3519⟩,⟨⟨(R u65 Z434 65),(R Z6100 u70 70),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u109 Z1918 109),Z7603,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2777,Z3831⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6728 u68 68) u70 70),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2080,(R u124 Z2984 124),(R (R (R Z4839 u32 32) u91 91) u96 96)⟩,⟨⟨(R u88 Z1243 88),(R Z7006 u70 70),(R u88 Z1243 88),(R u88 Z1243 88)⟩,(R u107 Z2269 107),Z3246,(R Z5177 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5767 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7418 u82 82) u116 116),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2525 49),Z3639⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z6334 u82 82),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1972,Z7772,Z1972,Z1972⟩,Z2815,Z3883⟩,⟨⟨Z1068,(R Z6852 u68 68),Z1068,Z1068⟩,Z2099,(R u124 (R u92 Z3097 92) 124),Z4894⟩,⟨⟨Z1316,(R Z7086 u83 83),Z1316,Z1316⟩,(R u109 Z2316 109),Z3293,(R (R Z5275 u32 32) u96 96)⟩⟩,⟨⟨⟨Z300,Z5789,Z300,Z300⟩,⟨Z1778,(R Z7457 u82 82),Z1778,Z1778⟩,(R (R Z2626 u83 83) u116 116),Z3707⟩,⟨⟨(R u109 Z660 109),Z6434,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z2021,Z7795,Z2021,Z2021⟩,Z2842,(R (R Z4214 u32 32) u96 96)⟩,⟨⟨Z1113,(R Z6904 u70 70),Z1113,Z1113⟩,Z2200,(R u109 Z3150 109),(R (R (R Z5016 u32 32) u76 76) u96 96)⟩,⟨⟨Z1493,(R Z7193 u82 82),Z1493,Z1493⟩,(R u45 Z2334 45),Z3351,(R (R Z5543 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5663 u32 32) u91 91) u96 96),Z35,Z35⟩,⟨Z1529,Z7244,Z1529,Z1529⟩,Z2435,Z3488⟩,⟨⟨Z354,(R (R Z6044 u70 70) u82 82),Z354,Z354⟩,⟨Z1858,(R (R Z7534 u83 83) u116 116),Z1858,Z1858⟩,Z2749,Z3793⟩,⟨⟨Z776,Z6630,Z776,Z776⟩,Z2061,(R u49 Z2902 49),(R (R (R Z4758 u32 32) u78 78) u96 96)⟩,⟨⟨(R u88 Z1182 88),(R (R Z6966 u70 70) u116 116),(R u88 Z1182 88),(R u88 Z1182 88)⟩,(R u107 Z2235 107),Z3208,(R (R (R Z5149 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R Z5753 u32 32) u96 96),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1590,(R Z7286 u116 116),Z1590,Z1590⟩,(R u113 Z2511 113),Z3572⟩,⟨⟨(R u65 Z449 65),Z6182,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u109 Z1931 109),Z7697,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2781,Z3866⟩,⟨⟨Z900,(R Z6760 u68 68),Z900,Z900⟩,Z2085,(R u43 Z3018 43),(R (R Z4861 u32 32) u96 96)⟩,⟨⟨Z1255,(R Z7023 u70 70),Z1255,Z1255⟩,(R u124 (R u107 Z2274 107) 124),Z3261,(R Z5189 u78 78)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z5772 u32 32) u96 96),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1742,(R Z7422 u82 82),Z1742,Z1742⟩,(R u49 Z2531 49),Z3654⟩,⟨⟨(R u43 Z531 43),(R Z6346 u82 82),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1983,Z7778,Z1983,Z1983⟩,Z2823,Z3888⟩,⟨⟨Z1090,(R Z6873 u68 68),Z1090,Z1090⟩,(R u45 (R u43 Z2115 43) 45),(R u45 Z3115 45),(R (R Z4917 u76 76) u78 78)⟩,⟨⟨Z1326,Z7139,Z1326,Z1326⟩,(R u109 Z2322 109),(R u124 Z3301 124),(R (R Z5464 u32 32) u96 96)⟩⟩,⟨⟨⟨Z320,Z5839,Z320,Z320⟩,⟨Z1782,(R Z7464 u82 82),Z1782,Z1782⟩,(R (R Z2652 u20 20) u60 60),Z3713⟩,⟨⟨Z676,Z6497,Z676,Z676⟩,⟨Z2038,Z7831,Z2038,Z2038⟩,Z2848,(R (R Z4556 u32 32) u96 96)⟩,⟨⟨(R u88 Z1123 88),(R (R Z6933 u70 70) u82 82),(R u88 Z1123 88),(R u88 Z1123 88)⟩,Z2204,Z3179,(R Z5025 u76 76)⟩,⟨⟨Z1500,(R Z7198 u82 82),Z1500,Z1500⟩,(R u45 Z2338 45),Z3359,(R (R Z5549 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5588 u32 32) u90 90) u91 91) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1513,(R (R Z7210 u83 83) u116 116),Z1513,Z1513⟩,(R u109 Z2360 109),Z3380⟩,⟨⟨Z333,(R Z5978 u68 68),Z333,Z333⟩,⟨(R u107 Z1815 107),(R Z7478 u82 82),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2712 113),Z3733⟩,⟨⟨Z696,Z6528,Z696,Z696⟩,⟨Z2048,Z7850,Z2048,Z2048⟩,(R Z2864 u24 24),(R (R Z4570 u32 32) u96 96)⟩,⟨⟨Z1159,(R (R Z6940 u70 70) u82 82),Z1159,Z1159⟩,(R u43 Z2222 43),Z3186,(R Z5094 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5668 u32 32) u91 91) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1554,Z7259,Z1554,Z1554⟩,Z2482,Z3496⟩,⟨⟨(R u16 Z364 16),(R Z6078 u70 70),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1885 u68 68),Z7584,(R Z1885 u68 68),(R Z1885 u68 68)⟩,Z2762,Z3817⟩,⟨⟨(R u16 Z784 16),Z6658,(R u16 Z784 16),(R u16 Z784 16)⟩,Z2066,Z2946,(R Z4764 u78 78)⟩,⟨⟨Z1194,(R Z6983 u70 70),Z1194,Z1194⟩,Z2242,Z3220,(R (R (R Z5155 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5759 u32 32) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1614,Z7292,Z1614,Z1614⟩,(R u113 Z2517 113),Z3591⟩,⟨⟨Z475,(R Z6298 u82 82),Z475,Z475⟩,⟨Z1962,Z7702,Z1962,Z1962⟩,Z2786,Z3876⟩,⟨⟨Z953,(R (R Z6792 u68 68) u82 82),Z953,Z953⟩,Z2091,(R u107 Z3042 107),(R (R Z4867 u32 32) u96 96)⟩,⟨⟨(R (R Z1304 u90 90) u91 91),(R Z7031 u70 70),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u45 Z2307 45),Z3267,(R (R Z5258 u32 32) u96 96)⟩⟩,⟨⟨⟨Z265,(R (R Z5778 u32 32) u96 96),Z265,Z265⟩,⟨Z1768,(R Z7440 u82 82),Z1768,Z1768⟩,(R (R Z2574 u82 82) u116 116),Z3675⟩,⟨⟨(R u16 Z576 16),(R Z6386 u83 83),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1994 u70 70),Z7784,(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2833,(R (R Z4012 u32 32) u96 96)⟩,⟨⟨Z1100,(R Z6881 u68 68),Z1100,Z1100⟩,Z2155,(R u109 Z3134 109),(R (R Z4986 u76 76) u90 90)⟩,⟨⟨(R Z1383 u28 28),Z7149,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2327 109),Z3318,(R (R Z5469 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5610 u32 32) u90 90) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1517,Z7218,Z1517,Z1517⟩,(R u45 (R u43 Z2393 43) 45),Z3434⟩,⟨⟨Z341,(R Z6006 u68 68),Z341,Z341⟩,⟨(R u107 Z1828 107),(R Z7484 u82 82),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2719 113),Z3756⟩,⟨⟨Z761,(R Z6584 u116 116),Z761,Z761⟩,Z2052,(R u88 Z2875 88),(R (R Z4582 u32 32) u96 96)⟩,⟨⟨Z1165,(R (R Z6944 u70 70) u82 82),Z1165,Z1165⟩,(R u107 Z2227 107),Z3198,(R Z5107 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5709 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1572,Z7263,Z1572,Z1572⟩,(R Z2486 u80 80),Z3505⟩,⟨⟨(R u88 Z389 88),(R Z6088 u70 70),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R (R Z1889 u68 68) u116 116),(R Z7600 u116 116),(R (R Z1889 u68 68) u116 116),(R (R Z1889 u68 68) u116 116)⟩,Z2771,Z3827⟩,⟨⟨(R u16 Z792 16),Z6696,(R u16 Z792 16),(R u16 Z792 16)⟩,Z2076,(R u124 Z2975 124),(R (R Z4803 u32 32) u96 96)⟩,⟨⟨(R u88 (R u84 Z1234 84) 88),(R Z7003 u70 70),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,(R u43 Z2247 43),Z3236,(R Z5168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5763 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z7414 u82 82),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,(R u113 Z2521 113),Z3620⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z6326 u82 82),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1967,Z7728,Z1967,Z1967⟩,Z2797,Z3880⟩,⟨⟨Z1057,(R Z6849 u68 68),Z1057,Z1057⟩,Z2095,(R u124 Z3090 124),Z4876⟩,⟨⟨Z1313,Z7052,Z1313,Z1313⟩,(R u45 Z2312 45),(R (R Z3290 u32 32) u60 60),(R (R Z5271 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,(R (R Z5784 u32 32) u96 96),Z270,Z270⟩,⟨Z1772,(R Z7454 u82 82),Z1772,Z1772⟩,(R u49 Z2591 49),Z3683⟩,⟨⟨(R u45 Z628 45),Z6422,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z2017,(R Z7790 u116 116),Z2017,Z2017⟩,Z2838,(R (R (R Z4084 u32 32) u76 76) u96 96)⟩,⟨⟨Z1104,(R Z6892 u70 70),Z1104,Z1104⟩,Z2178,(R u109 Z3143 109),(R (R (R Z5013 u32 32) u76 76) u96 96)⟩,⟨⟨Z1488,Z7169,Z1488,Z1488⟩,(R u45 Z2331 45),Z3328,(R (R (R Z5522 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5615 u32 32) u90 90) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1525,Z7239,Z1525,Z1525⟩,(R u109 (R u107 Z2419 107) 109),Z3458⟩,⟨⟨Z350,(R Z6026 u68 68),Z350,Z350⟩,⟨Z1850,(R Z7492 u83 83),Z1850,Z1850⟩,Z2734,Z3762⟩,⟨⟨(R Z773 u80 80),Z6596,(R Z773 u80 80),(R Z773 u80 80)⟩,Z2056,(R u88 Z2882 88),(R (R (R Z4741 u32 32) u76 76) u96 96)⟩,⟨⟨(R u88 Z1176 88),(R Z6962 u70 70),(R u88 Z1176 88),(R u88 Z1176 88)⟩,(R u107 Z2232 107),Z3205,(R (R (R (R Z5128 u32 32) u78 78) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5713 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1586,Z7279,Z1586,Z1586⟩,(R u113 Z2508 113),Z3533⟩,⟨⟨(R u65 Z437 65),Z6118,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u109 Z1924 109),Z7604,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2778,Z3847⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6739 u68 68),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2082,(R u124 Z2986 124),(R (R Z4849 u32 32) u96 96)⟩,⟨⟨(R u88 (R u84 Z1246 84) 88),(R Z7007 u70 70),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,(R u107 Z2270 107),Z3255,(R Z5179 u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5768 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7419 u82 82),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2526 49),Z3641⟩,⟨⟨Z512,(R Z6336 u82 82),Z512,Z512⟩,⟨Z1975,Z7775,Z1975,Z1975⟩,Z2818,Z3884⟩,⟨⟨Z1070,(R Z6853 u68 68),Z1070,Z1070⟩,Z2100,(R u124 (R Z3099 u116 116) 124),(R (R (R Z4908 u76 76) u78 78) u90 90)⟩,⟨⟨Z1317,Z7098,Z1317,Z1317⟩,(R u109 Z2317 109),(R u124 Z3295 124),(R (R Z5276 u32 32) u96 96)⟩⟩,⟨⟨⟨Z308,Z5792,Z308,Z308⟩,⟨Z1779,(R Z7458 u82 82),Z1779,Z1779⟩,Z2640,Z3708⟩,⟨⟨(R u109 Z663 109),Z6438,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z2022,Z7796,Z2022,Z2022⟩,Z2843,(R (R Z4216 u32 32) u96 96)⟩,⟨⟨Z1114,(R Z6908 u70 70),Z1114,Z1114⟩,Z2201,(R u109 Z3151 109),(R (R (R Z5017 u32 32) u76 76) u96 96)⟩,⟨⟨Z1494,(R Z7194 u82 82),Z1494,Z1494⟩,(R u45 Z2335 45),Z3352,(R (R Z5544 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z5664 u32 32) u91 91) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1536,Z7246,Z1536,Z1536⟩,(R u16 Z2455 16),Z3489⟩,⟨⟨(R u16 Z355 16),(R Z6050 u70 70),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1859,(R Z7535 u83 83),Z1859,Z1859⟩,Z2750,Z3794⟩,⟨⟨(R u16 Z778 16),(R Z6634 u116 116),(R u16 Z778 16),(R u16 Z778 16)⟩,Z2062,(R u113 Z2928 113),(R Z4759 u78 78)⟩,⟨⟨(R u88 Z1183 88),(R Z6967 u70 70),(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u107 Z2238 107),Z3209,(R (R (R Z5150 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨Z159,(R (R Z5754 u32 32) u96 96),Z159,Z159⟩,⟨Z1591,Z7288,Z1591,Z1591⟩,(R u113 Z2512 113),Z3574⟩,⟨⟨Z455,Z6198,Z455,Z455⟩,⟨Z1939,Z7698,Z1939,Z1939⟩,Z2782,Z3868⟩,⟨⟨Z901,(R (R Z6784 u68 68) u82 82),Z901,Z901⟩,Z2086,(R u124 (R u107 Z3028 107) 124),(R (R Z4862 u32 32) u96 96)⟩,⟨⟨Z1257,(R Z7024 u70 70),Z1257,Z1257⟩,(R u124 (R u107 Z2276 107) 124),Z3262,(R (R Z5212 u32 32) u96 96)⟩⟩,⟨⟨⟨Z255,(R (R Z5773 u32 32) u96 96),Z255,Z255⟩,⟨Z1743,(R Z7435 u82 82),Z1743,Z1743⟩,(R u49 Z2532 49),Z3656⟩,⟨⟨(R u43 Z532 43),(R Z6348 u82 82),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1986,Z7779,Z1986,Z1986⟩,Z2827,Z3889⟩,⟨⟨Z1091,(R (R Z6875 u68 68) u116 116),Z1091,Z1091⟩,(R u109 (R u107 Z2129 107) 109),(R u45 Z3119 45),(R (R (R Z4927 u32 32) u76 76) u96 96)⟩,⟨⟨Z1327,(R Z7140 u116 116),Z1327,Z1327⟩,(R u109 Z2323 109),(R u124 Z3302 124),(R (R Z5465 u32 32) u96 96)⟩⟩,⟨⟨⟨Z321,Z5842,Z321,Z321⟩,⟨Z1784,(R Z7473 u82 82),Z1784,Z1784⟩,(R u49 Z2682 49),Z3715⟩,⟨⟨Z679,Z6499,Z679,Z679⟩,⟨Z2043,(R Z7836 u116 116),Z2043,Z2043⟩,Z2851,(R (R Z4560 u32 32) u96 96)⟩,⟨⟨(R u88 Z1125 88),(R (R Z6935 u70 70) u82 82),(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u43 Z2210 43),Z3180,(R Z5047 u76 76)⟩,⟨⟨Z1503,(R Z7200 u82 82),Z1503,Z1503⟩,(R u45 Z2339 45),Z3372,(R (R Z5550 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5598 u32 32) u90 90) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1514,(R Z7211 u83 83),Z1514,Z1514⟩,(R u109 Z2361 109),Z3382⟩,⟨⟨Z334,(R Z5994 u68 68),Z334,Z334⟩,⟨(R u107 Z1818 107),(R (R Z7479 u82 82) u116 116),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2713 113),Z3735⟩,⟨⟨Z724,Z6574,Z724,Z724⟩,Z2049,Z2869,(R (R Z4571 u32 32) u96 96)⟩,⟨⟨Z1160,(R (R (R Z6941 u70 70) u82 82) u116 116),Z1160,Z1160⟩,(R u43 Z2223 43),Z3188,(R Z5097 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5670 u32 32) u91 91) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R Z7260 u116 116),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,(R Z2483 u80 80),Z3498⟩,⟨⟨Z366,(R Z6080 u70 70),Z366,Z366⟩,⟨(R (R Z1886 u68 68) u116 116),Z7597,(R (R Z1886 u68 68) u116 116),(R (R Z1886 u68 68) u116 116)⟩,Z2768,Z3823⟩,⟨⟨(R u16 Z786 16),Z6662,(R u16 Z786 16),(R u16 Z786 16)⟩,Z2067,Z2965,(R Z4766 u78 78)⟩,⟨⟨(R u88 (R u84 Z1228 84) 88),(R Z6988 u70 70),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,(R u43 Z2243 43),Z3232,(R (R (R Z5156 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5760 u32 32) u96 96),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1618,(R (R Z7402 u82 82) u83 83),Z1618,Z1618⟩,(R u113 Z2518 113),Z3595⟩,⟨⟨Z478,(R Z6308 u82 82),Z478,Z478⟩,⟨Z1964,Z7703,Z1964,Z1964⟩,Z2787,Z3877⟩,⟨⟨Z954,(R Z6809 u68 68),Z954,Z954⟩,Z2092,(R u124 Z3079 124),Z4868⟩,⟨⟨(R Z1305 u90 90),(R Z7032 u70 70),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u45 Z2309 45),Z3272,(R (R Z5268 u32 32) u96 96)⟩⟩,⟨⟨⟨Z267,(R (R Z5779 u32 32) u96 96),Z267,Z267⟩,⟨Z1769,(R Z7442 u82 82),Z1769,Z1769⟩,(R u49 Z2576 49),Z3677⟩,⟨⟨(R Z589 u28 28),Z6406,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1995 u70 70),Z7786,(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2835,(R (R (R Z4081 u32 32) u76 76) u96 96)⟩,⟨⟨Z1101,(R Z6882 u68 68),Z1101,Z1101⟩,Z2175,(R u109 Z3137 109),(R (R (R (R Z4992 u32 32) u76 76) u91 91) u96 96)⟩,⟨⟨(R Z1385 u28 28),Z7155,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u109 Z2328 109),Z3319,(R (R Z5471 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5611 u32 32) u90 90) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1518,Z7221,Z1518,Z1518⟩,(R u45 (R u43 Z2394 43) 45),Z3437⟩,⟨⟨Z346,(R (R Z6010 u68 68) u116 116),Z346,Z346⟩,⟨Z1837,(R Z7485 u82 82),Z1837,Z1837⟩,(R u113 Z2720 113),Z3758⟩,⟨⟨Z762,Z6586,Z762,Z762⟩,Z2053,(R u88 Z2876 88),(R (R Z4584 u32 32) u96 96)⟩,⟨⟨Z1166,(R (R Z6945 u70 70) u82 82),Z1166,Z1166⟩,(R u107 Z2228 107),Z3199,(R Z5108 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),(R (R Z5710 u32 32) u96 96),(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨Z1583,Z7264,Z1583,Z1583⟩,(R u49 Z2505 49),Z3506⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u80 80),(R Z6092 u70 70),(R (R (R Z401 u68 68) u70 70) u80 80),(R (R (R Z401 u68 68) u70 70) u80 80)⟩,⟨Z1890,Z7601,Z1890,Z1890⟩,Z2774,Z3829⟩,⟨⟨(R u16 Z795 16),(R (R Z6722 u68 68) u70 70),(R u16 Z795 16),(R u16 Z795 16)⟩,Z2077,Z2978,(R (R Z4816 u32 32) u96 96)⟩,⟨⟨(R u88 (R u84 Z1239 84) 88),(R (R Z7004 u70 70) u116 116),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,(R u43 Z2249 43),Z3237,(R Z5170 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5764 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1623 u91 91) u96 96),(R Z7415 u82 82),(R (R Z1623 u91 91) u96 96),(R (R Z1623 u91 91) u96 96)⟩,Z2522,Z3633⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6328 u82 82),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1969,Z7732,Z1969,Z1969⟩,Z2807,Z3881⟩,⟨⟨Z1065,(R Z6850 u68 68),Z1065,Z1065⟩,Z2096,(R u124 (R u92 Z3091 92) 124),Z4879⟩,⟨⟨Z1314,(R Z7073 u82 82),Z1314,Z1314⟩,(R u109 Z2314 109),(R u124 Z3291 124),(R (R Z5272 u32 32) u96 96)⟩⟩,⟨⟨⟨Z272,(R (R Z5785 u32 32) u96 96),Z272,Z272⟩,⟨Z1774,(R Z7455 u82 82),Z1774,Z1774⟩,(R u113 Z2612 113),Z3684⟩,⟨⟨(R u109 Z657 109),Z6426,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2018,Z7791,Z2018,Z2018⟩,Z2840,(R (R (R Z4150 u32 32) u78 78) u96 96)⟩,⟨⟨Z1105,(R Z6897 u70 70),Z1105,Z1105⟩,Z2196,(R u109 Z3145 109),(R (R (R Z5014 u32 32) u76 76) u96 96)⟩,⟨⟨Z1489,(R Z7189 u82 82),Z1489,Z1489⟩,(R u45 Z2332 45),Z3337,(R (R Z5532 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5616 u32 32) u90 90) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1526,Z7240,Z1526,Z1526⟩,(R u109 (R u107 Z2420 107) 109),Z3464⟩,⟨⟨Z351,(R Z6034 u70 70),Z351,Z351⟩,⟨Z1853,(R Z7532 u83 83),Z1853,Z1853⟩,Z2746,Z3763⟩,⟨⟨(R Z774 u80 80),Z6598,(R Z774 u80 80),(R Z774 u80 80)⟩,Z2057,(R u88 Z2886 88),(R Z4747 u76 76)⟩,⟨⟨(R u88 Z1177 88),(R Z6963 u70 70),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u107 Z2233 107),Z3206,(R (R (R Z5138 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5715 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1588,Z7280,Z1588,Z1588⟩,(R u113 Z2509 113),Z3569⟩,⟨⟨(R u65 Z440 65),(R Z6174 u82 82),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u109 Z1925 109),Z7627,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2779,Z3854⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6745 u68 68),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2083,Z2989,(R (R Z4859 u32 32) u96 96)⟩,⟨⟨(R (R u88 Z1251 88) u96 96),(R Z7008 u70 70),(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,(R u124 (R u107 Z2271 107) 124),Z3258,(R Z5183 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5769 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7420 u82 82),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2528 49),Z3652⟩,⟨⟨(R u43 Z522 43),(R Z6340 u82 82),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1980,Z7776,Z1980,Z1980⟩,Z2821,Z3885⟩,⟨⟨Z1083,(R Z6855 u68 68),Z1083,Z1083⟩,Z2101,Z3105,(R (R (R (R Z4911 u32 32) u76 76) u78 78) u96 96)⟩,⟨⟨Z1324,Z7137,Z1324,Z1324⟩,(R u109 Z2320 109),(R u124 Z3296 124),(R (R (R Z5433 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z309,Z5798,Z309,Z309⟩,⟨Z1780,(R Z7459 u82 82),Z1780,Z1780⟩,(R (R Z2650 u20 20) u60 60),Z3710⟩,⟨⟨(R u109 Z664 109),Z6442,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z2028,Z7822,Z2028,Z2028⟩,Z2845,(R (R (R Z4430 u32 32) u90 90) u96 96)⟩,⟨⟨Z1115,(R Z6911 u70 70),Z1115,Z1115⟩,Z2202,Z3158,(R (R (R Z5019 u32 32) u76 76) u96 96)⟩,⟨⟨Z1496,(R Z7196 u82 82),Z1496,Z1496⟩,(R u45 Z2336 45),Z3353,(R (R Z5546 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z5665 u32 32) u91 91) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1537,Z7247,Z1537,Z1537⟩,Z2456,Z3491⟩,⟨⟨Z357,(R Z6066 u70 70),Z357,Z357⟩,⟨Z1864,(R Z7536 u83 83),Z1864,Z1864⟩,Z2754,Z3799⟩,⟨⟨(R u16 Z779 16),Z6638,(R u16 Z779 16),(R u16 Z779 16)⟩,Z2063,(R u113 Z2934 113),(R Z4760 u78 78)⟩,⟨⟨(R u88 Z1184 88),(R Z6968 u70 70),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u107 Z2239 107),Z3210,(R (R (R Z5151 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5755 u32 32) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1592,Z7289,Z1592,Z1592⟩,(R u113 Z2513 113),Z3575⟩,⟨⟨Z459,Z6210,Z459,Z459⟩,⟨Z1943,Z7699,Z1943,Z1943⟩,Z2783,Z3873⟩,⟨⟨(R Z906 u20 20),(R (R Z6786 u68 68) u82 82),(R Z906 u20 20),(R Z906 u20 20)⟩,Z2088,(R u124 (R u107 Z3031 107) 124),(R (R Z4863 u32 32) u96 96)⟩,⟨⟨Z1258,(R Z7026 u70 70),Z1258,Z1258⟩,(R u45 Z2299 45),Z3263,(R (R Z5225 u32 32) u96 96)⟩⟩,⟨⟨⟨Z261,(R (R Z5774 u32 32) u96 96),Z261,Z261⟩,⟨Z1754,(R Z7436 u82 82),Z1754,Z1754⟩,(R u113 Z2553 113),Z3671⟩,⟨⟨(R u107 Z551 107),(R Z6350 u83 83),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1991 u70 70),Z7781,(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2828,(R (R Z4009 u32 32) u96 96)⟩,⟨⟨Z1093,(R (R Z6877 u68 68) u116 116),Z1093,Z1093⟩,(R u109 (R u107 Z2139 107) 109),(R u45 Z3121 45),(R (R (R Z4956 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z1330 u28 28),Z7141,(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u109 Z2324 109),Z3304,(R (R Z5466 u32 32) u96 96)⟩⟩,⟨⟨⟨Z323,Z5859,Z323,Z323⟩,⟨(R u43 Z1789 43),(R Z7475 u82 82),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2688 49),Z3716⟩,⟨⟨(R u16 Z682 16),Z6500,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z2044,Z7841,Z2044,Z2044⟩,Z2852,(R (R Z4564 u32 32) u96 96)⟩,⟨⟨(R u88 Z1136 88),(R (R Z6937 u70 70) u82 82),(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R u43 Z2213 43),Z3181,(R (R (R Z5063 u32 32) u78 78) u96 96)⟩,⟨⟨Z1506,(R Z7201 u82 82),Z1506,Z1506⟩,(R u109 Z2356 109),Z3373,Z5566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19560 ok19560)
