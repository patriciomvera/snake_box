import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s17105 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7822338327135587500096) (lf 90117) (lf 90117)) (node (lf 7449468971) (lf 8560289168072744091736) (lf 7449468971) (lf 7449468971)) (lf 6510338081) (lf 12885426187)) (node (node (lf 6346382602072256233604) (lf 1053954470105104460) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 69823350956063) (lf 1630361895557480490) (lf 112162266251316)) (node (node (lf 10256777031044682629126) (lf 7231790284410349322248) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 57730333745223) (lf 3293449) (lf 131956697071716)) (node (node (lf 15369412781) (lf 8191327223218675843084) (lf 15369412781) (lf 15369412781)) (lf 101553310987325458780586000) (lf 3244369) (lf 1080956277062434856))) (node (node (node (lf 1335431) (lf 1053947873974894656) (lf 1335431) (lf 1335431)) (lf 62125695688745) (lf 195720049893474) (lf 1080969471201902599)) (node (node (lf 1695883) (lf 1026937271326900308) (lf 1695883) (lf 1695883)) (lf 4362477601) (lf 69826572574827) (lf 123158187999296)) (node (node (lf 87971467575436) (lf 8781397851398063046664) (lf 87971467575436) (lf 87971467575436)) (lf 13893214411) (lf 3178785) (lf 7084387479601361141788)) (node (node (lf 783718705347707014) (lf 8560262110191096102934) (lf 783718705347707014) (lf 783718705347707014)) (lf 119311307415701) (lf 3506533) (lf 7822257251347178405932))) (node (node (node (lf 13221568645) (lf 123151745466440) (lf 13221568645) (lf 13221568645)) (lf 8855301943827497320616) (lf 66527500755045) (lf 105563585773596)) (node (node (lf 5436088337) (lf 8456552534) (lf 5436088337) (lf 5436088337)) (lf 1613893) (lf 62129856913457) (lf 1032264)) (node (node (lf 14966595743) (lf 7674755336560062316552) (lf 14966595743) (lf 14966595743)) (lf 114912724082829) (lf 3244337) (lf 918820094346887196)) (node (node (lf 128104984289447) (lf 7969930279830390702118) (lf 128104984289447) (lf 128104984289447)) (lf 66526426882121) (lf 3309935) (lf 1026915281496997932))) (node (node (node (lf 79791760605864921497911300) (lf 8634031101774372962380) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8120705065) (lf 66528037642281) (lf 11274993704)) (node (node (lf 10403111059) (lf 8855491123045232099428) (lf 10403111059) (lf 10403111059)) (lf 98530627489893313900199942) (lf 203416228479026) (lf 14228062292)) (node (node (lf 123708011454609) (lf 7010429357724455305228) (lf 123708011454609) (lf 123708011454609)) (lf 14027448519) (lf 3350935) (lf 1026906485403975708)) (node (node (lf 1417261) (lf 7969885260326791331908) (lf 1417261) (lf 1417261)) (lf 696397) (lf 3506553) (lf 8412634134196832010298)))) (node (node (node (node (lf 155659) (lf 918839885153534016) (lf 155659) (lf 155659)) (lf 11879702699) (lf 123710025179345) (lf 1106006)) (node (node (lf 647185) (lf 1053954471044661324) (lf 647185) (lf 647185)) (lf 12953575611) (lf 1925349) (lf 125356405981236)) (node (node (lf 10404224882845061103626) (lf 5682272789415183171592) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 57729796874309) (lf 3260687) (lf 16107044966)) (node (node (lf 1026919682362589316) (lf 8560036929110215540756) (lf 1026919682362589316) (lf 1026919682362589316)) (lf 132506252353743) (lf 3359063) (lf 954855486825070632))) (node (node (node (lf 1597579) (lf 112155958018120) (lf 1597579) (lf 1597579)) (lf 62126769446953) (lf 15638241477) (lf 131950724382792)) (node (node (lf 1433759) (lf 116556286443604) (lf 1433759) (lf 1433759)) (lf 12953567392) (lf 69826438291503) (lf 131954281152576)) (node (node (lf 2214846487) (lf 8560054936911655288840) (lf 2214846487) (lf 2214846487)) (lf 15772278987) (lf 3326241) (lf 7822284264148849655836)) (node (node (lf 57727649128487) (lf 8560181047596826542106) (lf 57727649128487) (lf 57727649128487)) (lf 118761551593620) (lf 3424615) (lf 8412580083304722071596))) (node (node (node (lf 13221666949) (lf 1080989262411497544) (lf 13221666949) (lf 13221666949)) (lf 3959857203) (lf 62129454243913) (lf 123155772080156)) (node (node (lf 11879456909) (lf 123153356210272) (lf 11879456909) (lf 11879456909)) (lf 55531042086981) (lf 1657386792662138928) (lf 125358016593996)) (node (node (lf 12819095703) (lf 8560226073697495678984) (lf 12819095703) (lf 12819095703)) (lf 1695823) (lf 3375413) (lf 8855392004271011168284)) (node (node (lf 15637749897) (lf 8781695105466144456742) (lf 15637749897) (lf 15637749897)) (lf 66526963769417) (lf 3441009) (lf 864790092555223092))) (node (node (node (lf 79174032212100) (lf 112157031841868) (lf 79174032212100) (lf 79174032212100)) (lf 1405189058732654632) (lf 108807751488355205353373736) (lf 131952670539816)) (node (node (lf 99516339626131) (lf 1080989263351119972) (lf 99516339626131) (lf 99516339626131)) (lf 113263053914246) (lf 210015244632126) (lf 835670)) (node (node (lf 3422904355) (lf 7674512144379207122956) (lf 3422904355) (lf 3422904355)) (lf 14966972619) (lf 3211591) (lf 1053928082765594652)) (node (node (lf 11879686315) (lf 8560226106682844512324) (lf 11879686315) (lf 11879686315)) (lf 1826911) (lf 3359103) (lf 918836587021303866)))) (node (node (node (node (lf 548883) (lf 8634031095177303195712) (lf 548883) (lf 548883)) (lf 11745452199) (lf 123709958062240) (lf 1106022)) (node (node (lf 647215) (lf 1008922871206690900) (lf 647215) (lf 647215)) (lf 12953575583) (lf 1974477) (lf 12080578612)) (node (node (lf 12550660251) (lf 8191029983444245594120) (lf 12550660251) (lf 12550660251)) (lf 57730333810761) (lf 3162391) (lf 16107110512)) (node (node (lf 56628003282983) (lf 7674728321559367811092) (lf 56628003282983) (lf 56628003282983)) (lf 1008921229322190992) (lf 3277151) (lf 1026913080863129640))) (node (node (node (lf 7158066364012550996100) (lf 1080976068271767624) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 106114751783081) (lf 57731273252903) (lf 123151745466375)) (node (node (lf 1187857) (lf 1053958869493825620) (lf 1187857) (lf 1187857)) (lf 4765294659) (lf 110621361574202983892762670) (lf 14227767368)) (node (node (lf 4228112411) (lf 7305793433487435923464) (lf 4228112411) (lf 4228112411)) (lf 44535388921925) (lf 3260711) (lf 1026906483658915868)) (node (node (lf 3288670217) (lf 8560181050895361425440) (lf 3288670217) (lf 3288670217)) (lf 52232641372183) (lf 3342697) (lf 918828888829296684))) (node (node (node (lf 319495) (lf 8053899336) (lf 319495) (lf 319495)) (lf 12819161239) (lf 57731273269289) (lf 131951865233436)) (node (node (lf 11879587985) (lf 1053965466563592288) (lf 11879587985) (lf 11879587985)) (lf 125908377247941) (lf 132507192074417) (lf 13691191372)) (node (node (lf 53328528777233) (lf 8781623031379431981064) (lf 53328528777233) (lf 53328528777233)) (lf 7449747535) (lf 3227961) (lf 1080949679992782876)) (node (node (lf 90067113590792198824411146) (lf 8560181056392919564330) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15034163412) (lf 3359091) (lf 918833286875807796))) (node (node (node (lf 106507) (lf 1008918473562914892) (lf 106507) (lf 106507)) (lf 1414162721943142426) (lf 15638233256) (lf 112161729380396)) (node (node (lf 117110136348821) (lf 1080992561483350122) (lf 117110136348821) (lf 117110136348821)) (lf 113263053914246) (lf 3252619) (lf 1032278)) (node (node (lf 11611218083) (lf 8781316788803793485836) (lf 11611218083) (lf 11611218083)) (lf 16040845519) (lf 3342663) (lf 7822194198753371848744)) (node (node (lf 1450157) (lf 7969930297422576746566) (lf 1450157) (lf 1450157)) (lf 69825364418591) (lf 3473791) (lf 1008908579166224442)))) (node (node (node (node (lf 1204357) (lf 8855464081656258527296) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 7181475939) (lf 1106046)) (node (node (lf 1302673) (lf 1008922872817385556) (lf 1302673) (lf 1302673)) (lf 1581121) (lf 1679533) (lf 12483231802)) (node (node (lf 18143888236557) (lf 6494001586253917896712) (lf 18143888236557) (lf 18143888236557)) (lf 1663051) (lf 3293463) (lf 6862963500321660567580)) (node (node (lf 10847144907794660253702) (lf 8191327227616722354196) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 5839167571) (lf 3514795) (lf 92367030632488))) (node (node (node (lf 4630585349) (lf 1008922871206674504) (lf 4630585349) (lf 4630585349)) (lf 132504104607917) (lf 13208364209916567371814) (lf 1080992562758418538)) (node (node (lf 2214731785) (lf 123153356161110) (lf 2214731785) (lf 2214731785)) (lf 13356277955) (lf 131957436039342) (lf 835656)) (node (node (lf 6375858207) (lf 7674737322161552801800) (lf 6375858207) (lf 6375858207)) (lf 5167996941) (lf 3260715) (lf 918820092736274460)) (node (node (lf 11879653543) (lf 8560054953404329705510) (lf 11879653543) (lf 11879653543)) (lf 48934106603593) (lf 3457387) (lf 954857687056285740))) (node (node (node (lf 1368199) (lf 131949449314376) (lf 1368199) (lf 1368199)) (lf 12752044182) (lf 66527500738633) (lf 105564391079976)) (node (node (lf 1543675923) (lf 1053967664244637796) (lf 1543675923) (lf 1543675923)) (lf 1026937276495052932) (lf 132506789224625) (lf 125358553464916)) (node (node (lf 106113677910173) (lf 5903624713299868942348) (lf 106113677910173) (lf 106113677910173)) (lf 6375989319) (lf 3162431) (lf 1026906483793362972)) (node (node (lf 8633859947400709554314) (lf 8560262124484747264048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1654938) (lf 3408249) (lf 1008905280631341108))) (node (node (node (lf 1155211) (lf 8634103159368411021388) (lf 1155211) (lf 1155211)) (lf 12550750362) (lf 61030076604459) (lf 11543707692)) (node (node (lf 954862087519248530) (lf 5534653800828964536328) (lf 954862087519248530) (lf 954862087519248530)) (lf 40136939708425) (lf 3383707) (lf 15033368672)) (node (node (lf 12148121769) (lf 8560172032700990390284) (lf 12148121769) (lf 12148121769)) (lf 62127843418185) (lf 3260747) (lf 864783495485456424)) (node (node (lf 4228259887) (lf 8781695123058330501190) (lf 4228259887) (lf 4228259887)) (lf 15101321375) (lf 11275395112) (lf 102262635282490))))) (node (node (node (node (node (lf 155653) (lf 918839882871832640) (lf 155653) (lf 155653)) (node (lf 4228243495) (lf 8781695132953935151192) (lf 4228243495) (lf 4228243495)) (lf 53332690018385) (lf 1105992)) (node (node (lf 7526974222789667537028) (lf 1080976068271980620) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 11732417495893935505438) (lf 131407411765419) (lf 116560312827956)) (node (node (lf 86871553228934) (lf 7305577260705321746440) (lf 86871553228934) (lf 86871553228934)) (lf 48933166964745) (lf 3326217) (lf 15301804132)) (node (node (lf 810742502202294404) (lf 8560262104693537964044) (lf 810742502202294404) (lf 810742502202294404)) (lf 101553901283135817486237712) (lf 3293521) (lf 92367030386728))) (node (node (node (lf 1597575) (lf 1080969471739166784) (lf 1597575) (lf 1597575)) (lf 35737416605737) (lf 195719848542276) (lf 116557292929096)) (node (node (lf 1302663) (lf 1026937271729553492) (lf 1302663) (lf 1302663)) (lf 106115691323553) (lf 69826572574823) (lf 125357211287616)) (node (node (lf 87971467526284) (lf 7305676339897124077576) (lf 87971467526284) (lf 87971467526284)) (lf 13758980291) (lf 3244321) (lf 837755299443458076)) (node (node (lf 1384489) (lf 8781695096670051434518) (lf 1384489) (lf 1384489)) (lf 14497259716) (lf 3539301) (lf 8412553061706957799468))) (node (node (node (lf 10000375941) (lf 123152148201544) (lf 10000375941) (lf 10000375941)) (lf 8855234388183685070992) (lf 57731273498697) (lf 10469572636)) (node (node (lf 5436219409) (lf 131949449314390) (lf 5436219409) (lf 5436219409)) (lf 46734412161093) (lf 62129856716849) (lf 116561923440716)) (node (node (lf 10671579287) (lf 7969903241739952013320) (lf 10671579287) (lf 10671579287)) (lf 13758980293) (lf 3260721) (lf 8412670146501176623132)) (node (node (lf 128104447402121) (lf 8781587019075087368230) (lf 128104447402121) (lf 128104447402121)) (lf 53332287332425) (lf 3342703) (lf 94566053888044))) (node (node (node (lf 9740205152082650513412) (lf 8855392030659290234956) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 171528109326376) (lf 62129453998121) (lf 125355600674856)) (node (node (lf 84672462880915) (lf 1053967665184194660) (lf 84672462880915) (lf 84672462880915)) (lf 98531217785703672605851654) (lf 206716307046488) (lf 14228111444)) (node (node (lf 1008894837821505680) (lf 7231790286609372577804) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14966989007) (lf 3547567) (lf 1053928081826037788)) (node (node (lf 26941055131661) (lf 8560181070686570725444) (lf 26941055131661) (lf 26941055131661)) (lf 696349) (lf 3187075) (lf 918836585410691130)))) (node (node (node (node (lf 286731) (lf 918839885556187200) (lf 286731) (lf 286731)) (lf 11879702695) (lf 123710025179297) (lf 1138774)) (node (node (lf 253963) (lf 1080976068808933452) (lf 253963) (lf 253963)) (lf 106115691405487) (lf 1925325) (lf 12080431156)) (node (node (lf 10671595675) (lf 5903633718300100444168) (lf 10671595675) (lf 10671595675)) (lf 44535120437257) (lf 3293455) (lf 983142)) (node (node (lf 1026919682631024772) (lf 8560054943508725055508) (lf 1026919682631024772) (lf 1026919682631024772)) (lf 123709085556881) (lf 3178845) (lf 8634031081983163662376))) (node (node (node (lf 1335443) (lf 1008918473160097864) (lf 1335443) (lf 1335443)) (lf 91880723694654925561987088) (lf 1876165) (lf 9329115208)) (node (node (lf 1695903) (lf 116556689096788) (lf 1695903) (lf 1695903)) (lf 106115624206496) (lf 110620845065368920025317422) (lf 12885884992)) (node (node (lf 4228128799) (lf 7305703361494888349704) (lf 4228128799) (lf 4228128799)) (lf 15772246211) (lf 3162407) (lf 864776897207730204)) (node (node (lf 2751782921) (lf 8560262112390119358490) (lf 2751782921) (lf 2751782921)) (lf 52232775721043) (lf 3457383) (lf 864785694508711980))) (node (node (node (lf 1613957) (lf 125352379449416) (lf 1613957) (lf 1613957)) (lf 1482805) (lf 62129454243881) (lf 125354795368476)) (node (node (lf 10805715081) (lf 123153758863456) (lf 10805715081) (lf 10805715081)) (lf 97926681079912863791333380) (lf 1657386792259289136) (lf 13691043916)) (node (node (lf 14966579351) (lf 8781587002582412951560) (lf 14966579351) (lf 14966579351)) (lf 5436465227) (lf 3391797) (lf 954848890963263516)) (node (node (lf 1044931881915957384) (lf 7969786166841337839658) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 15034163412) (lf 3457393) (lf 1008905279020531764))) (node (node (node (lf 756683911430455428) (lf 1080976068271849548) (lf 756683911430455428) (lf 756683911430455428)) (lf 1531963) (lf 16108036324) (lf 11275272232)) (node (node (lf 117108525670547) (lf 128650914381926) (lf 117108525670547) (lf 117108525670547)) (lf 113263053914246) (lf 210015244501054) (lf 15704342614)) (node (node (lf 1368227) (lf 7969660049559096819724) (lf 1368227) (lf 1368227)) (lf 16040714443) (lf 3227975) (lf 1080949680529866780)) (node (node (lf 11879686315) (lf 8560262135479863541828) (lf 11879686315) (lf 11879686315)) (lf 69825498701911) (lf 3383707) (lf 8412670162993851039802)))) (node (node (node (node (lf 548899) (lf 8855392024062220468288) (lf 548899) (lf 548899)) (lf 12819226795) (lf 123709957996704) (lf 16107233392)) (node (node (lf 81605370723245044590002182) (lf 1026937269984608340) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12819325103) (lf 1974445) (lf 12080627764)) (node (node (lf 12550627475) (lf 5903651732698609958920) (lf 12550627475) (lf 12550627475)) (lf 48933703852041) (lf 3211543) (lf 1032312)) (node (node (lf 10846892702916925472774) (lf 7674737328758622568468) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1080978823360118928) (lf 3318163) (lf 8855464068462118993960))) (node (node (node (lf 1089541) (lf 112158239719496) (lf 1089541) (lf 1089541)) (lf 132504104607919) (lf 61029808365607) (lf 123151745466379)) (node (node (lf 1140957193) (lf 1080980467258097748) (lf 1140957193) (lf 1140957193)) (lf 5033730115) (lf 131957436268750) (lf 704584)) (node (node (lf 6375596059) (lf 7674728314962298044424) (lf 6375596059) (lf 6375596059)) (lf 5436448843) (lf 3309863) (lf 85769960620060)) (node (node (lf 7046832169) (lf 8191327234213792120864) (lf 7046832169) (lf 7046832169)) (lf 12617996333166656897094) (lf 3359083) (lf 918828890037256236))) (node (node (node (lf 581639) (lf 8456552520) (lf 581639) (lf 581639)) (lf 1564839) (lf 66528037642341) (lf 10469965852)) (node (node (lf 14027071633) (lf 1080987063925211232) (lf 14027071633) (lf 14027071633)) (lf 1026937276964839618) (lf 132507191877809) (lf 13691240524)) (node (node (lf 10625612834976808796176) (lf 8781695088973470040072) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 5302214727) (lf 3277113) (lf 85769960734748)) (node (node (lf 90068884478223274941366282) (lf 8781541985277836836906) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14966939803) (lf 3391859) (lf 918833288083767348))) (node (node (node (lf 221195) (lf 1008918474770874444) (lf 221195) (lf 221195)) (lf 105015911211163) (lf 16108036264) (lf 116559775957036)) (node (node (lf 117110136283269) (lf 128651317149802) (lf 117110136283269) (lf 117110136283269)) (lf 44535120453701) (lf 3318163) (lf 125359358771296)) (node (node (lf 12148088995) (lf 7305631306099873546252) (lf 12148088995) (lf 12148088995)) (lf 1712209) (lf 3162443) (lf 774711502937882664)) (node (node (lf 1433647) (lf 8560226107782356140102) (lf 1433647) (lf 1433647)) (lf 12913153249393488019486) (lf 1105931) (lf 1026922976467779642)))) (node (node (node (node (lf 1335429) (lf 1026926276210622528) (lf 1335429) (lf 1335429)) (lf 16040583343) (lf 7181492323) (lf 92368305700904)) (node (node (lf 1433745) (lf 1026937270118940756) (lf 1433745) (lf 1433745)) (lf 4362592305) (lf 1080992568731861164) (lf 12885491776)) (node (node (lf 88521223397525) (lf 7453232278088559411208) (lf 88521223397525) (lf 88521223397525)) (lf 12175202411205714526218) (lf 3195163) (lf 774704905868115996)) (node (node (lf 10847144907794593103878) (lf 8191075027137100775446) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1744981) (lf 3375461) (lf 1080956277599633448))) (node (node (node (lf 4630618117) (lf 116555078336584) (lf 4630618117) (lf 4630618117)) (lf 106114751733905) (lf 13208364209916567142438) (lf 92369446043676)) (node (node (lf 3288473609) (lf 1080989262411497558) (lf 3288473609) (lf 3288473609)) (lf 13624713411) (lf 131407344681134) (lf 15704342600)) (node (node (lf 10805829787) (lf 7969885227341442498568) (lf 10805829787) (lf 10805829787)) (lf 44535388872717) (lf 3375405) (lf 8633995046589074866204)) (node (node (lf 11342766217) (lf 8560081975002093977638) (lf 11342766217) (lf 11342766217)) (lf 66526426882133) (lf 3162479) (lf 954857687458938924))) (node (node (node (lf 1630343) (lf 131949851967560) (lf 1630343) (lf 1630343)) (lf 4362510377) (lf 66527500738601) (lf 11274879016)) (node (node (lf 1812127763) (lf 1080989262411513956) (lf 1812127763) (lf 1812127763)) (lf 1026937276964839556) (lf 1085498367650955440) (lf 14227914836)) (node (node (lf 123708011454623) (lf 6124985642184786214924) (lf 123708011454623) (lf 123708011454623)) (lf 7449731143) (lf 3244351) (lf 8634103132980131954716)) (node (node (lf 8633913991695816810634) (lf 8781695110963702595632) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 794709) (lf 3424633) (lf 7822284280641524072506))) (node (node (node (lf 1269899) (lf 8855464088253328293964) (lf 1269899) (lf 1269899)) (lf 104466155389082) (lf 1630363545429098570) (lf 102266661453876)) (node (node (lf 954862087519248516) (lf 5682227753418909384712) (lf 954862087519248516) (lf 954862087519248516)) (lf 48933703852103) (lf 3178761) (lf 15033417824)) (node (node (lf 12148088965) (lf 7674737324360576057356) (lf 12148088965) (lf 12148088965)) (lf 62128917192781) (lf 3342667) (lf 1026913080728682536)) (node (node (lf 7449485359) (lf 8560262142076933308496) (lf 7449485359) (lf 7449485359)) (lf 123160269275294) (lf 11543830572) (lf 1080966173204283450))))) (node (node (node (node (node (lf 286725) (lf 8412634137495366893632) (lf 286725) (lf 286725)) (node (lf 7449468967) (lf 8781695136252470034526) (lf 7449468967) (lf 7449468967)) (lf 53332689952801) (lf 1138760)) (node (node (lf 253969) (lf 112158239932492) (lf 253969) (lf 253969)) (lf 96114251527134608856825886) (lf 130857655943338) (lf 12080300084)) (node (node (lf 1269787) (lf 7674512142180183867400) (lf 1269787) (lf 1269787)) (lf 57729259986953) (lf 3162383) (lf 15301853284)) (node (node (lf 1026919682631073954) (lf 8781695091172493295628) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 101553901350691461298454544) (lf 3342673) (lf 92367433039912))) (node (node (node (lf 1204363) (lf 105561572966464) (lf 1204363) (lf 1204363)) (lf 62125695672361) (lf 195720049893444) (lf 9060532296)) (node (node (lf 1433735) (lf 1053958868151615572) (lf 1433735) (lf 1433735)) (lf 106115624206496) (lf 69826438324327) (lf 12885737536)) (node (node (lf 1302559) (lf 7674611221371986198536) (lf 1302559) (lf 1302559)) (lf 15772262603) (lf 3277089) (lf 837755300651417628)) (node (node (lf 3288670247) (lf 7305793443383040573466) (lf 3288670247) (lf 3288670247)) (lf 14497259668) (lf 3359079) (lf 837764096744439852))) (node (node (node (lf 1155205) (lf 123153356161096) (lf 1155205) (lf 1155205)) (lf 8855301943827497287824) (lf 57731273498665) (lf 116558702215196)) (node (node (lf 82209907429036952849055752) (lf 1053965465221382240) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 55530505183301) (lf 62129454063665) (lf 13690912844)) (node (node (lf 12819095707) (lf 8560199052099731406856) (lf 12819095707) (lf 12819095707)) (lf 14027432133) (lf 3309873) (lf 954848889755303964)) (node (node (lf 11879653513) (lf 8191327237512327004198) (lf 11879653513) (lf 11879653513)) (lf 66526963769429) (lf 3375473) (lf 1080958476622889004))) (node (node (node (lf 9740205152083120300038) (lf 954875279242330188) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1405189058732654632) (lf 66527500509225) (lf 11275124776)) (node (node (lf 1220629) (lf 1053967665586847844) (lf 1220629) (lf 1220629)) (lf 98531217821735768226848774) (lf 69826438225983) (lf 15033172054)) (node (node (lf 1335331) (lf 7305577262904345001996) (lf 1335331) (lf 1335331)) (lf 16040730831) (lf 3227973) (lf 85769960865820)) (node (node (lf 164929965760554) (lf 8560199085085080240196) (lf 164929965760554) (lf 164929965760554)) (lf 630813) (lf 3219847) (lf 8633995063081749282874)))) (node (node (node (node (lf 548875) (lf 954868679890862144) (lf 548875) (lf 548875)) (lf 12819243183) (lf 123709622460577) (lf 15033491552)) (node (node (lf 385055) (lf 1080976069211586636) (lf 385055) (lf 385055)) (lf 106115691405471) (lf 1925293) (lf 128654940913716)) (node (node (lf 10537361555) (lf 7305586267904576503816) (lf 10537361555) (lf 10537361555)) (lf 48933166948361) (lf 3326223) (lf 131957099724906)) (node (node (lf 1026919682631073924) (lf 8560081965106489327636) (lf 1026919682631073924) (lf 1026919682631073924)) (lf 132506252353681) (lf 3211615) (lf 8855392010868080934952))) (node (node (node (lf 1597587) (lf 1026932871938015304) (lf 1597587) (lf 1597587)) (lf 91882494582086001678942224) (lf 61029942616135) (lf 9060728904)) (node (node (lf 1695919) (lf 8855491114249139077204) (lf 1695919) (lf 1695919)) (lf 12953452704) (lf 110621361578709332567638062) (lf 12885934144)) (node (node (lf 6375612447) (lf 7969786148149640167432) (lf 6375612447) (lf 6375612447)) (lf 8634004080183119200394) (lf 3211559) (lf 918820090991411228)) (node (node (lf 7046766631) (lf 8781695098869074690074) (lf 7046766631) (lf 7046766631)) (lf 52232775721031) (lf 3228009) (lf 864785694911365164))) (node (node (node (lf 73735) (lf 128649974825032) (lf 73735) (lf 73735)) (lf 169328347856916) (lf 66527500755017) (lf 10469818396)) (node (node (lf 11879456905) (lf 8855491120846208843872) (lf 11879456905) (lf 11879456905)) (lf 117111747289283) (lf 16175194345) (lf 128656551526476)) (node (node (lf 14966841503) (lf 8191327221019652587528) (lf 14966841503) (lf 14966841503)) (lf 5436465223) (lf 3424565) (lf 954848891365916700)) (node (node (lf 1400875) (lf 7969876238833885413418) (lf 1400875) (lf 1400875)) (lf 1777876) (lf 3482023) (lf 7822338320538517733428))) (node (node (node (lf 92368171745412) (lf 112158239801420) (lf 92368171745412) (lf 92368171745412)) (lf 34638576115755) (lf 131957033566376) (lf 11275321384)) (node (node (lf 117110136283283) (lf 131949449314406) (lf 117110136283283) (lf 117110136283283)) (lf 13356253318) (lf 1720444884026638398) (lf 16107044950)) (node (node (lf 1400995) (lf 8191020978444014092300) (lf 1400995) (lf 1400995)) (lf 14966972615) (lf 3260743) (lf 1080949680932519964)) (node (node (lf 1417387) (lf 8781695121958818873412) (lf 1417387) (lf 1417387)) (lf 69825498701855) (lf 3408255) (lf 954865383637680186)))) (node (node (node (node (lf 1106053) (lf 1026926275002662976) (lf 1106053) (lf 1106053)) (lf 16040452267) (lf 123709555343520) (lf 1106040)) (node (node (lf 1187979) (lf 116556286312532) (lf 1187979) (lf 1187979)) (lf 12819325087) (lf 1876173) (lf 105565599039546)) (node (node (lf 6862900449933387776138) (lf 7969687068957837836296) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 57729796874249) (lf 3227927) (lf 7822176177757792567324)) (node (node (lf 88859811084653856798556166) (lf 8191246162823429537812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1080987069898670224) (lf 3342687) (lf 1026913082071089192))) (node (node (node (lf 872488965) (lf 112158642372680) (lf 872488965) (lf 872488965)) (lf 106114751766697) (lf 61029808136231) (lf 8456421387)) (node (node (lf 2214731789) (lf 116556689244244) (lf 2214731789) (lf 2214731789)) (lf 5033746499) (lf 131957436268718) (lf 15033172040)) (node (node (lf 4228112407) (lf 7969876220142187741192) (lf 4228112407) (lf 4228112407)) (lf 44535388921869) (lf 3326247) (lf 85770363273244)) (node (node (lf 57727649128457) (lf 8560262115688654241824) (lf 57727649128457) (lf 57727649128457)) (lf 1777753) (lf 3391851) (lf 918828890439909420))) (node (node (node (lf 1122439) (lf 1080992560946430024) (lf 1122439) (lf 1122439)) (lf 1564823) (lf 62129454227529) (lf 10470015004)) (node (node (lf 14027202705) (lf 1080987064327864416) (lf 14027202705) (lf 14027202705)) (lf 954875284410613892) (lf 16175145169) (lf 14227783764)) (node (node (lf 10625756967207516225564) (lf 5534689831825006821388) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 6375989323) (lf 3309881) (lf 8412724189696705167388)) (node (node (lf 129205167038635) (lf 8560262121186212380714) (lf 129205167038635) (lf 129205167038635)) (lf 1818826) (lf 3252619) (lf 8265096207105371308084))) (node (node (node (lf 352267) (lf 1008918475173527628) (lf 352267) (lf 352267)) (lf 12752216234) (lf 131957033566376) (lf 11543429164)) (node (node (lf 810733704834072708) (lf 131949852033136) (lf 810733704834072708) (lf 810733704834072708)) (lf 48933166964805) (lf 3449251) (lf 15033221216)) (node (node (lf 15369314467) (lf 8560009903114404757516) (lf 15369314467) (lf 15369314467)) (lf 62127843434569) (lf 3195211) (lf 7084387486198430908456)) (node (node (lf 3288719403) (lf 8191327255104513048646) (lf 3288719403) (lf 3288719403)) (lf 12913288357932668928030) (lf 9060286475) (lf 1026922977675739194)))) (node (node (node (node (lf 1597573) (lf 1026926276613275712) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 1876069) (lf 1080956277062172679)) (node (node (lf 1695889) (lf 8634103163766457532500) (lf 1695889) (lf 1695889)) (lf 4362592289) (lf 1957999) (lf 112163071557696)) (node (node (lf 86322065875085) (lf 7969741112153366380552) (lf 86322065875085) (lf 86322065875085)) (lf 99740291179273090748661770) (lf 3277083) (lf 7822230220953321111580)) (node (node (lf 11342766243) (lf 7969885235038023893014) (lf 11342766243) (lf 11342766243)) (lf 5704818709) (lf 3391845) (lf 92367433433128))) (node (node (node (lf 10000343173) (lf 116556286296136) (lf 10000343173) (lf 10000343173)) (lf 132504104607913) (lf 1908841) (lf 94568469331996)) (node (node (lf 5435957257) (lf 125352379449430) (lf 5435957257) (lf 5435957257)) (lf 13624729795) (lf 1974385) (lf 16107044936)) (node (node (lf 10805829783) (lf 8191246156226359771144) (lf 10805829783) (lf 10805829783)) (lf 114912724082885) (lf 3522861) (lf 8855355975473992138780)) (node (node (lf 15637749927) (lf 7969885243834116915238) (lf 15637749927) (lf 15637749927)) (lf 53332287348809) (lf 3260783) (lf 1008900880974135340))) (node (node (node (lf 9740061023700435124228) (lf 8412670172889455689804) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8120705077) (lf 57731139051561) (lf 112161460944936)) (node (node (lf 10134659219) (lf 125352379465828) (lf 10134659219) (lf 10134659219)) (lf 1630279) (lf 811091) (lf 128657088397396)) (node (node (lf 106113677893777) (lf 6272559594774731063308) (lf 106113677893777) (lf 106113677893777)) (lf 7449862223) (lf 3277119) (lf 8855464061865049227292)) (node (node (lf 8633913990596238000266) (lf 8781695118660283990078) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 794701) (lf 3449251) (lf 8412580091001303466042))) (node (node (node (lf 1400971) (lf 1026932873280389196) (lf 1400971) (lf 1400971)) (lf 1564735) (lf 1630363545429098538) (lf 105565196386356)) (node (node (lf 1252017190627065862) (lf 7305541231908302716936) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 57729796874311) (lf 3227913) (lf 15301656676)) (node (node (lf 15369412777) (lf 8560181039900245147660) (lf 15369412777) (lf 15369412777)) (lf 62128917192777) (lf 3178833) (lf 92365822427176)) (node (node (lf 3154468903) (lf 8781623070961850581072) (lf 3154468903) (lf 3154468903)) (lf 1843297) (lf 12080701492) (lf 102263038083130))))) (node (node (node (node (node (lf 548869) (lf 918839883945574464) (lf 548869) (lf 548869)) (lf 7449600047) (lf 12986944728738332016672) (lf 14228185172)) (node (node (lf 385041) (lf 8855491109851092566092) (lf 385041) (lf 385041)) (lf 11732696719620923834398) (lf 1974507) (lf 123157382692916)) (node (node (lf 10404098780955983101962) (lf 8559955857719852957704) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 48933703852101) (lf 3244303) (lf 15704342630)) (node (node (lf 1026915284316078212) (lf 8191029990041315360788) (lf 1026915284316078212) (lf 1026915284316078212)) (lf 123709085573325) (lf 3490133) (lf 918826691014000680))) (node (node (node (lf 1335435) (lf 954875276826345544) (lf 1335435) (lf 1335435)) (lf 62126769446957) (lf 1908965) (lf 128652189450312)) (node (node (lf 1695879) (lf 1080980466318491732) (lf 1695879) (lf 1695879)) (lf 12953567408) (lf 69826438291535) (lf 128655746220096)) (node (node (lf 2214846491) (lf 7969759126551875895304) (lf 2214846491) (lf 2214846491)) (lf 13893198019) (lf 3293473) (lf 837755301054070812)) (node (node (lf 26940786663433) (lf 8560172040397571784730) (lf 26940786663433) (lf 26940786663433)) (lf 14295793812) (lf 3408231) (lf 7822284272944942678060))) (node (node (node (lf 1220741) (lf 125351171489864) (lf 1220741) (lf 1220741)) (lf 8855301943827363070096) (lf 66528037642343) (lf 10469687324)) (node (node (lf 10805715085) (lf 1080987063388258400) (lf 10805715085) (lf 10805715085)) (lf 55531042054213) (lf 1657386792662138960) (lf 123158993305676)) (node (node (lf 14966579355) (lf 7969930263337716285448) (lf 14966579355) (lf 14966579355)) (lf 936861435992506508) (lf 3326257) (lf 8634031075386093895708)) (node (node (lf 15637815465) (lf 8560262118987189125158) (lf 15637815465) (lf 15637815465)) (lf 66526426865737) (lf 3408241) (lf 94566456688684))) (node (node (node (lf 756683911430455428) (lf 954875279644983372) (lf 756683911430455428) (lf 756683911430455428)) (lf 171531867521064) (lf 108807456308923179341512744) (lf 128654135607336)) (node (node (lf 46732801187861) (lf 1080989262948466788) (lf 46732801187861) (lf 46732801187861)) (lf 98531217821735768159698950) (lf 210015244632158) (lf 15301640278)) (node (node (lf 2886000675) (lf 7453151215494289850380) (lf 2886000675) (lf 2886000675)) (lf 13893198023) (lf 3162439) (lf 85770363519004)) (node (node (lf 164929965760524) (lf 7969930296323065118788) (lf 164929965760524) (lf 164929965760524)) (lf 1567305452520833052) (lf 3416479) (lf 918836586618650682)))) (node (node (node (node (lf 286739) (lf 954868680964603968) (lf 286739) (lf 286739)) (lf 16040468655) (lf 123709958062288) (lf 15301927012)) (node (node (lf 647199) (lf 112158642733132) (lf 647199) (lf 647199)) (lf 12953575599) (lf 1974501) (lf 131953475846196)) (node (node (lf 12550643867) (lf 7969669054559328321544) (lf 12550643867) (lf 12550643867)) (lf 57729259970569) (lf 3522833) (lf 15704457322)) (node (node (lf 1368103) (lf 7305793440084505690132) (lf 1368103) (lf 1368103)) (lf 1080987069898670284) (lf 3244383) (lf 954855488033030184))) (node (node (node (lf 1597603) (lf 112157031759944) (lf 1597603) (lf 1597603)) (lf 91882494649641645491159056) (lf 61029942616103) (lf 9329164360)) (node (node (lf 7600842271574581133446) (lf 1053958869091172436) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1597507) (lf 110621361578709332299202606) (lf 13690830920)) (node (node (lf 2080595991) (lf 8560081958509419560968) (lf 2080595991) (lf 2080595991)) (lf 1679437) (lf 3227943) (lf 954848888547246108)) (node (node (lf 57727112241161) (lf 8560172043696106668064) (lf 57727112241161) (lf 57727112241161)) (lf 48934106488855) (lf 3309929) (lf 8412634126500250615852))) (node (node (node (lf 188423) (lf 131948912361544) (lf 188423) (lf 188423)) (lf 1482900) (lf 66527500754985) (lf 128653330300956)) (node (node (lf 14026940553) (lf 1053965466160939104) (lf 14026940553) (lf 14026940553)) (lf 125908377182403) (lf 132507192074449) (lf 131955086458956)) (node (node (lf 1318945) (lf 8560262102494514708488) (lf 1318945) (lf 1318945)) (lf 6376005711) (lf 3178809) (lf 1026906483659030556)) (node (node (lf 58827831877675) (lf 8560172049193664806954) (lf 58827831877675) (lf 58827831877675)) (lf 1835225) (lf 3539313) (lf 8412634130898297126964))) (node (node (node (lf 92368641532038) (lf 8412724216084984234060) (lf 92368641532038) (lf 92368641532038)) (lf 34638576050203) (lf 131957033566376) (lf 11543314476)) (node (node (lf 99516339626117) (lf 8456700006) (lf 99516339626117) (lf 99516339626117)) (lf 13826056326) (lf 3187075) (lf 983126)) (node (node (lf 11476983971) (lf 8559955859918876213260) (lf 11476983971) (lf 11476983971)) (lf 16040714439) (lf 3293511) (lf 85770363666460)) (node (node (lf 11879686285) (lf 8560199086184591867974) (lf 11879686285) (lf 11879686285)) (lf 69825364418639) (lf 3441023) (lf 102261427191866)))) (node (node (node (node (lf 1138821) (lf 8634103152771341254720) (lf 1138821) (lf 1138821)) (lf 12819226791) (lf 6913040483) (lf 1138808)) (node (node (lf 1187975) (lf 8412724220483030745172) (lf 1187975) (lf 1187975)) (lf 864796144299262110) (lf 1876141) (lf 112162668904506)) (node (node (lf 1286173) (lf 6272640657369000624136) (lf 1286173) (lf 1286173)) (lf 57730333745161) (lf 3277079) (lf 756690507358601244)) (node (node (lf 10847144904496058220550) (lf 7674755343157132083220) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1080987069898653840) (lf 3490145) (lf 1080956277062680616))) (node (node (node (lf 1409359877) (lf 116554004594760) (lf 1409359877) (lf 1409359877)) (lf 106114751766673) (lf 13208364209916567371846) (lf 128651921014886)) (node (node (lf 3288473613) (lf 1026943867054456918) (lf 3288473613) (lf 3288473613)) (lf 5570650179) (lf 1080995317913600174) (lf 15301640264)) (node (node (lf 6375596055) (lf 8560172030501967134728) (lf 6375596055) (lf 6375596055)) (lf 42336231399437) (lf 3195179) (lf 8412634117704157593628)) (node (node (lf 7046766601) (lf 8781695102167609573408) (lf 7046766601) (lf 7046766601)) (lf 53332287348821) (lf 3441003) (lf 954857685848326188))) (node (node (node (lf 1237127) (lf 128651317035080) (lf 1237127) (lf 1237127)) (lf 1368215) (lf 62129454227497) (lf 98967321215016)) (node (node (lf 1204243) (lf 123153759010912) (lf 1204243) (lf 1204243)) (lf 1026932878448541828) (lf 16175145137) (lf 123159530176596)) (node (node (lf 10625756967207516225552) (lf 5682263784414951669772) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 7449731147) (lf 3473723) (lf 1008892086491807772)) (node (node (lf 6862972516324592599178) (lf 8781695107665167712298) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1818778) (lf 3375481) (lf 954862083894837300))) (node (node (node (lf 614411) (lf 1026932872072429644) (lf 614411) (lf 614411)) (lf 12752216218) (lf 1925227) (lf 128654404042796)) (node (node (lf 954848892909928580) (lf 5460866824533992112136) (lf 954848892909928580) (lf 954848892909928580)) (lf 57729259987013) (lf 3482023) (lf 131956428636256)) (node (node (lf 15369412771) (lf 7674638245168773726220) (lf 15369412771) (lf 15369412771)) (lf 53331750395977) (lf 3244363) (lf 7822284270745919422504)) (node (node (lf 3288719399) (lf 8560262136579375169606) (lf 3288719399) (lf 3288719399)) (lf 15101321423) (lf 10470088732) (lf 1026922978078392378)))) (node (node (node (node (lf 1204359) (lf 105561170165824) (lf 1204359) (lf 1204359)) (lf 62125695688749) (lf 1603338648727339076) (lf 1080956277062172683)) (node (node (lf 1433739) (lf 8855464092651374805076) (lf 1433739) (lf 1433739)) (lf 35738356162593) (lf 62129856929895) (lf 12885606464)) (node (node (lf 88521223348365) (lf 8560036922513145774088) (lf 88521223348365) (lf 88521223348365)) (lf 12175328513094792527882) (lf 3326235) (lf 810733702887145500)) (node (node (lf 11745435815) (lf 8191327228716233981974) (lf 11745435815) (lf 11745435815)) (lf 12544182333624451366932) (lf 3424613) (lf 810742499382820908))) (node (node (node (lf 1122437) (lf 116556688949320) (lf 1122437) (lf 1122437)) (lf 7084346957107568115856) (lf 62129454243941) (lf 98966515908636)) (node (node (lf 3288604689) (lf 128649974825046) (lf 3288604689) (lf 3288604689)) (lf 111063963566275) (lf 62129856913489) (lf 983112)) (node (node (lf 12819112095) (lf 8560181037701221892104) (lf 12819112095) (lf 12819112095)) (lf 14027432139) (lf 3178801) (lf 918820093944234012)) (node (node (lf 97318121824393) (lf 8560199068592405823526) (lf 97318121824393) (lf 97318121824393)) (lf 66526963769431) (lf 3285391) (lf 1026915281094344748))) (node (node (node (lf 9740205138888510980100) (lf 954875278034370636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8120606761) (lf 66528037642313) (lf 116559507521576)) (node (node (lf 10403094675) (lf 125352782119012) (lf 10403094675) (lf 10403094675)) (lf 56630687899719) (lf 811059) (lf 131955623329876)) (node (node (lf 123708011454621) (lf 6493920523659648335884) (lf 123708011454621) (lf 123708011454621)) (lf 14027448523) (lf 3309887) (lf 1026906485001322524)) (node (node (lf 8633913991695749628042) (lf 7674737355146901635140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 794653) (lf 3473785) (lf 864793391090106426))) (node (node (node (lf 1663115) (lf 1026932873683042380) (lf 1663115) (lf 1663115)) (lf 69823350956091) (lf 1630363545428901930) (lf 12080185396)) (node (node (lf 10256777031044682629126) (lf 7969624018563054534664) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 44535120453641) (lf 3260681) (lf 128658162139236)) (node (node (lf 15369314437) (lf 8781587004781436207116) (lf 15369314437) (lf 15369314437)) (lf 62127843385361) (lf 3211601) (lf 1053934678895558696)) (node (node (lf 4228243499) (lf 8781695128555888640080) (lf 4228243499) (lf 4228243499)) (lf 6510338137) (lf 12886007872) (lf 954868679756546112))))))
set_option maxRecDepth 524288 in
private def p17105 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2a6e2cc850d09f615c4030800705c1289e0fb842f0982289c0ca4a91876203fa2bec5990af92a3e10d84b8951713f40304a878a6214941314a83843629c61b780ae94d310a416c45eb80ba292c52c45e7948e140402e4069807e01a22f1c52f148117762a885228a7314e42ae82828bab01442f3452b80a214aa08fc053023d145603885148ba307e454145cd80ee2a3a2e1c203153517060298a708b7f0d545344301887a0c022ddc05b155916e60948a908b6704a4543431186260c42030c04d00c10176026805c80c70134031405f809a017a032c04d00c9064e028819283a701d40e9410780e6041a084c07302110b8e02982e2863b01dc18e42e180a60b82173c05305cd0b9602982e4832f01440cb419580a206520ccc051033103fe02780fe81fb013c07e431b80ee0c6a18fc077063d16a62ee85a88b3f17742cf45ad8baa16b22a8c5d50aa116662f18a8a8ae7178c2dd45638bc615ca062c563018914f62b1853c8b2f16642cb45878b32161a2d8c5cd0b7116ae2e685aa89c317ac27045af8bd616ca2d2c5eb0b4915862b085c28b2b15842d845938ac216522c2c5610b0916462c985c08b17164c2d745558b2615522a9c5bf0b2114962df85528a1f16fc29244e18ba213821f3c58b07cd031628780c494bf02e40268a5e948301445204a5981b6013c52c4aa386c22a8a518c07d146128ce03e8a329427016c509432d80fe0cb20d0c0590341077e03e81de83af01f40eb41d980fa07620edc07d03b5077603e81dc80df0154037408380f2020a081c0570205045603d811485db016c17642ef80b60bba174c2bd05d12af60678a1e819701040654a5f94be017255dc03f019529ee098805114f50bae00f802d05d52ae60a0840b02c50bc602d82f0956f069c55b455b94c2156a2afc5930abd2ade05d8532956b04bc299457b8ac215ea559c07b028e2aaa558c0cd00cd01ae01f806a955f05ac0c34a2f842a12ea0cdc051033528562248a2e8a1300fc50a40938a12024a556c0d506c202ba555c0d515530d8c0574a5b809a024c0268a5a954f130c1c14aa58ace13ea551c05905dd174e2e985a683df07bc0ab4a8f856a2a3a295c52b012529060fe8a408bcb035455045698ad215d62f28574954301f410480ae953f06ac282c04d012614142f184fb00c200142f347e3894a1f8a54ec059041602ba54dc13100e62a5a54cc0d108292a5e06d8100952b127c42b4a938696013415a82ff05c5141e28380928afb15f41c14a499492024a283c50709fa0182286c50d01252a4602680fe951f11e418f4a1d880a2872546c4fd0b012a2e28280929513024c28285e30a7e0a8411745e7948606522e9c5e70ba61382543c0b9034e07dc2994a85809a00e4187805e95070a7c1174a4d853a0a1a299c04d14ce164c2998193001e00145264a67809a140428c8a668a5714ac0cc455d8b7e1572540c4d90485293e0498a4f02ad29fe0f0823e94fb015c0a581028acb17542b245718ac215c250ec093070a28742824a5f94be054a53dc0db01f9074603a81d094f3013405c812902a603f40f7ca610a45020603c80c903de020253bc68d0dba039c32745db8bba176a285c50b0125010e15680c7008529d601f806c94e70d94057403d807a01b2514c03f145129c60b38435033514be2ea852e94bf148c27ec5d509f90406027809314be0402535ca3f045917a62cd84f989f217a42754a5d941a166a040c045010114de2f285368a57297429744f382be0ab2277c05114d5047e295853309de13cc27d856f023d29be2838092823f047c030456b8baa15aa536c5330b2615ba535c167032929a615a83b105cd14560278035016628f2278c04f017606c404985050a0e13bc27884fb0a2a299e02e800301f9287e01f8a1e94cb01fc1af80ae94c7296c0494a618baa145252fc51514bb17542834a5b8a12288407e454589e6151208fc00705c5010e03c811f008514462f18510947b01740498a3d09f514762df851c94b304bc07e4a57854208aa52ac5e30a55019e02a80668a37179428d45678bc6159a529c2a3052d2926524850a94a3024c527ca3d0a41145e28b85bf0a61293607e805d149714442f184fa831b01f40c64a498326291e2798532948b057c20945b58bce16d2521c533012613cc285418d8426076a0c2c18500360632520c167032528fe049853f147b178c2824043808602021cbc39709d101b602a806c9477016410b816b0341172e2f884c909ef13dc2e54a3989d2283e50784e289eb17a42f784f909ea17142d484c9034a10e251bc44d09c5152e2f3854a93fb12844fe4a3582be10522c4c5eb0b1115362ee854c9467084c0eb4a3184220762517c4e7072f131c2f485eb0b890e3e1c7809d072d28b613b8279145701f40b6821303b128a602a81c900d90c06180894705fa24ea180c31112920c0449c4a27845a14ac2f1853e8ab3178c2ac4a25813a02ac0b1431186220bec49f4a238ada28862df851693330284053803085d3016c1b382e8932b0dc405749879332261c1d789948197032c034c05500d101ae02a80cd038a01aa50fc055039201aa50ec5e30af9286e10784b894330d8450bc05b05720baa50ac055019e01a2509c36105d128462ec859d8bce1672507c5d7141b17ac2f44a0b844e132a504c22703c9281e1bc837d10e5) (q (ReplayFast.packedGroup 6 0x21863a583e510c91d1e43083e50e8d201e12e880697af0d7c1964bd584ba20125e9c2bd06ce0cb2232c465089a1e425e8c35f081d2f3e0a28296979b111c2714bcb88be138a5e4c4a3088e28e2069c0d307292f1e22984c8978b128c27348ad915a128c4524bc3894212944274bc184062e02463c4a1094a231a453c4a1094a229a188c0e70ca90c0618083108afb030c2be4bbf95420a9a333c25f0ccd2ef624f88aa973f0b7c21b4855973e21525ddc4a1147116c62d885f109d12ee625184e895f710c45c643c395f6138a1dbc3c3076e1aca5dbc25d0e510e0605e8380956b06ac55a4b0f887e2c3a2b6c0bd0ad92e060d5853296c707e45b14b1781862c5a59ac0511669295e05f8a568b7f04dc2df4ae586b62b9253dc20314f5289e0d48a26956f07dc55b4a9586e62a525bbc30516ed0c5e5c08316976b04cc0844b3786b62cda595c441165526ee06a89ba966308345984b3982822ce2540c0d51501174605f85d08b9b0d4c2e645c1840217025c9c04b17252ece09e8102976310fc5884baf80960b5a5d6c32d05760e9a5d5c435023d240e1b68a168bcf111458841979206065a06cc0bb023d00de0d580d9006e2eac07e808d010a179c0cc4bab806e06ac28c8a21148e13fc0cc808700b92ea6525805e974f0dac5d2c215090612da08fc903023d2d7e0b38b5e9747097433d4ba188aa112422f88dc952b0bfc4f14853973e2a544294b9f89461284426444b8896111c230877c88971e0c2258850973b111c35c430196f20c025cdc27903d228b25bfc69b04ba19fa188cb7912920c444a74b7996fe2de25ccc881058a21325cbc43f08aa114c4284849909621244234b95969e13225c9c1c703d210a45c8c16d030d2e3e0a380fa971b283c2734a3182de28c225ac2030a5512ce25980ad09692c3e20b8b1109462c3a5c5c01d05e12da621a8b68971304a405f8100970f04dc54849e393c60c2c18789f293c7277c18a89e296ef0bf45bb4b85894610da5c1c0bb034e07dc2cc810109f6000c02e43179706278418b89e297070c3418789f697030be4182830313d52dfe18182ff060a27ea5bec1670ba913be0fe84ee96f7029c04b8345131e0e4a16ac023002a0b6424a82d496f32de4189831513ed2de64f8831713e52dde17b893296eb15d42964aed840614ca552c12912a929a6011801514d12a5e28880fc931f008c00a8491091e0b5a275c27f09d525360978a969207004c0028aa49203016c48082ff0616263a480c05b00aa240c17989008c470f6c311493d85622bb2488c05b00ae01544a68911075e24f25b9c19b0a2e03fa5b6c097014e2db25b8c0150042125424c818a96df184430182df0c112db626a83948adb13fc2b682ff05c2001c02f428382560a0a5b5c1f70ba9047e08f819496d308140ca438187022a2e54585808acb15942bb4b6793320bc25b2c6530c82097431f4b63853606cc1174b61809e04dc2854b5f83fa066a5aec04905ad2d6e2fb860701ce17f25acc0590342009c0574b57858e2d5620c841e96a70b1422c841e96a3127c20d847a969f167c2e44b4d86f2131a08cc1270231048650684e880f7121424384b880f301e403d812096971064210412182be04825a4c07f00f60f622abc03500b909c60e7827108fa16c42ab4b4780d60ab25a2c0a1012a0e525a1ca851683292c07e4b3f841605ac0dc81a0967b05ac0de81a096770d4c15a82e70ad20c7a59cc40b07f52cde21a82e4966b080c09c8a6e9667051413981149663034409f80ae965f03440a080ae965b0dbc17749bb89b20d841c9492f841207a40b681d6923f247c49781ab1375247e0d981a50362247a595c45908a6213a424c447089a110442444f989f2175a594c41908452c9e03d8278866b0cd41988962964b1324591c4f70bbd2bae57582e0818f034c0638968964311e42564b1f80fa084c0574b1d81b2036c4ab4b1b86b610b41714b19815a02740d0801b00cd2c5e261822e962b09cc519424788fa09f40e682748483091c04d824096270a2413a4ac9855a2b2420a4b11882e1082587c4390b4b16942cd4b0d8b3a108207dc0df022903e607d801901f12c2e25084e896130af417842db8b3e16da169c2d3003a0b6a192c32507b12c1e0af82a8960b0c941ea4b03821e0f5a580c23d05592bfe109829688ff01dc03a847e95fb05b40ec4afb8bb616da57cc235054d0aae0a782aa871b0d8c1c680ae95ef10642404af580a215bc2b58a4714de002c0ca4af380ee0d5c2cc41838032060a2e9c5d3087125de05e80b3017625da552c2e3154a0182578c14101a62aa22dfc04f076216fc51180fe850707e414f828295df00e405d81b5061e0182576c03905f20b8c575caa500bd134e10784d315d30d9425b4ae78286038408a4ae5897e10b42554a81838e2a02571c20d0922090a570c13501f92b7e06f813b0236045256ec243015a0e4a56dc07300a2080c0988a4895b3024c2a983f294f729ec28b819295af06ac5204ad586de0bc2569c36d05e12b4602b8149015d2b3e107823e959b068c0334acb83e208fa146c28d015d2b26106814d155526560a68994958f0bac0814119806a046452f4ac5832a004c1714a8f86e22a3a561c1f7085e1304255499584362652560c36d05dd2a365468380950f2a1c5204abf897a11ba556c02f05ad) (ReplayFast.packedGroup 6 0xf522e7c1150a73006429c4593828e04522c7c251054916360fd8a3f15d514e601682d683df04a40f780fc8a5307d411744f5819e01ba274c0e1159d12c60c28aaf08ff011c127443995ea0b8c006c00d0026175220fc2bb1645100e1ae84b087ff0fdc5e883d485170a2c5df827487070d2c1c143f38096062a1d6c0f1049d0eae339867886730de416284c7169e107a0e8c1d116150ade2518bb1169e2f1a136c291054908862d585f083a309f45d9416986560f520aacb171771031620d84a104c213d44d98b0b09d205a426485c70b92173c2da85a908fe2d4423e8437087206ac0ff8139075a0ad4029835507fe0fcc2c7858d0aa6164c2b58575012614a408d831b06fe0f9419c8155018905a6250841b09ea2c2c2748139136609841128221034a10e42d385a90b6a17245a8847d0e2a0d5420181690ba60eac15b83f30b1a15d4199831a82d309b40b4853903a126ce20d84a10716138c0d28a36933f012c5fe40d983ee03624c3c0c3154d260609f8a528a0f01342834911819e01540a68aa885c301f410880ae82370d4c15a82e0814f02ec0304037879e029c05183fb0c1a046c30a860900ae016c02c83bf0c32303448889f5138a267c4c38afb006d046e05380a307f6303c30485fd0c1a185448883bf07be0f5c02b899f003e005407a811b023a26cc4c08129006a097412f8a5e981f30343064afb886a2bea4f4c2f913d1303630c83eb0c112ece10e82a6962f17b42ce8bb08313093c0c44aeb83f62c5a06ec0dd1765298e0278a6294db07e4285854516c516e653681988adb0c2c01c805e802315b417f8a210b7200440018aea929b01cc4a64c0b81aa0ab2604c20f165d13e627c84e2862f1a0c12f865e85ef0c5c49a82f7129d282e0af8b00907306e412c482b829a0a5a33ec83907b60f84415465782ba0ab212dc25b0cfa282c32b41e5839e07925fec07f17f9301e1b183fa980b04341eb4c038412076a11fc0ad047d300610481d6959f050c081491f923e2b3a11fc09d047d2ffe0b681dc830700ac0c14bfd857600c2336c69304be19b25fdc21303bd074e23c81d297f303c41d3467d941619f2448c89107b12fde10d84ba8ffb1ff43e34bf5876225325f9c2610cd92fc6081825885ef0bdc49d475396460f62085c10b07ad16be2d7847c8dcb1d4c37247fd91e6073c3fe4b8381d200c248fc09b013a12ea1c8c36307211f9610c81a0878b1ac41e286b48fc701445c146d58fc61f92355c6d50d551a46356871304ba1a4a12dc69104b61aaa32bc2610cad246608583d8909f247c0db81b3035a24623c7c78f07c21e1a3ffc44b0f02213c2278858851b09fc5dc428b85160a3236ac7ff07761a7a1dcc3b90dc119d61e386d48ce719cc1dd86748fff1ffc1e0880c87731afc1dc86ee96a710645a94bef863212025f6c2b905d92fae03481ca964b110c476438b89422c9427142c985920e2a5e6c3cd0821079e5e681e697d30fa4522438b858e20ca1c3c38b070e02ba46ac2cd074d232e02582d70b8b00bc0c3454982e605ec018412182421712270c45704522e545a5424d88320e64270859b0a922ca41ce824c918f231c46588d497cf0f6c4584a5d94ba2d2a2d8c5b117b7106423e4bcd8a7a168a538c05b14e12d7611384c89197127c465487396ba21ca5dbc10f01052d761ed83dd10c921ce44c83e110e52c8e1b4832c96071c545918bcc946f177c2d584389073209c1ee883890830f144204a1196fe1afa505c25d04be196212dc25b0cd522461b483fa876f22441db87530dc122464488841141522464488899078220e2420c3bb078e2102505c845077222e243ac05500b2072a438c41b093e11f2416c3cf07451d4e1df83c90d651b9635a83c10dc91cde1be8a0a8e630aec19644e98942139a123c41b094a091c27447158946111c263465585120aa21e1cb030786193c24883e50d99137e26f824c8bb709e413b821303b1167e50884e287870f0c2cf848f16061d7c3b783190e661d4c32a87648b3f0f0c24887150bb515362a6859f049a1d5421147158922123c18c83e510fa20cc43688850cab10642528bd905be110c2db85a9086d176e1f2888e8787123c1e18b03063219542ed831916ba19322edc7310eb22f642db85db146e0f043a743c38e2a12442478b0307ca1cdc36986cb06322f642db85db105a0aec196835f0786103a416c3a307870ed41e18a3710591cde1ef83e510ea1cdc1ef83e5063221c45aec44117b62f62586c41915ef138c58685d88eaf0e8c1d282bb16b91d5616080e5074d1cfe3aa873f07ba1d5a3aac3e507be21ca39bc75507ba0f7c39b475590de0f943aa48018b6e16a421c47478096011c1d34729894a16c45ec43c397b211041e1471d894a139a38ac72909222c0c3a3871d16061ca4400874b176e0a6438a480190021ca41f2849110c9200638e87290922123c1f28bdf10020c6458981cd10be2bdc2208bdb8b6e1f362cf8b108e3b124458187290f9a0f9438e473b87c21cfa394c49116061ca41f183e10e751ca61f08b0307c60c6424784910e6e106439c8bdb0b6e167c21084410e7d1c563a5872904be2f9438a4b9f883612945cf4be585122f8e11e82a697c30f6c3ab4bdf87ca21725eec3e10e6d200612e880097b71d0439c8bd98836129423d4083851209da022c0450105))) (q (q (ReplayFast.packedGroup 6 0x2a16174896701b6256c0d78b6b12da2a440558ba7150a2dca5f0c95f125e25725d3c07701b6256c27d84fd0a222cd45b189609523036c4ad81af01122dac4b68359152225925b5c0db12b604940a5814d12aa2bb44b04a918112036c4ad812515222584526896d02962bb44aa4a91829a25b4526c355183518060dd88f68ab302ac04c8394817f02fc05d8c12850f04940a48145029a255458e8a9112d9070e0fd8b6a81b7070c52688f7037206f44af896f0176036c27d8aef0ce6258c18a8305174e25a206dca4d038606f44b780db12da23dc0dc895f0176013409285590a222d8c5b0896112b209b40fc829b050e1a7c30083ef17c1308602e8063017a0c3c182896912c62e9e50c896496c304f409d8b6096c705240a28b61974e25525a1c2ef12c929360dd81c28fcb05ac0d041c382d6070a2aac0ab01322e2c03341b38366257a103cb3d12dd070e05481a081b7052c0a6814112aa036c4ac41bf86ba070c0df896f12be07ec26080bf05422d842a2822e8313012c214818881b7036c2aa897081b723dc05c80db12ae051c10381b712c225b427280b9024a299c2af8a4c8aab23dc05c814f02d6258409287e5167e068c4af82a514ce0a7c35285450aaa099c2238b6287db07a412140db840e036c4b2835b07d9036e06d820707da0d445a1896896d713041174b43824a23dc5a18a839432258a1f6c0db00e6049453142078402081c0fd895d12c2257c14a892e85cb016c5a480af163e085c106895d12b6257c03a8167150602ec1728b6a870b08140d7834906da0d841b384af12da25a44b38315017a16b41f68384983f019c47b4197860a06bc2188196962f02f458b4c1d837e070c4af804112dd07160e2895e98370ba44b34c19861e2dce17882b912c52a0e5a48431085e259454189708a1314244b44ab7956e0e4a2bec26f0211003e09a804f001629bc080852f001e066a005c00900162dca261c4c30af9305e0948955025609444b04c1586960d341a8896712ca25c415e8ad49827256455d88f698230c144b74a1d869e2872607c48307b130365c0895a9813015406680ae97fb0bfc1818969081225aa5f0c12b03f216625e9c07503fe29ba2f2c1f703fa257c2f2895c97a309444ad4bc785fa28a44b74bbf82d606ec0d04bb3817a01825d5c04105e701ac4af40c3818613141c240cb85fe0bcc47b80cb12c52e9e52c895696fb01d45be4b23824a04b44b6836308120fea590c1a9034e25bc47b8b15157a25a258ac04112de2b9451488f695cb030c10281a715870bfc3c945f1867a17c20edc0bf025a076a55bc33d12c5289e1e9896685cb10bc0d484ef0a6a1584513847905ca259a513cac313c70d6c1a8835712ca25a42eac967057a284a0edc4c1085e06a40fb85d500ea01cc005895d12ae289c0ca82730426078429a81db0ac211dc25545d583ee01442ea850b14d605940b3859103c225742558b15146611dc2ed42e5824a023c4f18373156e031c4ac8127025a0b9255bc36700b6130421781a903ee2c7c4ae84ef0a6a29542b084fb095611dc5e9833d12c62bbc03488f6951704e409882e585ca25b24f1c9690082261e17489648b5b01dc1a585048a8f2adc4aa44678a662552172c3d312ad08b64b0825112a901060d9842d05fa130c061834d00820b8c2b5822c8083130c06182fd069a0104116c58113c5010615889630026001c26181fb01860b9411681e1085a0bf427e852f0b5a01840ca846711ee256c20e804103762aba172c42d05fa07ec26180c3069a150429f85470ad615cc2c28b1b05ca2b942578987070a0abc15a83eb08ee0cbc4b38b2312d9162e4af81fb09860d340d180c305fe2a2c4b7893d0a8a08b40f0858a927b15bc2808b1b000e01822c5c79312b605ac216858b08ce107449e8963049e0fca545c1fb0186068c17f8793037a256a4f1c98707ba0e124cbc22f05422562420c841126a0bfc4f3484185e60be44a343c5878a21041e486d69243093c02380f690bf02e40a9431186221b8a19bc6d10d02097434e43318662265c19b896886630cec19889668f2302f454583828d270d742cc457f86620e0c23c857f0aea0c722d7c1ab00c90e0e19883828b2b08045904111822209da13cc279028a09d2188c3110d2514ee17f82f3126d11a61f183e510bd07960f281cf0b5e14ea01ac03508d21e442ca8502814310f418289e280f7028404f807f00fa01ea48bc91708f22482593c07d164d2e3e0168b5587b2164e2c983d48e97167c5aa445597c21d2a190c32107ee0f5219cc45506712c5e202812d02ad2c2e1ed86f891330f7c44c4afb87c618fa567c1f7045d2ab612f865a9553097c331467f878e19fa208c15f08211636061858c94bb29745854aa7874a297e1ec8b8f07a9294e00d8aac947f0b441d14a3786e230224cdc12f024e04cc4cd490d809a013c029890c8acb04bc093890a85970acc18e85650595012602483a293eb13445d349c582aa1c4a4d9c43108711e5e0ec824f0912062a3c9c35b17551e4605980608e6308540ef458f86c20bba230c1bf0b1d114e398846108a61e4c223879088a71104229879688c3113c22d846111b51cc639887830f2a11543cd47318e62216422e88e68e63118c225471588f2189a339c1b500c908ae0f181f504550aae13e82aa8be30d7c39845d38632) (ReplayFast.packedGroup 6 0x15f2117c069035206bc4af8c0911ed0236607808c8403041c0a880e112ae04c412b895b00a201cc0438093182a00b408380e112ae04c4039808704ae256c02881510126009400f8069069202bc100896d0a8625a40638aab019e25644af88f7053e069c11784bd097108061ac8ad512c9054600f802500d202c405e80af06ca25a2083c0e112ae04c413e825712b6021c06b801f004a00ac0348971040202c405e80af12d20d841b1835f12ca25b44b3843509ca041c2de85790806173423b808d12b9041e05e896906c625b4044851d0aa6041c1fa811707fa05445128958840325c4070895700e6021c098825712b601444f1850b0b22291c016820112da08dc21a82ed12c908de272827d04ae256c07080870056100c23b808d16be2572100c25712b603844ab80730262278c0168ad312ca10d425a8b21035601ac4af41d583aa024a0f7c35106b625a4509896483ab1474084408d84ee077a043c1d512ca07bc046808703e6035c01581a103462cfc4af81f912c209444aa860101fa288427f806503d72cf460841d583aa07ac4b8820103f62f820f5c02d15a90756127802d03aa2b544b841d583d600640158201091225740ea818a83d707bc11b8971040225740fd895f03d628c2282c51f01fd08de06b823706ca0dbc1b8836b12d225944b68967097614144aa83b1170e147e511811a8a0b095c0f744bb85fe2f1c47b423783e612ea0f7c95b040607dc0fe896112be25740f782731736256c0fe895d040625840f78273040a303c4b841ef92b607dc4af8069004a07cc0f7820312c2007c05781fd12ba00ac519823715fd07be00f895b070a25a40fb895f040625841028971010e07cc06b806906e225b42828981052e256414c840504aa07bc4aa4505840a25c41b5896706de259415a837112da07f44ae81f712be080c4b0809101ae09ac1398957176a147c2bd831f08ee2e6a1c2c20512e201a41b285e485e710bc10281af032a14d42c2856107090a7623c895c850f013c0288bd112a9074e1a8835b06ae25a44b2896700fe16ea0c8c3df02ad0536028816700ea02f40d58adb1482255c2978b3517a625b409a895501c229f2053c1a7014d05261b78069041e2d246044143841e29ca003c53514aa15c427d82e3000e018a09ec299017a0a8c4ac812d14a22c5a09dc5cd12b9036e10081d281832cfc4ad40bb80d207cc0fd8c0912bd02660d482f280d30a1c04c80bb12d201a44b280ab06162dca04cc0bb12d202641a5896700d2261a04cc0bb12d202f40608959013223dc06d8961029225540a6896d080a051458e81ef05420bca06dc0bb12d202f409d809911ee036c4ad80bb12d202f409e8125040601a44b2852b0346155209ec06912ca02ac03b8b0912cd026605d8969017a026403980010012255c0a1814512aa25845d48ae0813302ec4b480bd0276036c4ad8125027a25bc0d785050406026209ec0c112b202ec4b480bd00d2259406d895b015604f44b88a1712c6064410181fd03ee25844ae895f029a27d44b6856d066210145464191817625a405e813b01b6256c0928a9e827b02ec4b480bd00d2259406d895b00a20494055820514de13f42b68b72818302ec4b480bd01b6256c0928abb027a04fc47b89551782258205ec0bd0182304a09dc28700d2259406d895b024a02ac09d82f105d20ae44b3896300ee00e40d585068277036c4ad8203032202664b08a4b16c501a606d895b013225540a48961040602ec4b4813d12b2030403488f705fe0d340a38435027625c20a3c1ab023d04ee05d89690132255409e89590182050c4ab8073024a036c4ad805102922584101814b12da01a447b82ff143a12f405580a90971026605d8969069a036c4ad8125027625640608099076225b40a6814712c2255c58e820300e6298a04cc0bb12d204ec4ac80c1069a02644b0814512ae253406d895b03ee257c05d8969027625641a680c1002201aa04cc0bb12d204ec4ac834d0182004447b80db12b60264101800f0862287c4b7413b817625a41a680db12b62aec09d8141027e23dc4ab896d12c202f41d885c280d701ac47b40bb81760a1e47b8069813201a205dc0bb12c205240a2895512ae0a1c5108a58850f0a1c4b780bb12c205344b68145027e256405c829d12ca29344ab807301b6256c02881250126036c4ad80a903fa07dc542429d817625840a2895700e604fc4ac80b9029a25b40a48955050e25bc06d895b024a02a41ac83b10fc62fd44af81fd14f6257205dc28712de036c4ad81250156026410180bb12aa050c0a5813d12ae25b44ac807301721a4c4af84d9053a2bb4290815707fa0e52576c0db12b601440928aec8d2702ec4aa813d12b202e40a1895700e6052c4b6828712de036c4ad8125015602640d3829f16c2055c1fe839501b6256c1018051024a12f426785d112e21a4c29f4b618176255409e89590172050c4ab8073029625b406d895b04060144092852115db1664548c359149a259205dc0db12b6080c09280bb16c2256405c8b808177036c4ad8519148e06ac06d895b050e25bc09280a915da290405d8a8592ba257c53dc1e915010a1e06d895b035e0a1c05c8959027a04ec09f895512ae25845b08a7b1442001427f8c20850f2a4406d895b035e0494542896508620c1421c820312c20a1c525ca4b00c9)) (q (ReplayFast.packedGroup 6 0x2c1ac8353144e25b2005c0e312ae02344aa808701ae007c0128069001625b4009806b001a25c40ef8371015e003c4b480c7156625645c4895e801f01ac005896d001a25c40ef80e1002602344aa808701ae003c4ac81290201003e0988965021a256c0658025003e00344b8800b12da28dc4af800f157623dc06c843112de02344aa8087009e004c03580e103be2a6c09a896100231334547400f801a25c4086895b001625b400f80250346003c4ac8abb146e23dc0d3895e801f01ac005896d01c2004c0988965011a255400c801100d90036005896d00d6038400980e312ae04c44b2808d12aa006400f808512be2acc4b4800d0346003c4ac8011156223da007c00d034601ac005896d003e038c4ab808512be2acc4b48013011a2554086895b01c2021c0988965086a003c4b08025165e0a8c06880cb06d208fc1228b3712ce12f42b7859103d20a74255400d80d6002c4b6801f01c6255c042895f156625a40988965021a256c21a80e1002602344aa8087001a04a44ac8abb046d02160988965021a256c21a800b12da01ac0708013011a2554043801f004a2c84006812912b22aec57888f715ca25a2035c013001625b40718957011a255404380d707a6259c03b806b010a25c410d8961026a0402042c06b01c6255c005896d07a6259c009810d12b604c44b2808d12aa021c21a800f1676258423c821312b901ae009800b12da02344aa80d7010a02fc4af820f041203fc4b8895d0a2615d412a4013821a256c005896d0262259400980bf01c2257c107820912e2257421a8b5f16ea0952009c13112ca02344aa83af12d604344ad800b12da021c00f8025002604a44ac8abb05ce23dc4b8806b15e225a406581ab0f2501ae0568b38802702344aa808701ae05441c88151021a256c005896d01c6255c0988965011a25540278087003e10d413d8a6f0a5615ac2978b210336257c0098ab305c625a417f806a82a3002c4b680e312ae0544175895f013604344ad808d12aa013c043801914de14bc1fa8971042a257419e8a4087eb04c44b28087086a2c840cc42eb821a256c0988965011a25540278087041e08244b8895d086a01d45218b5e821b002c4b6808d12aa013c043810d0422085c105821912ba25844af897100ea04d405f850d0af60952036c06d11ed09560718957026225941e985cd12cd0436005896d01c6255c0468955010e035c00f802500d20384086825512e2077c1b880af020204a409a895912c20fec0898161052d095612a82eb11ee04c44b2802b03422cfc2c5439192e2077c53142eb826225940158c1d034104360988965011a25541d7896b001625b407080e312ae021c06b827b14c604a44ac82eb013a043455c42eb826225940468955075e2ce44b542e786e22ce213dc00b12da038c0a8895684ab002c4b680e101c6255c0468955010e035c00f802500d225a4578836312b202bc09480cf11ee0f4c4b3807714b5054603b8a2681c3007c0128069016202f4057836312d1002e005895b04a6002c4ad813112ca007c012802b00d2038405880bd017e25a44af8143041625c412a842d12de07040d040e192c204c44b280d7011a25545c38a610016256c09b83b1009e021c0808bd312ba08440ef897109ca18d2005c27b12be04c44b2815112e210d4070808d12aa04dc1d8808701ae0954005810081c304c44b2808d12aa035c104895d01c22e1a0a8c27b12be02344aa8137026225941d8808701ae083c0a8810103bf038c4ab802b00ea01dc4ae81df12cd09ee0468955026e04c44b283b1010e035c05f827b11ee2aec4ac82eb12e20404015807500ee25744b382e709061cc2175c0bf011a255409b813112ca0ec4043843516420032173c0e312ae04c44b2808d12aa035c135827312c22e1c2ad828284f702fc13d41df8906044c0ef427b811a255404381371701003657a800d05cd038e082808d01c509560988965011a255406b801f004a01a405880bd015e25a41b1835f12da16fc4b342018356256a0eac27312b904c6175836d12da02344aa8349026e0d844b480bd01ae021c1b3896700ee298a093c10900c1029e0d380a7021300140c940e18a2e2d7a046c08d026225c4107895f0432256c0d2821512ba2904046813112e203844ab821b12c208544ae826f024e035c084852c82630754296808d0262257c105895b0412257412a85c112c907560708957011a04c44af820d12c208244ae826f024e035c084c51b021104c604680ad005a080406b80e112ae0234098895b042e2584108895d04de049c05f8073010e09ec47b804d06b6075213dc0e112ae0234098895b042e2584108895d04de09ec04d8019159a258455d8959053e08740dd82a50ee904c6046809b003204c419ec1a3034e307a12ac08d015a01a456341ef80722dca098c02d03de014405f8127011a03844ab8073010e00b42858a470262258409380e112ae01cc04680ad005a0bc44b28435096904c6056821312ba059c5b48200824f0234056809b01c2255c043802d003e00940428133024e04c44b6895912c2265455d8b31042e25c447b895f12b6069c17889650f262b9417c8bfd12d2258c1c8833d07b108de065879311ed0236046825512c108061788964820f06ac47b408d8402147408380e112ae09f40158237011a257211bc13101ae) (ReplayFast.packedGroup 6 0x25bc0f884d70485024e0e3896e80db0bfc5d9400f800e25bc0e3800e80a30dcc18583310f220acc5d9849f09f6158c18e400f967e256c003896f001e01444b8843512ca01b44b484d913761264120406d801e01b41048aca80db02f4003896f001e01444b88b3f12b610d44b282e912ce00fc47b895d00ce2fb44b1406788f20dcc1ab803906160cc415982cb0afe107455f405189a2083c122400f967e256c003896f00a212f426884d9046608e44b88969040a10d44b280bd00d2074c14c803f11ee013400782e906da259c4b68077027a25842728139012614342ae8561050a12b42ca826b08ee300c4ae4051800e11cc4b7400f80b602bc01482f0800f03040038b4900d210bc218897112ca083c5384007800e00fc47b805b12ca0c143124007807e23dc0db80c1001e25c45a4803f11ee01a41028051154202bc4ae800709de295427d806d12ca0d6c033406d807e23dc60c803f11ee07bc0304051840a2d2401f88f700d202b41a4805100ce25942dd836d06ce25a44b68967097e0c542d682f3026604e40b3895712c22574139892e80cf0c1408f4051807e23dc2dc806c801f2d2401f88f700d2003c1078969015e02f41a4836f06d625944b38a930ade291c59f895b007e065c47b403f80ce2594514896f16922aec4ac803f12b610c4028809b013a02c406680cf045e257c4b480c303ee0d3417e80d7154a10e201fc03f12e208645df4067945225bc01f89710292257c02880cf12d2131404d8bbf12b607dc0d480670b0615140a14067945225bc01f89710292257c02880cf12d2131405f836f05e20ae415e896312ce0c241c1403f824e28a44b7803f085e10b44ad8965177e026c0338b19171500fe284803f12ca28a45d5896e807f00fc04e8051824e01ba01fca2912de00fc0d9803f145225bc5a48069019a2a7404c895a807f2d24034803f12b601444af80cd1539014601f895b15762564028896d01762584095829f02a225a41a8812c82a3049c27a412d945225bc260821d093a049c4b484db0c3e18742c640bb945225bc260821d093a049c5a48abb12b2085c488896909b6305c143835102a10146514896f098208745a480bb093a049c55d895900aa01a41ae812d00a2258410b80af019e0a1c4b484db02a3187c150858c80a30d7427285d1095e15cc29f403f945225bc5a480bb15762564560896d025a01444b0815112be02fc260803f0ba10546560896d00a225842728abb12b204b41ae8b490176015403480cd154225742778b7d0a6a02f42b08969080611e42ea405186ba28a44b78b491576256403481db12be0834604403f80a22d2402a800b0a8214fc2978af3032a259c0b282bd007e00c2093c1c5024e1422070c0e10229049e09381bb12b5049e0058069024e053e0818954828702fc55d8996818707dc1a682fd0862030c2c0856b0a5e2b12093c1f7017e068c514896f15762564094812712ca0d3417e89b2824f2aec4ac812903ee0144514896f098a02fc0d18127151204ee1a58c1a82632b044b6412780ee306a086c0cd00dd035e55d89590016101406b410192ca256c0fb8053017a0d2404e8b1512e20dac1b8896712da01dc25d81010872142c2cc8431148e13ec4b78127143e23da080c137010a2552019c95f06e610f41b784db02d60d9c4b3807706da25b41b78971098a0d2405f800b0342068c071803311ee2aec4ac81bf054225542c684610c4100ce18a803281c704dc09c822c8067013403b81fb0692130c283833500660ae44cc40e184d60a0a06cc95d12be094c4b080e312be094c4b0829f182e053c05f800b00d20a9406c819f0d2a1a941378957022a045c0a985230a4e15442a280e104cd03fe07f825312c103fe4af80ff0542053c13e82a50d4903fe0ce819f054206c405f825312c207e407181d703c2295c2a084fd0aa22cf40328267089a25ba071cc17017e09ac141855f14ce095c4aa40e1854202fc2948447040d03664af82a10362053c13e82a50cb1035e53e896c814f07dc27e852f014d02464aa813508cd02364ae8b3312ad021e10c8b5880c7018c4b7808706ca133c04d84b8810f257c2678365010e25ac25c80bf042a08644ae895b034a290452a84fb157a23dc032830d0606258c4b282b915a9021e2678365072a0e4c4af80bf081210344b68959152204b4043895b00a20694046821b042a25844ae85e317a5023624584b68113151c47b408780d208640de8b5880c725bc1b280d509a6133c2458392800f23dc05f895f0112083c105820912e2256c4ae842f035e13bc0318965060a001a031c8f700c6021600580690205018e4aa80bf12be082c4ad81af041e25c4217820912ba13bc52a84fb0a6228841068961017a25a4570800300c60c3c541406d80d202c405e8969169202fc4af814312e216ec057896506be009415a896680d70a6c0e1404f8ac604ec15a83570ace0b8c21a895b04222cf2012c30516350066034805905c22574280854509f615cc0268b49015e2a7410c821712be25c44b080bf036a13041ab8af303860a042ca400f81aa050a006c8f70112023c048800f002601a4006820f1555004e0058027002e00a403f896706a62d9c4b2400f80b23032006c95911ee257c006834900d2003c1c684b8801f0d2403483fa801b08642d9895a801704c44b280e312ae)))) (q (q (q (ReplayFast.packedGroup 6 0x28f43f184fb0a5e0014032819505be2d0a008c08512aa000c058803f11ee022c299400f810a255400180b1007e23dc068895902522e02004c9610006025c005800f12b6004403a807712ba259c0b78009133e258a004c011001200040428955026a000c058803f11ee004c4af80d512d20c2c5a0805e802700440398957001202144aa8135000600fc47b800b00d2004c0638959053e03f453c8519022e157c0704013810a255454b803f11ee13ec0d88018802302144aa8135007e23dc59f84f112bd003e0428007831e0962001c00b00d2003c4b2802500060db44b68137029d000e00989690022003c4b2805b000e000c4ad81f7007e23dc0d38069005213ec52a8a41032606644ae800500fa0ba450b80af12ce258c10a805112e100a60098969001e259401f88f7000e000c4ad81a716e6006601c830b1765004e008800f12ca016c003800312b607dc01f88f7017e013403483610026018c5a480af042a257403a801914de13f45778a828033004c007896500b60d840348b49015e086c00c4013801e25941b0805b007e23dc003800312b6069c034803300322c7c4ae80130bc615da009c00f12ca0d8417882af0026259c4b8806900b600cc00c8b1f12ba11e4014896f00220c7419784d5072500ce003800312b607dc05f801312ce01dc01f88f7009a00440078965034e28644b18039147900a6009896700ee25c4007896506c20044003800312b607dc01f88f7034e02fc034842f05ca14ac00cc961027204c2009c00f130d00460078965002225c41ab8c1a802300444b680070006256c0fb80bf007e23dc0d3808501222584007896500b6004c4ca4011800e000c4ad81f7017e00fc47b81a7010a02444b0800f12ca016c034834f06ba0d544b4897112ce086c532400f801601a4007808f0021003e001895b001e25a400c803f11ee001c0d381f7004a02fc08f830312d6002c0348b2312b2040c4aa813712da0d8c59c4025801601a4008c1030021006621a843100c625c2008c0070006256c01f8088801f0b74003800312b607dc01f88f7034e02fc0348ae502020bfc1a68971023e10c44b7800f12ba01f410a80af00ae255400885f5009a29bc283852f0211004609a801112c1003e001895b007e23dc00381a703ee0d3405f82ff023e10c44b78ae512e20b74080800f12c2086c00c801112aa2b4403f8967056a2fdc05384770aee0c7a008c137002225b200cc00312b6059c03a834d007e23dc00381f7034e02fc0268a48801f000c4ad816700ea0d3401f88f7000e07dc0d380bf009a29240058069026a053a001c03f11ee001c001821912e2085c4b0800f12d200644b2804112de08742c5802512c600e40d8803f005223da00cc00f12d2000c108895d043225c40568007017e00fc47b8019142e258c1748967037a019a00cc96f05d20062014c06d0a020a6c2a28aea801f001c001800f12de006401f88f7036a085c4b0821912e202fc174896500d60c142a2893c803305ac003803f11ee000c108895d043225c40f980ad013e0164005896708f200645778963009600c415c8965090a0c14216884c801f003c5518964801f06f4007802582d60622007c003043225c400380bf007e23dc4b1803905f2003c4b3804f09f606c4030400f807e23dc4b182f90072000c10c897106b608444ae8075042e25840f98007036202fc01f88f71516141a001c05900d2000c4b48a6512ce00940078964804b000c4b4805900d20d8405780291425003e01f88f703d6000c4b48059040e0ad400380bf007e23dc0348b49015e0d944b880250ae2140c339400380b2001c05f821d007e23dc0268069167a25bc5a481b5098a0c54057834900662594020897106e20dac4b6896701c601dc001895504a229b44b040038762141408d80030ae2140c036400792be030401f88f7035602644b4895f010e016c007803f11ee01a4003895d09de14b429b80bd0126259c03f80af041e08344b8896106a20532049c00712ba257c00784ef0a5a14dc05e8093013225a4043805b007e23dc034834b029a2584106861b015d02f60b381fd00ea024c04c896912be021c01f88f7009a02b41a4836d06ce0dbc0a6896d12ce25c44b080db027a29fa003c093013225a44af808700b6001c4b7803f11ee01a455080cf17260d9c25e896312ce00e418587908127257c00380928133257c034800712de021c1b080bd0132256a05ec1c104162d6204cc00712de021c1b0806312e201a402d8aa112ba26ec197800f067e0d144b3896306ae11e4159831d0aee14bc5af4087801e001c4b789650132021c03184d912e20e4c05e80c315020cbc1ad803f11ee08244ae833f068a259c4b1847905f20c742b482e281870ad41588ab712cd02f624c8392810f02644b2800f00d225a40618967010e257403e8a9d12b600fc47b8a930ae2140c17f80bd0b5d021e0e680c312ce259401f88f712d20bfc04c800712de01a4066895b0382021c54e84850e2a25c2066c00f007e23dc549856f148e06ac27740c392d2030c04c806900fe2a744ad8965001e03344b880d7174a257206bc34d007e23dc17f80bd03fa051a067c20907d9030e04c806900fe2a744ad896912ca001c4b7803f11ee13440618970819b00fc47b80c3840a06ac01f88f7017a2b0a05dc03f020d02660038093015a) (ReplayFast.packedGroup 6 0xa9a0a9c48f02a505a643b87af10f2129420d824708fa073c3f0413d827a1b9a0b3c6db07761ba20b2c3e10e7100be04283a4803b00bc00e818682bb13a412c415382a61bf422686b682a7110422c86b8825b0f5c1b48a5e81970f8444b4087810e032c043812d0ef505461d385cf07ad006e07c801b08fe061a0a7c15905510536554868882870f0433040a3969210f405180971532136a079c0f302850086010824e809301241d241498de20eec371414795762c020a1c0ed0061050611d82a4827b0eec36c413b87ee0f541908a45064e0ca45eb413787ba0f6c42e413582c208ec156413382f628b4127807381be03da02dc05b00e504c60e785b0802b057c03c80150821007e160801e825b113c423412b847608c404b41298eae0f52065c45b08821df2039c0cb104d005600a8072824f00545324115802a267a057c0150515029600a8386814700541c64097802a02ba018c0150061016e1f183e10e5901661ce806080af20f4164884a80ab00540b48030806f00542a44033859a0e8a011c16d0f2d008600a80ef1705005600a80370c290056019805900ae008412c827d002a08f409540158066008c27980150c0e0f8c2fb4015802a008c01982ad081a2dec1d14023804200545b68874804300842fc401f8b3e109200ac021014a007c02a80590bf2093c0e583a7004600542148b7105ad007e01085f90c2a007c01bc6030782182200fc0370066016c52282a70066028c00f8289022a0f5a02dc0370066016c02c8055003e00541f484f3039603d421e82ad02fa0a9c205827d09f218b4008898f08d500de04b824f006d025e05280330146025c01b80f102c60ab2052c05b00aa0294094860d0796049c31141298066007c00a84f301ed0296052802100b6016402a83d10bf2180c0e58a69002102960528602824f00445348300814b00cc279824f16b60b5402d80551202264c4c882f9120900860d1805900aa00844278427025211d2010c1a3014a025c00a8021024d04ae30a86130c322f243084129802a00842498186824f07c4121848f030d047e24f8b5c821703c41d440338066047c2ff861500ae016412c827d04c20ed430186110c3217e42268bc902fa184c3078487021500ce08f85ff00b6016402b805504b209f430a82610c0617cc304861116de18642fc83c1089a24ec4de899d02f205f451c84f90bf6183c25484a708660fc427885150065047e2fe85ff04ba185208dc49f098d042e27185d90b3a2c3458886368213042408588dd08ba2142085c451088a212a084c7830f2a110c3cc4091812225244f489f2820f26e40d5892881232a54048893e82030b7c4fc40ff837629d207ec22304521f12073c79b0ee6089c3bc40e3882a050420740e18d52097434740db879e1d5a06cc565122604a448440d7918e2332068c3bb0dbd033e1e183d4819b27b44e7847913c9032e1f283e10e5d031e43083e30e75030e3df87c50f8e05543e140c18656121205fc65101ce1a3a05ec0d5072901ae37286be80d301ac03440bb97461a62059c0b30aad02c65ea87ce814f09fc27c409f8a722d5204cc70301271a2412e86a280cf10fc033409185fa14ea047c323171d023605b822a811708344c0408980ca0ee2043c45908c9021607a804901f10046008884106060bec17a893280230044042830d060e24e2042c9df062624c2008c01113c101f611d865680ef128c1cb407395922c1a038c3a30be20f52036ca5307e5002e162800a802300444f8406b80d623b425288f080d7128425188ea80d323bc47a849f11e500e6112803880cf105c5e282211709019603283c10ce9019635883bb0d65018e08785da80c316742a584df0841017e2e584ec80bb0dc4547848717ed006e00d802b01ed014632686db01ce1a2a027c4a117b501360e78870807f28bc5fb82748007000c5d0803f08b2113446d403f974200fc473404187f2042a01fc41d17422c92005c00b08b2167a01cc45709462e542f3403383ce1082014c02d003a03d2012c25f0d1d006616f843a80272f6420d880080232104185893a801f01c40fa81e314d500361d283a7076a0b043a5400b88b21092004c45507c62262002c49f08360792001c84916562e5c42c4001800a030400680010016080c0fe896112ba000c4ab81231665000e0428955000207f44ae8003012e0e144b481f712be002401f88f7016229642f58a21007213fc4b1806517260c544b74009807e23dc0048200801b000c068800592be00040fc896103ee0012000c001001a2594007895b027602144aa8003007e23dc4b480c701aa25642d9895e801f00344b280030012003c0dc801112b204ec0634011807e23dc07f80d8801f000c04d87e4801b02144aa8003007e0d341ad835912d2031c4b8800d12d90026001809b02d6068c0d0400180120004002c25312b50006004808512aa000c058803f11ee004414c800109f613fc009850f12b204a40c8885e800302ec00180b1007e23dc02e800f00020012009ca550a2202144aa8003007e23dc005815d15ae296404640118176002404289550006026c0348011000a04bc4ab800f09f6295414b8a4103a9003e001808512aa04a44ac80c7026e25b4058803f11ee15b403289630196240c4b24005801e257c05d808512aa000c058809d007e23dc026859914de)) (q (ReplayFast.packedGroup 6 0x6c01a824f01da016c04a8173010204545898b54812b006c02d806b006a012c0e3846b049e010c07688cb0962114c5c88b1317da12cc1a18593068a105418080e302c2037408c8bf11392275c4d18953135a2b8c0fe8228806b006c01a83a2810307640ee809b015202b405740358102006c03583a700b6010c1fe8095014210740be80cd006a00ee56082e907a900d62598091023200d43ff89f913da26144a9834d00760cec1168380806b252c4ff897f138606bc0a9844b0069033651d816a8143028406682e9068e126a066c1a307fa024400184b3023227fc4fc89ed130a254c19d834d00760e02050c3fd003a114c25882ed0966126c048832f023227fc4fc89ed130a27244a9834d007606ac1c0409580b6020400d806b076a0e9c02180ed07fa0a641258373081a102415682a90caa087406a8c03041a0a440a28ae9024e090c08181a302fa163c0018213012a18a4315862f0716189a04ac0a109c6177c27b84cb019a18e2040c42708d5010e040804280d7050c035801b02e62c045f1813f02c602540cb80f70576016c515824f1626297a0a1c06b091e01ac248805b003a2ebc07bc82d003501ae00d83cf004601ac0be81e1000611ac1d1894f028e2fb45bc406b879e006c02d829904960e8c025806b08e6008c0438b91155e253c4e381ab03b501ae0bb82cf1692065a011c02300d5016e2498157030205e414c824b08de021c0f681f1054e09f451d884f01ee050c0ed82ad003610340e3846f010e0a9c13e884f01ee016c17480908287050c33541c78742093a02dc2ad0036016c1d141578926060400d817908de0f3c1d1808717da051c1808499071d051e03584b3140604660ab820281ef08643bf40d986ee0df4367405b88160f52011c6e50421006e117801b090e006c0a3817d01b2008c245805a81b3122c16940238036051c0bd8179004603641e6801080470ba417682ef165a00b4056848501ee008a06cc14702fa071c2c780d9055a1034044846b05ed03660e382050559028605082690bba0362050c119046e0c14050899b134904661878118838f051c0e381b902e605f411a823d03460a641258239079a02240018c0103b5046617c89b1135204644be41b1965a12120a3ca750036121c00d8489039202241e68453129e051c0d881ab13b22cfc4e341478c760f8c32f413393d6279c18a8934803704cc00d814714e9006e11d813300362f8c11e8253039508ee1e6813309aa006c247817b0922093c16980f7005a0bb4008805a803704cc00d84930265006e247801a846f26bc4d38979023224da05ac0b5149d08ce48e89bd05fe2702099c1330c9e0f8c36e41c9884e11d20d6c5c505b104ce0d68153079a0224119823703460a6412580ff039205cc0bc813303ba076a11bca75046708dc21582328473093c23f8073010508de23f8921005a0b64119c921005a08cc0d68089079a054c25982ed14060bdc0ab423388d605f4239421b892a0e3a109c0a50935033610d80cd05f2084a117cabb168d083e4a780b3130506de0be846a835b083c370410796161b8205cc107043606b405c4107836e06ac08389c908f226fa116c1ab139108ae10b840d055908a64bb8ab484331e043c28a5d0ef50826493895108f2250a0abc853041102e648b891a814309a42a885250a4613fc05980a112ea0c144b940a18172055a048c0a10121036606c82690a9e144410c8229016a055a114c8f914b223ea111c22306060c4c059897a8447088c17d88fd1256023449142239296250423c892484372514494847912a508664858a591225085e06a8adc842b0bfc4ff421393f227bc23c89d084231be41de86ee83c30e3c5a283a3074a0b340f0420f87c6194a105c46308921e62104cbc310b5081e0e787b881a70ddc44540bd817a034c1564205944a034a101c85510ad080630583c10c0907d60fa82bb07b107ee1f385630635064e5ec81930e3907e614d84c883ef200c1f0880c83eb1d4c1eb41f387be0f8c36b41ef8d8a0f0435741eb8c8e0f0432141e98dbe0f8c32840bf817e1b7a08dc7a71026203c02687da82130df443740b796a20ccc08d4087810e0422007c0b7001d004e2528012815f2c9c057416782ce1c2a062c44f018904b61e086ea81f71b341f2864e8157297c19680ab01f604b20a8c0ab02a1079e1e0864707ca1b120f2c3c10d3d078e1e6841483c303b401b41df97ce23420edc9d5150e271a0ebc27f1775074625085c70bda074426441d5916e0f7c3a741d390fe0f943b041c18db20f8c3254195911a0f943b640d181a21bb20b2c1c108d205920bfc17f0329073643d83e50eb9071632583e50d91070e20d827083531fac1f087e0826f06a40e140cb826e032c43741c397be1d0a0e0c4690e8906fe3b383e3115505160a280fb049d06f643f83e1114506ee1f08804836b05cc01041b383661d341f0874083670f8c1f2886683530f8c5ee41a795fa09d200dc01b049d06863ac83e510ed067642183dd105d066e1f286ca83331cd41f28834814302845bb8931061224e20cbc0f3049d065643183e50e9105fe1f183e10e79054e0ca815302fd065622f8b9c82ff1c2422686bc82eb0f6c36f403182ea05fc018419387d2174a0c8c15b07f2104a0c4c19f012d05be130863a829f0a440a7416d8d160974352416b967e) (ReplayFast.packedGroup 6 0x2e6204ec09d0922008204ec09d017a0ed41d680c10749027601980bd075a054c0bd80d10632297c04e40d189c617642da859d038a03ec20c848108f603445ec86b916a61b540e787b081a306645a987e9039e1ed205ec03302a6022427185d90bae16d450680bd0dfa06f408c83e10326227205ec4e30bb216745868b1111020f8445240ad82ba09da053c2950221012e0258bf104b2052c57383d680972f3c41583d68067121c010c021040200cc025817300420ed412780bd01e500ce0b98021009601ec1d683b5049e03cc01980cc812b09cc04a404b8042003c0a4813d0d560eac068810b02cd00b60568036804300b41278b27004205cc07980ed075a054c00780a7022a09f427185d90bbe175c2da84f7141a012c08d80e31039046e08784f90646055a08ac173028e069c0cf8bf0821f06840b4824707ca1d6a071c8df11d21f0408f88e4814f0084016824f164e05cc079817b01da0eb40a9848b00aa0cac1f484e30bae283405381d303422f140e640a789c617642ce842505820202016c00f02a600b427185d90bbe175c2da84f7141a012c08d816b0dfa058c380409d874e0b5c29c80e2805b00845a48173075a00b40cb4021813a05cc0538b270042043c03140a7801e054c04e80a7022a138c2ec85df0bae16d427b8a0d023605940b5c8190fba1ea440a804d102d05960b288d90fe6075c46d416582c6064c4704163851a128c5ae87a28237237c47487f70f820134472411982d206f208ac09d02e6093c07780e902a6003c5a4805509160fa450781bd0352139c27581bb0231029e0a980a70097138c2ec859d0095029e0b9824f01de03a40a9800f09c617642eb859d0b1210842128b1109ba0b0403d802100aa0cac24583e9057e0b741d988c103ee029c3f7409d822a093c490817301be09dc2ed827d064a027208ac00f02a6138c2ec85b502ca05dc0df811502360f8c395411583d2175c50685df09ee04541f1816b02c505de0a984e302ee07020b2c1c1035a122c0b241ad82a606ae27181778bb21674588416b83ae0a340b2848b0ec5058e0b181770e4e1c8c2518b5c8237046c4084115822a2d740b587a082ef1f6c1f1872082d71edc14687ba82c71c641f187a082af0fa41ea41518ed20f9444441478152076413c41458082025a099c86d07c2225204fc133013d050e387870b0e521c4a09fc7f5039e1efa099c41f02a22eb2097c70b09461c4a087c10f06560f62096c8af1152129445a4127910a0f7446440d7882e10dc2d28420815f04541ed80d7118e02bc0ef411d915e081c3f64115822a229c45641199136228c251889e822b22cc5de88b08217089c15b40f788d6000c4ee40f181e2228416182c710f903c616282c710c9010e503804281c723540168b55064e2eb206ec7110e16271438140d987b61912060c75714bd02f6019849a805b00b405640af89462312056c32b16a9028641c82a6813b04dc0bf816502aa06ca04ac0c1151e015203fc89107ad01ae44283e50ec9012e5868b110e0d00e61be8406806b27e410a8952802302b404e8242801f08bc01c8035092a003c03583ad00960b6415d801109d20f62008c07f001e0054011824f0022000c14c824b012a26840d182630a9e149428884ff14b2083c08e89aa812b01ac025800f006a0eb424c81ac806b003c035842b006a0b4a03fc06b085201fa035c00f0022042c04a80890142005410d806b092a19f2050c4270129026e387871113fa1c4a04ac00f002a0254007810b0112122c008807f014201ac04d40a180fe003c04a810b0112122c00880bd06c20bdc04dc003028d02560078011012a057c2088a3506c6302c1c94095801e042c0448011071e01fc035867c81032b0415f407f802211aa035c13300d60c24185894e80d7251c18789fa80872164419837b108900460088039801e0eb41e64011801e004401ac0f107490046247801109220b4a008c011001e2fe41e640118022123c24980350b1e00e411e8b2d09b500e600e82ec806b0044007801517f2022424882f70cf9004601d849109aa003c5fc8015002219f200dc6bd0d5e0dec35a400f845e003c24380350086006c01c817300fe01ac040407f80fe0aec0cb406b806a06e4127806b14bd00e60218035007202060e58253054d00e60078039003600d40b9807f0656065a01cc035037205cc007801b00d624bc03d8039057e065a035c0830512057202dc0d90dee0de43634043836e00d201cc2e9036100d60078487001e00d424684890916232a01ac01b001e11cc2448035003a0bb4416848b074608ac04886bd0d6e1b0432d86b9007219ba01ac48d001f00d425e801b00d6016c14c824b049e11fc0768043012a0b041d08491091e294c46582d71692020408a81a316022f8c11e813505722c4c2c9815b01ba0a3c04b825306920e240e5840f087a13341f4800f0d6e10942cd8a0d0d761b0438e86b8801f0284007812d0e1d003e48682330136245449388ff125a003c48740a18142079c05740cd83de0f940f540af8466082404dc9770136098a050c0a104ca1544292854109fe088a050c233041225dc132809b8a9e154452a854114822b3c4e54095806a123c00d83a3006a01ac04a8b0117c6102c144814507ad003e097800e812b00d402d824f092211fc00e8b91162602aa01ac0350856))) (q (q (ReplayFast.packedGroup 6 0x16c04d400d804e000400680430916014603e80c68087122c439400d804e00342458747083a001424680590057062c036802b01ea0e9a006c001083a122c243846b00060f3c011838f001a27ea00bc0171761009e00080050e161bbc02186e10d22009c3878a1108862d5c2d28b9e804f121c0134043808600040028691004e121c028402d888600b2028c70f0e161bbc2528005019e0fa427385ef0b520334508402780021bbc01380010e22014438540438002001437786910e16019c01380050e1e129420b80610086124c33c4043839e11f42d885b704fe1f24124854c804f0004002870f0d2212cc000800500861c4438584a50dde009c20e8065066e0c84508846b05de0402032c4a5082e0192033c00100a2121c3884051800a1a44251841700ce014419b40678d222c1450883e905be019a032c00500a30ce450840278002041c028802680c302ec3ef40518002001437c83dd09220cda021c711087e1c2a013c001000a1c4437c841d1422008c2358003079e0df44fd8559071e301c5828070802f166c2ce8a0d0b8e005a00fc12116b9005e25181f91771003602188d301a62162005c8d707ba223a000c41d0002002c0138017030e002c00b802700021074002818a8017002c007800d00ca025400f800d01be054c27185d90b3a01845888050803f002c00f807d89e62c1c03e8231052204ec04b40958002021620e8184801b007c005800d076a000420e8049802a0e9402480850056062a041c15309e62c1c13e828f052219b40228be909f10036000841d030a002c00680798512020c27480a0801b002c00f800102a6003402c80bd09162c3433b400d82a6016427185d90b6a031433d863f07ca1a04245868d083200340e78bef14bd0166279807d046201e200fc00b001e007c1e28059003e054c27185d90b3a02543ea8425058e1f2a04ac15300b2007c1ed80e480b3007c0a980950dae138c2ec859d00b102560a983db07ba1b0c586848b0db9007e372801e811b122c02b401f82a6007c41640818df60f74369404581aa025c1c482428017002c04a869f000a01141e0869a808b054c022400b812a0984002866100160f0432d400b800a09840a9800a808b138c2ec859d0cb2179c352400b83561992000c4990002003c0228001000a037404483e100161ac2022c4990002003c1d6804480c700141f280d0808b00140764001812a124c000802502a612340408b4b0cda16740e84001812a030407384930532054c0d18235026a05c457c84f304fa1264246804500c603c407c8001017e0c4452e8a76800326344c58001011a150427e852f1482262407f80b3120d03c60608095046a13cc24c848d15f20a2420e8028818312640a9848d0181006e00d89fa81831b9406040ef900e1f42076c0d107ca0372074c81104c21e2a073c41d092611aa04ac16d082e284404a815315ed03660f980d90c9103960d587d6814f029c35040e3834a2c3a06fcafb0d05016602c842481bb1a74130865c81af025450840d182de1902062c59d00c21d5421240c382c2050205ec63d07ca19c2055c19b0c99027e0028a7480f301e409d8144805300a404f806a8153128c5a640a784ba1a1a051c3e1066d0276435888d110e20c45cf8882812b0f040f2825d0d090206333868c80f72a9c1d283a3057602aa039c15b04d901ae01483a680c70a245fd405785122c4c51880ac80ab0564136404f862e19fc1e38aac804b00943344029805202aa025c2610d4e1a9406286a8807f00145f986ac8077198c13086a28067039c07e882301fa08943d5401380261982010c78707ca1c5a009c3bb0cbd001601d8005049e05e401f8a2d01be00840be811504fa0372002c0130042003c0bc817d09161244034800511ea208c3fd87c511ce23c413f8130800b00143d5881b104a207c3ef88211762073c16d804e800b01a400280330096015447788eb04fe16c202acbb10b36168c506853d051a28243e3404b80d2001401987fd04fe030c0aa81cf11d500ce3fc87a5006610fc5a78b5c800b1fd446e87bf11c6089c002403f8916004a01dc491002500ce3fc87f517621fea009c03302f2004c0b9803b00c500ce01d817900262ffc12780e502fa0eb401082d300ae02241e689cd023a027401985a10b0e0e7c1cc8132807700ec009817d049e03bc074817300f601540da403b875a004a01bc3790211004e0098179009628b40bd824f00e6008439f804b002605e45168113022a0a4c13e80a7049e2c9c01b817d0042126c01d83ff025200fc1f480a301a2038c0a885e9169500ee01d827d07420afc18c80e302a21ca4035404b809602f202ac32b00aa0b4c040404b890e004c0bd8b2702e6065c19583d9049e03b404a80ad031e00840be804b0ed60f94445404b81a2038c587806a805b0b7c06b40138042031c0078021049e03b40be802d0096063c52f83190025012e52f8319009602a45f8827d0285004e00980d101e21d9422187328027038c00980f187ca1b42009c76500261da2071c88f07ca1dba068c87d07ca1d7a016cb49005903362218b9e80af03c402b40bd8042031a04ec13f11c500ce2118b29082e23aa010c1790041006e02d801a804305f40108491013a00cc0a980bd075a033427185d90bae16d450680c1021e074a060c4e30bb216742128b0d1622) (ReplayFast.packedGroup 6 0x123c003800900160cdc348815301ae138c2ef84f701c22dfc0a980a902d9002e0038009000212540494009800e002c004800d002a0ed4041400d8002001c004814d091e001c004800d030600441da802f009d0046000814d002e00940a984e30bb2177c2da84f709120062006c001000e002424a814c8013002c0068a0b0012123c008400d801601f4003800900f2003400881530112138c2ec85df0b6a13dc244801902fd003600380090022054c03c848900f60ed427185d90bbe16d42d584f7003202741f28751001a065200cc0bd015603ec02680b70d2d004600081370e8e00aa004c00b00fa1254004400d8e121af45cf870c801300040e08001000e1b9c382800b02a6012424583b509c61adc2ef85ab0dfe2e7c37e40078012001c12d4009800e002c00884f3029e2c1c147804500121c4c0af8413160e0a3c13e84f3043a195400a848f079a090c08680c90246017424483a1031a0fa4560847300d2024400687ff00bd0046004848f0032002c003800905520a3c1488473092a008438886bf08c60ab40088a1b008a3024177812f00690066004848f0016002400b80070cf219ac38882250032022c38884730d7e118c244804280330584388806f08e61afc24a8463054e004450d82ef091201a410b803480130614003c01b0072001c37084950145001e01c848f00361bbc50886910e2219e438584a30892001c5ae801f0b9209f413f85a900c200640c780ac800f006c005870b0072284438884490d22128c377801d004e20241bc80a9001201dc2e4804107d209f42d48c050032040c0034027822e11241cd83fd065e0b441d380eb00620abc2458821173e00f42d383ef0b6a07ec5a8401d96ca0f94013401b808e002c03e801b003a1254063401d802e1254244806b00d207d4082802907ca1da43b287250e3e007438d40298fa61f9c44287b31112007612481c28037002c02c800b0002239c45e875f0e0a0f9443e808d011e0c8424582f111c6128442588dd000611ac2598100802f122402b400d90b21f1446188ed0ff623c416f80168017003400586b4801b006c247801b001a002c01483db107e0f7400e883480530f6c1ee8029005a20dc00e8828805b054c1df83eb171a128c24a88308053067400e883a8037002c00086b6801b002c422803900160f741ed8833003a20f2005c00b091e0034016400b801a002c37b400d8036123c028800d0051014600d848f00360144000849101950146014801b0002014402983dd0161014e248801a80a308f45f2849101b60f3c1ec83a515be0ab200dc00b005201440a9801b02e901460a983c909c6177c2d5800111d2236c45d8b9f07ba2384245887a805300a4023c48f007100f638e8221173d00e6000870280531c44005c0290016029c005802900720edc06c86fb0dea2f2c2eb8a0d0bbe13dc0a984a316062f245e2803d09920dfc1ba81390c661ef4318821f15b100f65e585d7141a177c27b85ab02a6128c5e48bc50032132413e83e9031e0874602825900aa040a01cc4bd007200a40a9801b879e008c51f83a3071e10a400d4039801600b600086f28053002c37c400d80020532005c00b005a00a41e4815307ba0df425e84e30bbe13dc263803901de2c0c0068737101500e600e848b015d00b60148001012500a6000870307ba009e24a8336801b1eb412e879e801700340058027092a0202013c3c902a60f741be84e31606177c27b84c70996128410e802707d621a424588be804f0f2427185e10b2e13e415580388017009c24a800a804f0f741ed837d004e0024093801d1151009e1f5886d112a0076168882c801b0df425e800107b6008c1e7800308d627ec2ac858f180e27dc0068401003a26d40ea8893176e0e9456f807e803b0fac16f88de802f073c4e9400989462852000c0270012000420e802d003a0eb4029801708a6016c248878e802f005c24886d107c21b8200ec02d001210740288053010e0004004801d0926005e3888069002e1c3c2708029104900760008009083a0194023801d007a2abc5c8849100421c3c238884f047e247c19680b880cb11b401982410085014e0048053091a014401680270012000420e84870e22019400bc7790f3a005c3cc4065890e09042368047155e027c427405b888a1c2a029c41d010d010e2598042805300a440f4051849e009a021c06913b500b60078027805a124c013402d800200b438880010e260004014870a805b0024000866a8053115c25187cd0b92038c2644027810a0026000861700110036001846b079e008c5004009804e00340148001001201440218321005a0a3c052809702c2078a021c15b07f22f32016c32102560a9a004c009176e0014021812d11522254016883c80870f6c3ec88cf0fe222e4124824c805300340138043083a0164002805b0052126420e8059000a016c0148491083a000402c805b000a00a4190808f05e212cc034800308d627e4032846b000612cc190805b018603dc029807303122faa029c05306420ff414c8c030256275c092815b03220fe403a81ff136e0f54502834106b202d44c24065851e0a4409a809680b70a2457c80568087009c00680430002107424883cf004612cc034800308d6280a021c0010e7e2edc20e83cf004620b406d8129074a07d448c8adf07f6301c58083710d7e)) (q (ReplayFast.packedGroup 3 0x160058003000a00241d68007001a1aac1308012801b00040c0803f000a054c1d684e30bbe13dc24a80dd001a012c1f080e90f1a1dc43bb811f0f11003624480008017000c0038001091e000c00280070002060400640098006003c004800b000a004406e800f00c50046002800f0302123c006c473048200cc38884890086082c3ff400b892a0026001800700030014000803b0e05001e00780038006125c0034003800600040a687028007000c24980068007001c24b80010132000c0038009046a13cc00081c48007001c24b800100120e3c01183cf08d6000c4fd8701006e1ada004c499000f001c00480010126) (ReplayFast.packedGroup 0 0xb4900060014003848f0001)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17105 : (runProg 6 (evenMask 217) (s17105,get4 s17105 0) p17105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h82 h91 h94 h100 h109 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u123 (R u121 (R u91 Z3048 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3057 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3059 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3060 91) 121) 123)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s17105 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5598,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1145 7),Z7849,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u46 Z2458 46),(R (R Z3999 u12 12) u76 76)⟩,⟨⟨Z294,(R Z5743 u115 115),Z294,Z294⟩,Z1563,(R (R Z2744 u54 54) u61 61),(R (R Z4788 u12 12) u76 76)⟩,⟨⟨(R Z519 u27 27),Z6740,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1826,Z3357,(R (R Z4891 u12 12) u76 76)⟩,⟨⟨(R u82 Z908 82),Z7031,(R u82 Z908 82),(R u82 Z908 82)⟩,Z2052,Z3691,(R Z5135 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5648 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1189,(R (R (R Z2582 u18 18) u54 54) u58 58),Z4457⟩,⟨⟨(R u71 Z326 71),(R Z5777 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u28 Z1623 28),Z2827,(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6817,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u109 Z1899 109),Z3469,Z4966⟩,⟨⟨(R Z966 u115 115),Z7288,(R Z966 u115 115),(R Z966 u115 115)⟩,Z2177,Z3782,Z5225⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5673 u100 100) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1230,Z2668,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5810 u107 107) u115 115) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1712,Z2885,(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127)⟩,⟨⟨(R u71 Z740 71),Z6869,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1954,Z3547,(R Z5011 u127 127)⟩,⟨⟨Z1003,Z7623,Z1003,Z1003⟩,Z2250,Z3824,(R Z5302 u127 127)⟩⟩,⟨⟨⟨Z164,Z5713,Z164,Z164⟩,(R u28 Z1412 28),Z2684,(R (R (R Z4759 u12 12) u76 76) u107 107)⟩,⟨⟨(R u65 Z424 65),Z5857,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1787,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R Z4866 u12 12) u76 76) u124 124)⟩,⟨⟨Z804,Z6892,Z804,Z804⟩,(R u71 Z2010 71),Z3613,(R Z5046 u127 127)⟩,⟨⟨Z1076,Z7799,Z1076,Z1076⟩,(R u62 (R u46 Z2365 46) 62),Z3863,Z5536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5606 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u71 Z1158 71),Z2485,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨(R u7 Z306 7),(R Z5748 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u91 Z1580 91),(R u126 (R u118 Z2803 118) 126),(R (R Z4793 u12 12) u76 76)⟩,⟨⟨(R Z625 u45 45),Z6748,(R Z625 u45 45),(R Z625 u45 45)⟩,Z1830,Z3386,(R (R (R Z4895 u12 12) u76 76) u115 115)⟩,⟨⟨(R u82 Z914 82),Z7105,(R u82 Z914 82),(R u82 Z914 82)⟩,Z2064,Z3716,(R Z5152 u115 115)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5654 u100 100) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1200,(R u82 Z2602 82),(R Z4504 u100 100)⟩,⟨⟨(R u71 Z330 71),(R (R Z5781 u115 115) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2843,(R (R Z4835 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),Z6827,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u109 Z1911 109),Z3475,Z4981⟩,⟨⟨Z977,Z7381,Z977,Z977⟩,(R (R Z2188 u110 110) u122 122),Z3787,Z5241⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5695 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1242 57),Z2672,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u71 Z363 71),(R (R Z5845 u115 115) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1729,(R (R Z2900 u54 54) u64 64),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),Z6876,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1977,Z3563,Z5018⟩,⟨⟨(R u82 Z1012 82),Z7632,(R u82 Z1012 82),(R u82 Z1012 82)⟩,Z2259,Z3828,(R Z5350 u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5720 u107 107) u115 115),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u28 (R Z1420 u12 12) 28),Z2692,(R (R Z4765 u12 12) u76 76)⟩,⟨⟨Z472,(R Z5861 u127 127),Z472,Z472⟩,(R (R Z1813 u100 100) u107 107),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R (R Z4871 u12 12) u76 76) u107 107) u115 115)⟩,⟨⟨(R u1 Z828 1),Z6896,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u71 Z2018 71),Z3644,(R Z5052 u124 124)⟩,⟨⟨(R u82 Z1103 82),Z7810,(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z2401,Z3880,(R Z5541 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5613,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1167 71),(R (R Z2503 u110 110) u128 128),(R (R (R Z4030 u12 12) u76 76) u115 115)⟩,⟨⟨(R u7 Z316 7),(R Z5754 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u91 Z1585 91),(R u126 (R u118 Z2812 118) 126),(R (R (R Z4797 u12 12) u76 76) u124 124)⟩,⟨⟨(R u109 Z641 109),Z6761,(R u109 Z641 109),(R u109 Z641 109)⟩,Z1835,Z3422,(R (R (R Z4901 u12 12) u76 76) u124 124)⟩,⟨⟨Z924,Z7147,Z924,Z924⟩,(R Z2078 u100 100),Z3754,(R Z5178 u115 115)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5660 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1213,Z2623,(R Z4593 u107 107)⟩,⟨⟨Z334,(R Z5785 u127 127),Z334,Z334⟩,(R u1 Z1663 1),Z2851,(R (R (R Z4839 u12 12) u76 76) u100 100)⟩,⟨⟨(R u7 Z719 7),Z6856,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1925,Z3503,(R Z4996 u100 100)⟩,⟨⟨(R u28 Z987 28),Z7472,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2207,Z3800,(R Z5263 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u91 Z1384 91),Z2676,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u71 Z368 71),(R Z5849 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1755,Z2911,(R (R (R Z4857 u12 12) u76 76) u124 124)⟩,⟨⟨Z773,Z6880,Z773,Z773⟩,(R u7 Z1987 7),Z3583,(R Z5026 u107 107)⟩,⟨⟨Z1044,Z7671,Z1044,Z1044⟩,(R (R (R Z2294 u76 76) u100 100) u124 124),Z3833,(R Z5368 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5733 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1472 u30 30) u61 61),(R (R (R Z2716 u100 100) u115 115) u124 124),(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z485,(R Z5869 u124 124),Z485,Z485⟩,(R (R Z1817 u107 107) u115 115),Z3322,(R (R (R (R Z4875 u12 12) u76 76) u107 107) u127 127)⟩,⟨⟨(R u82 Z891 82),Z6900,(R u82 Z891 82),(R u82 Z891 82)⟩,(R u71 Z2023 71),Z3651,Z5063⟩,⟨⟨(R u118 (R u82 Z1115 82) 118),Z7823,(R u118 (R u82 Z1115 82) 118),(R u118 (R u82 Z1115 82) 118)⟩,Z2420,Z3884,(R Z5570 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5640,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1174 71),(R u57 Z2512 57),(R (R (R Z4046 u12 12) u76 76) u127 127)⟩,⟨⟨(R u71 Z320 71),(R Z5772 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1606,(R u126 (R u118 Z2818 118) 126),(R (R (R Z4824 u12 12) u76 76) u124 124)⟩,⟨⟨Z654,Z6807,Z654,Z654⟩,Z1871,Z3428,Z4923⟩,⟨⟨(R Z942 u27 27),Z7167,(R Z942 u27 27),(R Z942 u27 27)⟩,(R u57 Z2086 57),Z3763,(R (R Z5185 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5665 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1223,(R Z2635 u59 59),Z4712⟩,⟨⟨(R u7 Z339 7),(R (R Z5800 u107 107) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u65 Z1689 65),(R (R Z2876 u115 115) u127 127),(R (R (R (R Z4844 u12 12) u76 76) u100 100) u115 115)⟩,⟨⟨(R u7 Z725 7),Z6864,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u46 Z1933 46),Z3522,(R Z5007 u115 115)⟩,⟨⟨(R u82 Z997 82),Z7576,(R u82 Z997 82),(R u82 Z997 82)⟩,Z2244,Z3806,(R Z5275 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5705 u100 100) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2680,(R (R Z4755 u12 12) u76 76)⟩,⟨⟨(R u1 Z389 1),(R Z5853 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1762 u100 100),Z2923,(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z787,Z6886,Z787,Z787⟩,(R u7 Z1995 7),Z3606,(R Z5042 u115 115)⟩,⟨⟨Z1072,Z7728,Z1072,Z1072⟩,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z3859,(R Z5401 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5739,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2735,(R (R (R Z4782 u12 12) u76 76) u124 124)⟩,⟨⟨(R Z489 u76 76),Z6714,(R Z489 u76 76),(R Z489 u76 76)⟩,Z1822,Z3341,(R (R (R Z4887 u12 12) u76 76) u124 124)⟩,⟨⟨(R u82 Z901 82),Z7014,(R u82 Z901 82),(R u82 Z901 82)⟩,Z2042,Z3666,(R Z5125 u124 124)⟩,⟨⟨(R u7 Z1137 7),Z7832,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u109 Z2431 109),(R (R Z3978 u12 12) u76 76),(R (R Z5579 u115 115) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5599 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1146 7),Z7851,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2459,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩,⟨⟨Z295,(R Z5744 u115 115),Z295,Z295⟩,(R Z1574 u27 27),Z2761,(R (R Z4789 u12 12) u76 76)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z6741,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1827,Z3359,(R (R (R Z4892 u12 12) u76 76) u124 124)⟩,⟨⟨(R u82 Z911 82),Z7032,(R u82 Z911 82),(R u82 Z911 82)⟩,Z2053,Z3694,(R (R Z5136 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5650 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1193,(R (R (R Z2585 u18 18) u54 54) u58 58),(R Z4474 u100 100)⟩,⟨⟨(R u71 Z327 71),(R Z5778 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1640,Z2830,(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6822,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u109 Z1902 109),Z3471,(R Z4974 u115 115)⟩,⟨⟨Z970,Z7292,Z970,Z970⟩,(R (R (R Z2183 u105 105) u110 110) u122 122),Z3783,Z5229⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5688 u100 100) u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1231,Z2669,(R (R (R Z4739 u12 12) u76 76) u100 100)⟩,⟨⟨(R u7 Z344 7),(R (R Z5814 u107 107) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1723,Z2888,(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),Z6870,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u118 Z1956 118),Z3548,Z5015⟩,⟨⟨Z1006,Z7626,Z1006,Z1006⟩,Z2253,Z3825,(R (R Z5305 u115 115) u124 124)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5714,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u28 (R (R Z1415 u12 12) u27 27) 28),Z2685,(R (R Z4762 u12 12) u76 76)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z5858 u124 124),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1788,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z4867 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z806 u76 76),Z6893,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u71 Z2012 71),Z3620,(R Z5047 u115 115)⟩,⟨⟨Z1079,Z7801,Z1079,Z1079⟩,(R u62 (R u46 Z2367 46) 62),Z3866,(R Z5537 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5607 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u71 Z1161 71),Z2487,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨(R u7 Z308 7),(R Z5750 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1581,(R u126 (R u118 Z2806 118) 126),(R (R (R Z4794 u12 12) u76 76) u115 115)⟩,⟨⟨(R u109 Z629 109),Z6749,(R u109 Z629 109),(R u109 Z629 109)⟩,Z1831,Z3388,(R (R (R (R Z4896 u12 12) u76 76) u115 115) u124 124)⟩,⟨⟨(R u82 Z915 82),Z7116,(R u82 Z915 82),(R u82 Z915 82)⟩,Z2071,Z3742,Z5153⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5656 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1203,(R u118 (R u82 Z2605 82) 118),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u71 Z331 71),(R (R Z5782 u115 115) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1656 u94 94) u128 128),Z2848,(R (R (R Z4836 u12 12) u76 76) u124 124)⟩,⟨⟨(R u7 Z713 7),Z6832,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u109 Z1914 109),Z3498,(R Z4986 u115 115)⟩,⟨⟨(R u28 Z978 28),Z7393,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2190,Z3789,(R Z5245 u124 124)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z5696 u100 100) u124 124),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,Z1288,Z2673,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u71 Z365 71),(R (R Z5846 u115 115) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1735,(R (R Z2904 u54 54) u64 64),(R (R (R Z4854 u12 12) u76 76) u115 115)⟩,⟨⟨(R u71 Z749 71),Z6877,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1981 7),Z3564,(R Z5019 u124 124)⟩,⟨⟨(R Z1021 u92 92),Z7639,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),Z3829,(R Z5356 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5722 u107 107),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1447,(R (R (R Z2713 u100 100) u115 115) u124 124),(R (R (R Z4766 u12 12) u76 76) u124 124)⟩,⟨⟨Z473,(R (R Z5864 u115 115) u124 124),Z473,Z473⟩,(R (R Z1814 u100 100) u115 115),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z4872 u12 12) u76 76) u107 107)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z6897,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R u71 Z2019 71),Z3645,(R Z5054 u124 124)⟩,⟨⟨(R u118 Z1106 118),Z7813,(R u118 Z1106 118),(R u118 Z1106 118)⟩,Z2407,Z3881,Z5545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5614,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1169 71),(R (R Z2504 u110 110) u128 128),(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R u7 Z317 7),(R Z5755 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u91 Z1590 91),(R u126 (R u118 Z2813 118) 126),(R (R (R Z4798 u12 12) u76 76) u127 127)⟩,⟨⟨(R u109 Z644 109),Z6764,(R u109 Z644 109),(R u109 Z644 109)⟩,Z1836,Z3424,(R (R (R (R Z4903 u12 12) u76 76) u124 124) u127 127)⟩,⟨⟨(R Z938 u27 27),Z7153,(R Z938 u27 27),(R Z938 u27 27)⟩,(R Z2079 u100 100),Z3756,Z5180⟩⟩,⟨⟨⟨Z35,(R (R Z5661 u100 100) u124 124),Z35,Z35⟩,Z1217,Z2626,(R Z4595 u107 107)⟩,⟨⟨(R u7 Z335 7),(R Z5787 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u1 Z1666 1),(R (R Z2872 u115 115) u127 127),(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107)⟩,⟨⟨(R u7 Z720 7),Z6858,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u46 Z1926 46),Z3505,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u28 Z988 28),Z7483,(R u28 Z988 28),(R u28 Z988 28)⟩,(R Z2210 u59 59),Z3801,(R Z5266 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5701 u100 100) u115 115) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u123 (R u91 Z1385 91) 123),Z2677,(R (R (R Z4749 u12 12) u76 76) u124 124)⟩,⟨⟨(R u71 Z369 71),(R Z5850 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1759 u100 100),Z2914,(R (R (R Z4858 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z779 u12 12),Z6883,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u7 Z1990 7),Z3585,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨Z1046,Z7672,Z1046,Z1046⟩,(R u109 Z2336 109),Z3835,(R Z5371 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5736 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1487,(R (R (R Z2717 u100 100) u115 115) u124 124),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z486,(R (R Z5871 u124 124) u127 127),Z486,Z486⟩,Z1819,Z3326,(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R u82 Z892 82),Z6939,(R u82 Z892 82),(R u82 Z892 82)⟩,Z2030,Z3661,(R Z5071 u124 124)⟩,⟨⟨Z1129,Z7825,Z1129,Z1129⟩,(R Z2423 u45 45),(R (R Z3895 u12 12) u76 76),(R Z5572 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5641 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1175 71),(R u57 Z2518 57),(R Z4172 u115 115)⟩,⟨⟨(R u71 Z321 71),(R Z5774 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u28 Z1611 28),(R u118 Z2821 118),(R (R (R Z4826 u12 12) u76 76) u100 100)⟩,⟨⟨Z679,Z6812,Z679,Z679⟩,(R Z1893 u45 45),Z3443,(R Z4935 u124 124)⟩,⟨⟨(R Z943 u27 27),Z7199,(R Z943 u27 27),(R Z943 u27 27)⟩,Z2136,Z3775,(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5667 u100 100) u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1225,(R Z2638 u59 59),(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R u7 Z340 7),(R Z5804 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1692 65),(R (R Z2877 u115 115) u127 127),(R (R (R Z4845 u12 12) u76 76) u100 100)⟩,⟨⟨(R u71 Z733 71),Z6865,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1937,Z3527,Z5008⟩,⟨⟨(R u82 Z999 82),Z7586,(R u82 Z999 82),(R u82 Z999 82)⟩,Z2245,Z3818,(R Z5276 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5706 u100 100) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u28 Z1405 28),Z2681,(R (R (R Z4756 u12 12) u76 76) u100 100)⟩,⟨⟨(R u1 Z398 1),(R Z5854 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1764 u100 100),(R Z2929 u128 128),(R (R (R Z4863 u12 12) u76 76) u115 115)⟩,⟨⟨Z794,Z6888,Z794,Z794⟩,(R u7 Z1996 7),Z3609,Z5043⟩,⟨⟨Z1073,Z7732,Z1073,Z1073⟩,(R u62 (R u46 Z2360 46) 62),Z3860,Z5511⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5740,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R Z1499 u89 89) u125 125),(R (R Z2740 u54 54) u61 61),(R (R Z4785 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),Z6715,(R Z492 u76 76),(R Z492 u76 76)⟩,Z1823,Z3351,(R (R (R Z4888 u12 12) u76 76) u127 127)⟩,⟨⟨(R u82 Z904 82),Z7017,(R u82 Z904 82),(R u82 Z904 82)⟩,Z2044,Z3670,(R Z5132 u100 100)⟩,⟨⟨(R u7 Z1139 7),Z7844,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2452 u107 107) u127 127),(R (R Z3982 u12 12) u76 76),(R Z5584 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5602,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1148 7),Z7852,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2463,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩,⟨⟨(R u7 Z304 7),(R (R Z5745 u115 115) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1577,(R (R Z2771 u113 113) u125 125),(R (R (R Z4790 u12 12) u76 76) u107 107)⟩,⟨⟨Z599,Z6743,Z599,Z599⟩,Z1828,Z3382,(R (R (R Z4893 u12 12) u76 76) u127 127)⟩,⟨⟨(R u82 Z912 82),Z7036,(R u82 Z912 82),(R u82 Z912 82)⟩,Z2055,Z3696,(R (R Z5137 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5652 u124 124) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1195,(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R Z4494 u100 100) u115 115)⟩,⟨⟨(R u71 Z328 71),(R Z5779 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1653 u92 92) u94 94),Z2836,(R (R (R Z4833 u12 12) u76 76) u115 115)⟩,⟨⟨Z705,Z6824,Z705,Z705⟩,(R u109 Z1905 109),Z3472,(R Z4977 u124 124)⟩,⟨⟨(R u28 Z975 28),Z7370,(R u28 Z975 28),(R u28 Z975 28)⟩,(R (R (R Z2185 u105 105) u110 110) u122 122),Z3784,(R Z5233 u124 124)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5691 u100 100) u124 124),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,Z1233,Z2670,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z360,(R Z5843 u115 115),Z360,Z360⟩,Z1724,Z2897,(R (R (R Z4850 u12 12) u76 76) u107 107)⟩,⟨⟨(R u71 Z745 71),Z6872,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u118 Z1962 118),Z3550,(R Z5016 u115 115)⟩,⟨⟨(R u82 Z1008 82),Z7627,(R u82 Z1008 82),(R u82 Z1008 82)⟩,Z2254,Z3826,(R Z5310 u124 124)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5715 u124 124),(R Z166 u12 12),(R Z166 u12 12)⟩,(R u28 (R Z1416 u27 27) 28),Z2686,(R (R (R Z4763 u12 12) u76 76) u115 115)⟩,⟨⟨Z440,(R Z5859 u127 127),Z440,Z440⟩,Z1790,Z3231,(R (R (R Z4869 u12 12) u76 76) u107 107)⟩,⟨⟨Z811,Z6894,Z811,Z811⟩,(R u71 Z2013 71),Z3635,(R (R Z5049 u115 115) u124 124)⟩,⟨⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z7806,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,(R u62 (R u46 Z2368 46) 62),Z3868,Z5538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5608 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u71 Z1163 71),Z2498,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u7 Z314 7),(R Z5751 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1582,(R u126 (R u118 Z2807 118) 126),(R (R Z4795 u12 12) u76 76)⟩,⟨⟨(R u109 Z632 109),Z6757,(R u109 Z632 109),(R u109 Z632 109)⟩,Z1833,Z3390,(R (R Z4898 u12 12) u76 76)⟩,⟨⟨(R u82 Z916 82),Z7126,(R u82 Z916 82),(R u82 Z916 82)⟩,Z2076,Z3752,Z5154⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5657 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1205,Z2619,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R u71 Z332 71),Z5783,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2849,(R (R (R Z4837 u12 12) u76 76) u127 127)⟩,⟨⟨(R u7 Z714 7),Z6835,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1920,Z3500,(R Z4991 u100 100)⟩,⟨⟨(R u28 Z979 28),Z7397,(R u28 Z979 28),(R u28 Z979 28)⟩,Z2194,Z3795,(R Z5246 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5698 u100 100) u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1313 u18 18) u30 30) u58 58),Z2674,(R (R (R Z4746 u12 12) u76 76) u115 115)⟩,⟨⟨(R u71 Z366 71),Z5847,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1743,(R u118 Z2905 118),(R (R Z4855 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),Z6878,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1984 7),Z3566,(R Z5020 u127 127)⟩,⟨⟨Z1023,Z7663,Z1023,Z1023⟩,(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),Z3830,Z5363⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5723 u107 107) u124 124),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1458,(R (R Z2714 u115 115) u124 124),(R (R (R Z4767 u12 12) u76 76) u127 127)⟩,⟨⟨Z476,(R (R Z5866 u115 115) u124 124),Z476,Z476⟩,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R Z3235 u61 61) u64 64),(R (R (R Z4873 u12 12) u76 76) u107 107)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z6898,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R u71 Z2021 71),Z3647,(R Z5055 u127 127)⟩,⟨⟨(R u118 (R u82 Z1109 82) 118),Z7817,(R u118 (R u82 Z1109 82) 118),(R u118 (R u82 Z1109 82) 118)⟩,Z2411,Z3882,(R Z5549 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5638 u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1171 71),(R (R Z2506 u110 110) u128 128),(R (R (R Z4042 u12 12) u76 76) u124 124)⟩,⟨⟨(R u71 Z318 71),(R (R Z5759 u107 107) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u91 Z1591 91),(R u126 (R u118 Z2815 118) 126),(R (R Z4813 u12 12) u76 76)⟩,⟨⟨Z646,Z6775,Z646,Z646⟩,Z1837,Z3425,Z4911⟩,⟨⟨Z940,Z7155,Z940,Z940⟩,(R Z2081 u100 100),Z3757,(R Z5181 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5662 u100 100) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1219,Z2632,(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R u7 Z336 7),(R (R Z5788 u124 124) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u1 Z1672 1),(R (R Z2873 u115 115) u127 127),(R (R (R Z4842 u12 12) u76 76) u100 100)⟩,⟨⟨(R u7 Z722 7),Z6859,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1928,Z3506,(R (R Z5001 u100 100) u127 127)⟩,⟨⟨Z989,Z7484,Z989,Z989⟩,Z2242,Z3803,(R Z5267 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5702 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u123 (R u91 Z1386 91) 123),Z2678,(R (R (R Z4750 u12 12) u76 76) u127 127)⟩,⟨⟨(R u71 Z370 71),(R Z5851 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1760 u100 100),(R u118 Z2916 118),(R (R (R Z4859 u12 12) u76 76) u107 107)⟩,⟨⟨(R Z781 u12 12),Z6884,(R Z781 u12 12),(R Z781 u12 12)⟩,(R u7 Z1992 7),Z3586,Z5036⟩,⟨⟨Z1058,Z7683,Z1058,Z1058⟩,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z3854,Z5375⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5737 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2718 u100 100) u124 124),(R (R (R Z4775 u12 12) u76 76) u107 107)⟩,⟨⟨(R Z487 u76 76),(R (R Z5872 u124 124) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,Z1820,Z3333,(R (R (R Z4884 u12 12) u76 76) u115 115)⟩,⟨⟨(R u82 Z894 82),Z6944,(R u82 Z894 82),(R u82 Z894 82)⟩,Z2036,Z3663,Z5102⟩,⟨⟨(R u7 Z1132 7),Z7827,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2425 u45 45),(R Z3927 u100 100),(R Z5575 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5642 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,Z2560,Z4177⟩,⟨⟨(R u71 Z322 71),Z5775,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u28 Z1612 28),Z2825,(R (R Z4827 u12 12) u76 76)⟩,⟨⟨Z683,Z6814,Z683,Z683⟩,Z1894,Z3446,Z4942⟩,⟨⟨(R u91 Z945 91),Z7274,(R u91 Z945 91),(R u91 Z945 91)⟩,(R u46 Z2154 46),Z3776,(R (R Z5192 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5670 u100 100) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1226,Z2666,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u7 Z341 7),(R (R Z5805 u107 107) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u65 Z1698 65),Z2878,(R (R (R Z4846 u12 12) u76 76) u100 100)⟩,⟨⟨(R u71 Z736 71),Z6866,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1951,Z3534,Z5009⟩,⟨⟨(R u82 Z1000 82),Z7614,(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z2247,Z3822,(R Z5278 u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5711,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u28 Z1407 28),Z2682,(R (R Z4757 u12 12) u76 76)⟩,⟨⟨(R u65 Z415 65),(R (R Z5855 u115 115) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1765,(R u57 Z2945 57),(R (R Z4864 u12 12) u76 76)⟩,⟨⟨Z798,Z6889,Z798,Z798⟩,(R u7 Z1997 7),Z3610,Z5044⟩,⟨⟨Z1074,Z7796,Z1074,Z1074⟩,(R u62 (R u46 Z2362 46) 62),Z3861,Z5515⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5741 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1553,(R (R Z2741 u54 54) u61 61),(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z6724,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,Z1824,Z3353,(R (R (R Z4889 u12 12) u76 76) u115 115)⟩,⟨⟨(R u82 Z905 82),Z7020,(R u82 Z905 82),(R u82 Z905 82)⟩,Z2047,Z3689,(R (R Z5133 u100 100) u115 115)⟩,⟨⟨(R u7 Z1141 7),Z7845,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2454,(R (R Z3986 u12 12) u76 76),(R (R Z5586 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5603 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1149 7),(R Z2479 u64 64),(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u7 Z305 7),Z5747,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1578 u27 27),(R u126 (R u118 Z2800 118) 126),(R (R Z4792 u12 12) u76 76)⟩,⟨⟨(R Z621 u45 45),Z6746,(R Z621 u45 45),(R Z621 u45 45)⟩,Z1829,Z3385,(R (R (R Z4894 u12 12) u76 76) u115 115)⟩,⟨⟨(R u82 Z913 82),Z7050,(R u82 Z913 82),(R u82 Z913 82)⟩,Z2058,Z3713,(R Z5146 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5653 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1197,(R u118 (R u82 Z2599 82) 118),(R Z4500 u100 100)⟩,⟨⟨(R u71 Z329 71),(R Z5780 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2842,(R (R Z4834 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),Z6825,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u109 Z1908 109),Z3473,(R Z4978 u127 127)⟩,⟨⟨Z976,Z7375,Z976,Z976⟩,(R (R (R Z2187 u105 105) u110 110) u122 122),Z3786,Z5237⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5693 u100 100) u115 115),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,Z1234,Z2671,(R (R (R Z4742 u12 12) u76 76) u107 107)⟩,⟨⟨(R u71 Z362 71),(R Z5844 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1726,(R (R Z2899 u54 54) u64 64),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R u71 Z746 71),Z6874,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1972 u110 110),Z3551,Z5017⟩,⟨⟨(R u82 Z1009 82),Z7628,(R u82 Z1009 82),(R u82 Z1009 82)⟩,Z2256,Z3827,(R (R Z5312 u124 124) u127 127)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5716 u127 127),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u28 (R (R Z1419 u12 12) u27 27) 28),Z2689,(R (R Z4764 u12 12) u76 76)⟩,⟨⟨Z459,(R Z5860 u124 124),Z459,Z459⟩,Z1791,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z4870 u12 12) u76 76) u107 107)⟩,⟨⟨(R u1 Z823 1),Z6895,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2016 71),Z3642,(R (R Z5050 u115 115) u127 127)⟩,⟨⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z7808,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,(R u46 (R Z2370 u45 45) 46),Z3875,(R Z5540 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5612 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1165 71),(R (R Z2501 u110 110) u128 128),(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R u7 Z315 7),(R (R Z5752 u124 124) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u91 Z1584 91),(R u126 (R u118 Z2809 118) 126),(R (R Z4796 u12 12) u76 76)⟩,⟨⟨(R u109 Z635 109),Z6760,(R u109 Z635 109),(R u109 Z635 109)⟩,Z1834,Z3399,(R (R (R Z4899 u12 12) u76 76) u124 124)⟩,⟨⟨Z917,Z7145,Z917,Z917⟩,(R Z2077 u100 100),Z3753,(R Z5155 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5658 u100 100) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1207,Z2620,(R (R Z4512 u100 100) u127 127)⟩,⟨⟨(R u71 Z333 71),(R Z5784 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1659,Z2850,(R (R (R Z4838 u12 12) u76 76) u100 100)⟩,⟨⟨(R u7 Z716 7),Z6837,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1924,Z3501,(R Z4992 u100 100)⟩,⟨⟨Z980,Z7466,Z980,Z980⟩,Z2198,Z3799,Z5262⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5699 u100 100) u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2675,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R u71 Z367 71),(R Z5848 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1746,Z2910,(R (R Z4856 u12 12) u76 76)⟩,⟨⟨Z758,Z6879,Z758,Z758⟩,(R u7 Z1986 7),Z3581,(R Z5023 u107 107)⟩,⟨⟨Z1032,Z7665,Z1032,Z1032⟩,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),Z3832,Z5367⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5732,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1461,(R (R Z2715 u100 100) u115 115),(R (R (R Z4772 u12 12) u76 76) u100 100)⟩,⟨⟨Z483,(R (R (R Z5868 u115 115) u124 124) u127 127),Z483,Z483⟩,(R (R (R Z1816 u100 100) u107 107) u115 115),Z3318,(R (R (R (R Z4874 u12 12) u76 76) u107 107) u124 124)⟩,⟨⟨(R u65 Z849 65),Z6899,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2022 71),Z3649,(R (R Z5056 u124 124) u127 127)⟩,⟨⟨(R u82 Z1114 82),Z7821,(R u82 Z1114 82),(R u82 Z1114 82)⟩,Z2418,Z3883,(R (R Z5554 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5639,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1172 71),(R u57 Z2509 57),(R (R (R Z4044 u12 12) u76 76) u124 124)⟩,⟨⟨(R u71 Z319 71),Z5768,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1603 u127 127),(R u126 (R u118 Z2816 118) 126),(R (R Z4815 u12 12) u76 76)⟩,⟨⟨Z652,Z6806,Z652,Z652⟩,Z1838,Z3427,(R Z4919 u124 124)⟩,⟨⟨(R Z941 u27 27),Z7158,(R Z941 u27 27),(R Z941 u27 27)⟩,(R Z2082 u100 100),Z3762,(R Z5184 u115 115)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5663 u100 100) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1222,(R Z2634 u59 59),(R Z4694 u115 115)⟩,⟨⟨(R u7 Z337 7),(R Z5796 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u1 Z1677 1),(R Z2874 u115 115),(R (R (R Z4843 u12 12) u76 76) u100 100)⟩,⟨⟨(R u7 Z723 7),Z6861,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1931,Z3519,Z5006⟩,⟨⟨(R u28 Z990 28),Z7488,(R u28 Z990 28),(R u28 Z990 28)⟩,Z2243,Z3805,(R Z5272 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5704 u100 100) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u123 (R u91 Z1387 91) 123),Z2679,(R (R Z4752 u12 12) u76 76)⟩,⟨⟨Z387,(R (R Z5852 u124 124) u127 127),Z387,Z387⟩,(R Z1761 u100 100),(R u118 Z2917 118),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),Z6885,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u7 Z1993 7),Z3594,(R Z5040 u124 124)⟩,⟨⟨Z1070,Z7687,Z1070,Z1070⟩,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z3858,(R Z5377 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5738 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2719,(R (R Z4780 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),Z6713,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1821,Z3335,(R (R Z4886 u12 12) u76 76)⟩,⟨⟨(R u82 Z899 82),Z6987,(R u82 Z899 82),(R u82 Z899 82)⟩,Z2041,Z3665,Z5117⟩,⟨⟨(R u7 Z1135 7),Z7828,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u109 Z2429 109),(R (R Z3974 u12 12) u76 76),(R Z5576 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5645 u115 115) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1186,(R (R Z2581 u54 54) u58 58),Z4179⟩,⟨⟨(R u71 Z325 71),Z5776,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1614,Z2826,(R (R (R Z4829 u12 12) u76 76) u107 107)⟩,⟨⟨Z689,Z6816,Z689,Z689⟩,(R Z1897 u45 45),Z3449,(R Z4950 u124 124)⟩,⟨⟨(R u91 Z948 91),Z7287,(R u91 Z948 91),(R u91 Z948 91)⟩,(R Z2160 u58 58),Z3778,(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5671 u100 100) u127 127),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,Z1229,Z2667,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R u7 Z342 7),(R (R Z5807 u107 107) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1706 u105 105) u113 113),Z2884,(R (R (R (R Z4847 u12 12) u76 76) u100 100) u124 124)⟩,⟨⟨(R u71 Z739 71),Z6867,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u118 Z1953 118),Z3545,(R Z5010 u124 124)⟩,⟨⟨Z1002,Z7621,Z1002,Z1002⟩,Z2248,Z3823,(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5712 u115 115),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u28 Z1409 28),Z2683,(R (R Z4758 u12 12) u76 76)⟩,⟨⟨(R u65 Z418 65),(R (R Z5856 u115 115) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1773,(R u57 Z2946 57),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨Z800,Z6890,Z800,Z800⟩,(R u71 Z2007 71),Z3611,(R Z5045 u124 124)⟩,⟨⟨Z1075,Z7798,Z1075,Z1075⟩,(R u62 (R u46 Z2364 46) 62),Z3862,(R Z5519 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5742 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1557,(R (R Z2743 u54 54) u61 61),(R (R (R Z4787 u12 12) u76 76) u100 100)⟩,⟨⟨(R Z515 u12 12),Z6727,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1825,Z3355,(R (R Z4890 u12 12) u76 76)⟩,⟨⟨(R u82 Z906 82),Z7030,(R u82 Z906 82),(R u82 Z906 82)⟩,Z2049,Z3690,(R Z5134 u100 100)⟩,⟨⟨(R u7 Z1143 7),Z7848,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u46 Z2455 46),(R (R Z3998 u12 12) u76 76),(R Z5588 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17105 ok17105)
