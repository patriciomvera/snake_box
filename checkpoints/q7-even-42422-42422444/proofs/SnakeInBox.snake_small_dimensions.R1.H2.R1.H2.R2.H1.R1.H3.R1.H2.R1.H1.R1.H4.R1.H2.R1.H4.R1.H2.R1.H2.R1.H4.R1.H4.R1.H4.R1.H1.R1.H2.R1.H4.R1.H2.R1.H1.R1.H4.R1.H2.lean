import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s43798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 7674611234566125731872) (lf 57349)) (node (lf 990879889489035404) (lf 112159514787894) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15638077637) (lf 136347495383094) (lf 15638077637) (lf 15638077637)) (node (lf 53332690018385) (lf 1103509466014089296) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10268844169) (lf 3244337) (lf 8560226107782356140102) (lf 10268844169)) (node (lf 88859811120685952352403462) (lf 1053962168901124186) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 1117015860944044090) (lf 7449747535) (lf 7449747535)) (node (lf 61029808365639) (lf 6494019600652427411464) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10805715081) (lf 3162463) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 1053925882802421784) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 9150639026026098540640) (lf 119311307530437) (lf 119311307530437)) (node (lf 1071986469458493610) (lf 7674566187574735667212) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1677910025) (lf 702645114081869848) (lf 1677910025) (lf 1677910025)) (node (lf 5033746499) (lf 8265096193911231774748) (lf 5033746499) (lf 5033746499)) (node (lf 123709622509721) (lf 1103492969715548186) (lf 123709622509721) (lf 123709622509721)) (node (lf 811091) (lf 7969876226739257507860) (lf 811091) (lf 811091)))) (node (node (node (lf 1335429) (lf 3260687) (lf 8560054952304818077732) (lf 1335429)) (node (lf 88521223381137) (lf 131948911968263) (lf 88521223381137) (lf 88521223381137)) (node (lf 50033081294923) (lf 981902372551442486) (lf 50033081294923) (lf 50033081294923)) (node (lf 1013431976714698912) (lf 8559919828922833928200) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 42334217805837) (lf 3440955) (lf 42334217805837) (lf 42334217805837)) (node (lf 127554490237064) (lf 1117018060974129252) (lf 127554490237064) (lf 127554490237064)) (node (lf 16040845519) (lf 8634058123372137234508) (lf 16040845519) (lf 16040845519)) (node (lf 135805726941383) (lf 8560181037701221892104) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013723795) (lf 3539301) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 8486466127796380549144) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641470535) (lf 1103463281693196296) (lf 52232641470535) (lf 52232641470535)) (node (lf 62129856929839) (lf 8191120057635816423436) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 119307280507017) (lf 1053925882802143239) (lf 119307280507017) (lf 119307280507017)) (node (lf 55531042086981) (lf 9150611967044938924060) (lf 55531042086981) (lf 55531042086981)) (node (lf 12765696389844703002698) (lf 1103478676735262756) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2007269) (lf 6051252714582900473878) (lf 2007269) (lf 2007269)))) (node (node (node (lf 4630585349) (lf 3391773) (lf 7969903258232626429990) (lf 4630585349)) (node (lf 6644097059) (lf 136348770959418) (lf 6644097059) (lf 6644097059)) (node (lf 8634058124478226456714) (lf 1080987063388209206) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15772475619) (lf 7305586267904576503816) (lf 15772475619) (lf 15772475619))) (node (node (lf 139275) (lf 3195211) (lf 139275) (lf 139275)) (node (lf 128654337392778) (lf 702645108377616408) (lf 128654337392778) (lf 128654337392778)) (node (lf 132506252353741) (lf 8412724220483030745172) (lf 132506252353741) (lf 132506252353741)) (node (lf 1621361843598311524) (lf 6124985642184786214924) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 86321931657363) (lf 3285391) (lf 86321931657363) (lf 86321931657363)) (node (lf 499733) (lf 8855473066865280729112) (lf 499733) (lf 499733)) (node (lf 118211661586583) (lf 1103463281961631756) (lf 118211661586583) (lf 118211661586583)) (node (lf 131407411994831) (lf 8191327223218675843084) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 32437673615379) (lf 954848892238331932) (lf 32437673615379) (lf 32437673615379)) (node (lf 117111747289221) (lf 954857684640153644) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305051) (lf 1103500667102363686) (lf 15101305051) (lf 15101305051)) (node (lf 8121147497) (lf 7969903249436533407766) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 73735) (lf 3227943) (lf 8191264189316566958122) (lf 73735)) (node (lf 10773348923200854310916) (lf 1053958870366240852) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130305886871693) (lf 1117004865827602490) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307766132901) (lf 7305631303900850290696) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 113259362467974) (lf 3424597) (lf 113259362467974) (lf 113259362467974)) (node (lf 130304007577771) (lf 83566776467480) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698586323) (lf 9150593984532266614870) (lf 14698586323) (lf 14698586323)) (node (lf 1974505) (lf 7305586270103599759372) (lf 1974505) (lf 1974505))) (node (node (lf 47832447000599) (lf 3424633) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104750433446281258) (lf 954848888547098652) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332287348761) (lf 1103478675661520916) (lf 53332287348761) (lf 53332287348761)) (node (lf 132507191877809) (lf 7969714097152671875092) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10477894764999764770828) (lf 954857688062918700) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14430101703) (lf 9150566939844758159404) (lf 14430101703) (lf 14430101703)) (node (lf 12913153249393756520526) (lf 1103503966308384816) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 1941725) (lf 7453277323980437848090) (lf 1941725) (lf 1941725))))) (node (node (node (node (lf 548869) (lf 3227913) (lf 7453376406470775062560) (lf 548869)) (node (lf 2080595991) (lf 117657073008694) (lf 2080595991) (lf 2080595991)) (node (lf 15637979273) (lf 1026932871938015286) (lf 15637979273) (lf 15637979273)) (node (lf 1585320401457315920) (lf 1044953869060997208) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1138699) (lf 3391797) (lf 8560226109981379395658) (lf 1138699)) (node (lf 11208532105) (lf 1117012563684425818) (lf 11208532105) (lf 11208532105)) (node (lf 6375989319) (lf 1117018059967332410) (lf 6375989319) (lf 6375989319)) (node (lf 65427854647335) (lf 8560054936911655288840) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 14027071633) (lf 3342687) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672337) (lf 8633995044390051610648) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330671253) (lf 9150666049822886068324) (lf 121510330671253) (lf 121510330671253)) (node (lf 15906726117) (lf 7453223273088327909388) (lf 15906726117) (lf 15906726117))) (node (node (lf 2214797333) (lf 83572212285464) (lf 2214797333) (lf 2214797333)) (node (lf 13624713411) (lf 8855392004271011168284) (lf 13624713411) (lf 13624713411)) (node (lf 15101272277) (lf 1103473178908606496) (lf 15101272277) (lf 15101272277)) (node (lf 2023669) (lf 8560181044298291658772) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1597575) (lf 3195157) (lf 7674728330355460833316) (lf 1597575)) (node (lf 123705863938193) (lf 136348502523958) (lf 123705863938193) (lf 123705863938193)) (node (lf 99739700883462732043010058) (lf 1053959967663112246) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 6913040483) (lf 6124985639985762959368) (lf 6913040483) (lf 6913040483))) (node (node (lf 86321394720901) (lf 3350935) (lf 86321394720901) (lf 86321394720901)) (node (lf 32438613270563) (lf 1080990363735162982) (lf 32438613270563) (lf 32438613270563)) (node (lf 62128917192781) (lf 9150621000632472748108) (lf 62128917192781) (lf 62128917192781)) (node (lf 9076870068535266394310) (lf 8191264170624869285896) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7748434236364146507923) (lf 3178857) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686353) (lf 8265123213309972791320) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 1103473177297993736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 61030076833839) (lf 7674638245168773726220) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 119307817394313) (lf 1080947482513244184) (lf 119307817394313) (lf 119307817394313)) (node (lf 14295802051) (lf 9150666010240467468316) (lf 14295802051) (lf 14295802051)) (node (lf 122610379350219) (lf 909817292937314340) (lf 122610379350219) (lf 122610379350219)) (node (lf 8121147479) (lf 8781370837496880168982) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 8560226090190170095654) (lf 4630683653)) (node (lf 11476967587) (lf 1053954470104891403) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 1080989262411497526) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772442787) (lf 8559964864919107715080) (lf 15772442787) (lf 15772442787))) (node (node (lf 253963) (lf 3391821) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 8412417942723020161048) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 9150593983432754987092) (lf 15101206673) (lf 15101206673)) (node (lf 15638257893) (lf 7305577262904345001996) (lf 15638257893) (lf 15638257893))) (node (node (lf 117108525703317) (lf 3408241) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691405351) (lf 9150666008041444212760) (lf 3691405351) (lf 3691405351)) (node (lf 135804116066455) (lf 738667312957390860) (lf 135804116066455) (lf 135804116066455)) (node (lf 1974385) (lf 6124994653782087483412) (lf 1974385) (lf 1974385))) (node (node (lf 120407060603027) (lf 1026906483658555403) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 1035922479140782124) (lf 1630279) (lf 1630279)) (node (lf 15101305045) (lf 1103478677137915946) (lf 15101305045) (lf 15101305045)) (node (lf 1121531563521933528) (lf 8781587010278994346006) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1122439) (lf 3162411) (lf 7453367408067613327408) (lf 1122439)) (node (lf 11611185285) (lf 1117009263874179083) (lf 11611185285) (lf 11611185285)) (node (lf 130306155323533) (lf 1053958868151468090) (lf 130306155323533) (lf 130306155323533)) (node (lf 9003074085041039229092) (lf 8781370829800298774536) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 3288473613) (lf 3359063) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 981868287690719256) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 9150639020528540401750) (lf 14430134467) (lf 14430134467)) (node (lf 58830516477995) (lf 8781325796003048243212) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 84023517546408279781031942) (lf 3187075) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 499771) (lf 1035913683047727132) (lf 499771) (lf 499771)) (node (lf 66526426865689) (lf 1103509461987557396) (lf 66526426865689) (lf 66526426865689)) (node (lf 1085498367919587536) (lf 7969732111551181389844) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10478020867438799912972) (lf 981879282806915083) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8486466157489704943750) (lf 9150620983040286703660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025195735) (lf 1103496271069052996) (lf 123710025195735) (lf 123710025195735)) (node (lf 2023647) (lf 7674755346455666966554) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 548875) (lf 3195149) (lf 8191264183819008819232) (lf 548875)) (node (lf 1318945) (lf 123151745204235) (lf 1318945) (lf 1318945)) (node (lf 15638143113) (lf 1117004865827602486) (lf 15638143113) (lf 15638143113)) (node (lf 1585320401054597152) (lf 1103512766159634536) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 614411) (lf 3522869) (lf 8781623070961850581072) (lf 614411)) (node (lf 15637733513) (lf 1117015860944044043) (lf 15637733513) (lf 15637733513)) (node (lf 14027448519) (lf 1080992560946430010) (lf 14027448519) (lf 14027448519)) (node (lf 128108608643271) (lf 7305793433487435923464) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1543675923) (lf 3473761) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 8265096191712208519192) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002017000365523092) (lf 134699302215688) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177933) (lf 7305658327697637818380) (lf 16175177933) (lf 16175177933))) (node (node (lf 48930482233353) (lf 954846693215076376) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161600707) (lf 9150548916650155622428) (lf 14161600707) (lf 14161600707)) (node (lf 14564368537) (lf 1103492970118201376) (lf 14564368537) (lf 14564368537)) (node (lf 2023651) (lf 8560262109091584475156) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1335443) (lf 3227927) (lf 7453250308979743342630) (lf 1335443)) (node (lf 15100813465) (lf 123151745237003) (lf 15100813465) (lf 15100813465)) (node (lf 129206509478091) (lf 1026940568519524406) (lf 129206509478091) (lf 129206509478091)) (node (lf 7181492323) (lf 7674512142180183867400) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293049477) (lf 3195205) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 1080992562758418538) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448525) (lf 8265105231896812109908) (lf 14027448525) (lf 14027448525)) (node (lf 9076870068535266164902) (lf 8781587002582412951560) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1946361877) (lf 3359083) (lf 1946361877) (lf 1946361877)) (node (lf 3959873587) (lf 8486511163792654336024) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 1103490769484300296) (lf 119311441748167) (lf 119311441748167)) (node (lf 13503521126143398363182) (lf 8560172032700990390284) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 972861642219094152) (lf 1116976278524854283) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125908377182403) (lf 963864884029079596) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245066907) (lf 1103503965503078436) (lf 122610245066907) (lf 122610245066907)) (node (lf 7986667575) (lf 8781397859094644441110) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074084997) (lf 3244321) (lf 7231916403891613597738) (lf 11074084997)) (node (lf 12013854883) (lf 1117004867103031372) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920104516) (lf 1117019159478976566) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 57731139264549) (lf 6272586614173472079880) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 647199) (lf 3539277) (lf 647199) (lf 647199)) (node (lf 33538393350181) (lf 9150287705672744402968) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 8855473099850629562452) (lf 5839167571) (lf 5839167571)) (node (lf 16712016103) (lf 8191020978444014092300) (lf 16712016103) (lf 16712016103))) (node (node (lf 7822122132367603810436) (lf 3359091) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11437512780695877238806) (lf 7822194192156302082076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076770979996205891734) (lf 909804098797781004) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 62129454063665) (lf 7969669061156398088212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 981870491076804746) (lf 1080949679992307723) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 56630687948871) (lf 9150503889449974857772) (lf 56630687948871) (lf 56630687948871)) (node (lf 14832803997) (lf 1103509463463952426) (lf 14832803997) (lf 14832803997)) (node (lf 136905574121688) (lf 7674566195271317061658) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 1122313) (lf 3375405) (lf 7969903263730184568880) (lf 1122313)) (node (lf 1026915284114751620) (lf 1053959967663112203) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707800064226900869260) (lf 1026938369496236090) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1892455) (lf 6272640657369000624136) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 3227993) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907620) (lf 1053925882802389016) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 8634103167064992415834) (lf 1744981) (lf 1744981)) (node (lf 13355992207350703931434) (lf 7453178237092054122508) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 117657945956486) (lf 3416479) (lf 117657945956486) (lf 117657945956486)) (node (lf 499741) (lf 954848888547131420) (lf 499741) (lf 499741)) (node (lf 12691900407449987498008) (lf 747680009770287126) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1085497268139327664) (lf 7453250299084138692628) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 88521223348365) (lf 1080958476085461003) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277897) (lf 116553870164022) (lf 13356277897) (lf 13356277897)) (node (lf 15101321431) (lf 972886379418288198) (lf 15101321431) (lf 15101321431)) (node (lf 3187075) (lf 8781559990880253329434) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 8781587015776552484896) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 126452897726518) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1044953874094915720) (lf 1035944469373550646) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 123709890961569) (lf 7231754255613330292744) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1663115) (lf 3277113) (lf 1663115) (lf 1663115)) (node (lf 15637815433) (lf 1053967666459263076) (lf 15637815433) (lf 15637815433)) (node (lf 14966972619) (lf 8265096220299510841420) (lf 14966972619) (lf 14966972619)) (node (lf 128108608413863) (lf 7453376393276635529224) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403094675) (lf 3391845) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 8855392002071987912728) (lf 11879686289) (lf 11879686289)) (node (lf 48934106587159) (lf 134705073578078) (lf 48934106587159) (lf 48934106587159)) (node (lf 15906480301) (lf 7305676342096147333132) (lf 15906480301) (lf 15906480301))) (node (node (lf 84122774184073) (lf 1026904286984699928) (lf 84122774184073) (lf 84122774184073)) (node (lf 8338874188302428700867) (lf 9150566931048665137180) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9150593986187843240088) (lf 1103509462792863776) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 1859763) (lf 7453178242589612261398) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1089541) (lf 3162395) (lf 7674737338654227218470) (lf 1089541)) (node (lf 2617548835) (lf 128652189450298) (lf 2617548835) (lf 2617548835)) (node (lf 129207314800843) (lf 1117012562409111606) (lf 129207314800843) (lf 129207314800843)) (node (lf 15504023779) (lf 5903633718300100444168) (lf 15504023779) (lf 15504023779))) (node (node (lf 7526974222789667537028) (lf 3260743) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129204227498147) (lf 1117024658043895920) (lf 129204227498147) (lf 129204227498147)) (node (lf 16174948559) (lf 8855401042256591503444) (lf 16174948559) (lf 16174948559)) (node (lf 66527500755045) (lf 5534689831825006821388) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46731190509573) (lf 3506539) (lf 46731190509573) (lf 46731190509573)) (node (lf 499763) (lf 8486529178191163850776) (lf 499763) (lf 499763)) (node (lf 119311441649815) (lf 1103503963624030216) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192090831) (lf 8191264172823892541452) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 17044376608787) (lf 85770967105564) (lf 17044376608787) (lf 17044376608787)) (node (lf 15369674949) (lf 1035922479140749356) (lf 15369674949) (lf 15369674949)) (node (lf 999920078253867162) (lf 1103490771497566246) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2023655) (lf 7674728322658879438870) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 7674728333653995716650) (lf 11074183301)) (node (lf 1351717) (lf 1008922873824018516) (lf 1351717) (lf 1351717)) (node (lf 114912724082885) (lf 954875276826345530) (lf 114912724082885) (lf 114912724082885)) (node (lf 1603336999258325028) (lf 7969687068957837836296) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187975) (lf 3293521) (lf 1187975) (lf 1187975)) (node (lf 11068316686594672508940) (lf 7895981166252251250712) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5839151171) (lf 9150566962934502342742) (lf 5839151171) (lf 5839151171)) (node (lf 16175145189) (lf 5903633720499123699724) (lf 16175145189) (lf 16175145189))) (node (node (lf 954848893111279748) (lf 3506547) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 991257) (lf 8855211860285916020764) (lf 991257) (lf 991257)) (node (lf 53332287348821) (lf 999876091345354764) (lf 53332287348821) (lf 53332287348821)) (node (lf 1657386792259289136) (lf 6272586620770541846548) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 18143888236557) (lf 1116978478823964700) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736550504854511622) (lf 8486457131592242069548) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 53332690034775) (lf 1103492971191943216) (lf 53332690034775) (lf 53332690034775)) (node (lf 1007677) (lf 7453232287984164061210) (lf 1007677) (lf 1007677)))) (node (node (node (lf 1188963496369373188) (lf 3522861) (lf 7969930285327948841008) (lf 1188963496369373188)) (node (lf 10846928735012479320070) (lf 1117010364661170262) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695823) (lf 1053962166686400570) (lf 1695823) (lf 1695823)) (node (lf 61029942616135) (lf 7674593206973476683784) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9731940489) (lf 3440987) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 954846689523875864) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522516036) (lf 9150639022727563657306) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 131407411765419) (lf 6272613637970259607564) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1677910037) (lf 3539325) (lf 1677910037) (lf 1677910037)) (node (lf 1597507) (lf 1116978477548388380) (lf 1597507) (lf 1597507)) (node (lf 136903762043093) (lf 1103509462121775126) (lf 136903762043093) (lf 136903762043093)) (node (lf 974899) (lf 7674638249566820237332) (lf 974899) (lf 974899))) (node (node (lf 720662262378037388) (lf 9060171830) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15638143175) (lf 125351036928054) (lf 15638143175) (lf 15638143175)) (node (lf 14967070927) (lf 1103503968053215306) (lf 14967070927) (lf 14967070927)) (node (lf 3293443) (lf 7305658338692754096160) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 7453277327278972731424) (lf 90117)) (node (lf 2214846491) (lf 116557292929078) (lf 2214846491) (lf 2214846491)) (node (lf 14027366537) (lf 954875276826345526) (lf 14027366537) (lf 14027366537)) (node (lf 53332690018337) (lf 1103512764549021776) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 10268844169) (lf 3309873) (lf 8781587036667273412678) (lf 10268844169)) (node (lf 15503515811) (lf 1080983764853276683) (lf 15503515811) (lf 15503515811)) (node (lf 5302214727) (lf 1035953265466703930) (lf 5302214727) (lf 5302214727)) (node (lf 56631493189671) (lf 7305676339897124077576) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 11879456905) (lf 3244383) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 1116976278525132824) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 9150666047623862812768) (lf 119311307530389) (lf 119311307530389)) (node (lf 1062978719843958954) (lf 8560009903114404757516) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 48929945346057) (lf 774702701744422923) (lf 48929945346057) (lf 48929945346057)) (node (lf 6644359235) (lf 8412670146501176623132) (lf 6644359235) (lf 6644359235)) (node (lf 16711885015) (lf 909811795379175450) (lf 16711885015) (lf 16711885015)) (node (lf 811059) (lf 7453376399873705295892) (lf 811059) (lf 811059)))) (node (node (node (lf 1597573) (lf 3293455) (lf 7453277329477995986980) (lf 1597573)) (node (lf 10805813401) (lf 131950455947318) (lf 10805813401) (lf 10805813401)) (node (lf 50032947060803) (lf 1008923970718318646) (lf 50032947060803) (lf 50032947060803)) (node (lf 1013431976446263456) (lf 5534689829625983565832) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 80999653353768227677749252) (lf 3473723) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127555161342088) (lf 1117018059967332363) (lf 127555161342088) (lf 127555161342088)) (node (lf 1712209) (lf 9150566957436944203852) (lf 1712209) (lf 1712209)) (node (lf 135805726941351) (lf 8781541966586139164680) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161207443) (lf 3359079) (lf 14161207443) (lf 14161207443)) (node (lf 1450129) (lf 8634040080386325397528) (lf 1450129) (lf 1450129)) (node (lf 47834326425623) (lf 1103464381204840456) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129856897103) (lf 8560054939110678544396) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 88520954912905) (lf 1053925882802143243) (lf 88520954912905) (lf 88520954912905)) (node (lf 11953868503918561476612) (lf 8855473069064303984668) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 12765696389844703002650) (lf 1103489671851704356) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2007253) (lf 7305631311597431685142) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1409392645) (lf 3440925) (lf 8191264187117543702566) (lf 1409392645)) (node (lf 3422904355) (lf 954875276826345483) (lf 3422904355) (lf 3422904355)) (node (lf 8634058123378647646346) (lf 1117015860944044086) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15504007363) (lf 7453160220494521352200) (lf 15504007363) (lf 15504007363))) (node (node (lf 253969) (lf 3244363) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 702645108646051864) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 8486511196778003169364) (lf 123709085556881) (lf 123709085556881)) (node (lf 1621361844068098150) (lf 6272559594774731063308) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 117108257235091) (lf 3309935) (lf 117108257235091) (lf 117108257235091)) (node (lf 303125) (lf 9150620972045170425880) (lf 303125) (lf 303125)) (node (lf 135804653068487) (lf 666609718919331852) (lf 135804653068487) (lf 135804653068487)) (node (lf 16040943823) (lf 8560262104693537964044) (lf 16040943823) (lf 16040943823))) (node (node (lf 85231410240267290920763402) (lf 963856091224653852) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311429) (lf 981879282807029804) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832853205) (lf 972868787232243750) (lf 14832853205) (lf 14832853205)) (node (lf 8121147481) (lf 8560199059796312801302) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 188423) (lf 3260711) (lf 8560199070791429079082) (lf 188423)) (node (lf 11611185315) (lf 1080980466318344203) (lf 11611185315) (lf 11611185315)) (node (lf 130306155323589) (lf 981901273039798330) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108474179749) (lf 7453205256490795139080) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1187857) (lf 3473749) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 918817891968008216) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 8634103164865969160278) (lf 14295916739) (lf 14295916739)) (node (lf 2040041) (lf 7453160222693544607756) (lf 2040041) (lf 2040041))) (node (node (lf 84022336846697872777953286) (lf 3449251) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104750433446281242) (lf 963856087936057372) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 66526426882073) (lf 1103489670777962516) (lf 66526426882073) (lf 66526426882073)) (node (lf 132507057856721) (lf 7231862348601457147924) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10478020867438799962132) (lf 954857684640038923) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15503843527) (lf 9150593961442522431532) (lf 15503843527) (lf 15503843527)) (node (lf 105784551419033653416149022) (lf 1103509463866605616) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16376496348) (lf 7453367395972985421850) (lf 16376496348) (lf 16376496348))))) (node (node (node (node (lf 286727) (lf 3260681) (lf 7674737335355692335136) (lf 286727)) (node (lf 6375596059) (lf 119855827861558) (lf 6375596059) (lf 6375596059)) (node (lf 15638143185) (lf 1035940071326974006) (lf 15638143185) (lf 15638143185)) (node (lf 1585320401457315872) (lf 1103512765085892696) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 106507) (lf 3424565) (lf 8781587038866296668234) (lf 106507)) (node (lf 15637733541) (lf 1026943867054456843) (lf 15637733541) (lf 15637733541)) (node (lf 7449731143) (lf 1053968763756265530) (lf 7449731143) (lf 7449731143)) (node (lf 108203214782563847118798886) (lf 8781415865796572561416) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14027202705) (lf 3375457) (lf 14027202705) (lf 14027202705)) (node (lf 1369121227842879504) (lf 8855355973274968883224) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002018649834406084) (lf 9150639029324633423974) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 15906726093) (lf 8191093036038052151308) (lf 15906726093) (lf 15906726093))) (node (node (lf 1677893641) (lf 83566776221707) (lf 1677893641) (lf 1677893641)) (node (lf 14161584323) (lf 9150539909450900865052) (lf 14161584323) (lf 14161584323)) (node (lf 136904298930389) (lf 1103475377931894816) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007267) (lf 7674755343157132083220) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1204363) (lf 3227925) (lf 7674755351953225105444) (lf 1204363)) (node (lf 15100813469) (lf 136348770959414) (lf 15100813469) (lf 15100813469)) (node (lf 99740291179273090748661770) (lf 1080981565829988406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181475939) (lf 6493920521460625080328) (lf 7181475939) (lf 7181475939))) (node (node (lf 95118293082253) (lf 3547567) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831877675) (lf 1117019160485757030) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502292496) (lf 9150639015030982262860) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9076870068535266394278) (lf 8560199052099731406856) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1220629) (lf 3228009) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 8855419023669752184856) (lf 1466419) (lf 1466419)) (node (lf 103366625961301253300994070) (lf 1103475376321282056) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13503521126143666995278) (lf 8560081960708442816524) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 720660063086346376) (lf 1080947480969019403) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15369543875) (lf 94561892745260) (lf 15369543875) (lf 15369543875)) (node (lf 122610379350171) (lf 1103496268921569316) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147447) (lf 7453223278585886048278) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 8781587019075087368230) (lf 4630814725)) (node (lf 12013838499) (lf 1080976068271767563) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 1117018059967332406) (lf 44535388921869) (lf 44535388921869)) (node (lf 8634112179769926238370) (lf 8781325793804024987656) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 385035) (lf 3440973) (lf 385035) (lf 385035)) (node (lf 33538124898341) (lf 8486204919017992585240) (lf 33538124898341) (lf 33538124898341)) (node (lf 16174948497) (lf 8486529211176512684116) (lf 16174948497) (lf 16174948497)) (node (lf 15638257893) (lf 7453151215494289850380) (lf 15638257893) (lf 15638257893))) (node (node (lf 117108257235077) (lf 3441009) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691307031) (lf 774704901438930972) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061571270) (lf 1103475376589717516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129856913489) (lf 7305586274501646270484) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85772310036618) (lf 1026906486276390940) (lf 85772310036618) (lf 85772310036618)) (node (lf 47834057990211) (lf 1053936877918699564) (lf 47834057990211) (lf 47834057990211)) (node (lf 15101305037) (lf 1103492970789290026) (lf 15101305037) (lf 15101305037)) (node (lf 136905708437736) (lf 8560262110191096102934) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1237127) (lf 3195179) (lf 7674728336952530599984) (lf 1237127)) (node (lf 15369347237) (lf 1117009265149542484) (lf 15369347237) (lf 15369347237)) (node (lf 130305886822541) (lf 1080980466318344250) (lf 130305886822541) (lf 130305886822541)) (node (lf 9003056068993060733092) (lf 7453223270889304653832) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5435957261) (lf 3408215) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577741) (lf 1008889885857595416) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 9150666042126304673878) (lf 14430134419) (lf 14430134419)) (node (lf 13355992209000575549514) (lf 5903651734897633214476) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124077) (lf 1053928081825644572) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769369) (lf 1044916485665652756) (lf 66526963769369) (lf 66526963769369)) (node (lf 1085498367919587504) (lf 7305658332095684329492) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88521223397525) (lf 1008900880973791243) (lf 88521223397525) (lf 88521223397525)) (node (lf 14027382981) (lf 9150638997438796218412) (lf 14027382981) (lf 14027382981)) (node (lf 123710025195727) (lf 1103503967650562116) (lf 123710025195727) (lf 123710025195727)) (node (lf 1958111) (lf 7969903251635556663322) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 8560199065293870940192) (lf 286739)) (node (lf 53328528777241) (lf 123154631229494) (lf 53328528777241) (lf 53328528777241)) (node (lf 1044953874766020804) (lf 963886874261880886) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 123710025179345) (lf 5460866824533992112136) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155211) (lf 3424567) (lf 8781695128555888640080) (lf 1155211)) (node (lf 11879620745) (lf 1117015862219309152) (lf 11879620745) (lf 11879620745)) (node (lf 14966989007) (lf 1117021358502264890) (lf 14966989007) (lf 14966989007)) (node (lf 131407277777095) (lf 7453367386077380771848) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (node (lf 1369155862660497424) (lf 8412670144302153367576) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9003002018649834291348) (lf 134701986570288) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175177901) (lf 7453232280287582666764) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972959257) (lf 963853892201398296) (lf 5972959257) (lf 5972959257)) (node (lf 15235342531) (lf 8265123215508996046876) (lf 15235342531) (lf 15235342531)) (node (lf 16711950553) (lf 1103496268653133856) (lf 16711950553) (lf 16711950553)) (node (lf 2023635) (lf 5903651740395191353366) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597587) (lf 3277079) (lf 7453277330577507614758) (lf 1597587)) (node (lf 15100813457) (lf 125351036928011) (lf 15100813457) (lf 15100813457)) (node (lf 129207314784459) (lf 1035947767908483126) (lf 129207314784459) (lf 129207314784459)) (node (lf 6913024067) (lf 7969660047360073564168) (lf 6913024067) (lf 6913024067))) (node (node (lf 112710479093893) (lf 3162439) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884532267570048622602) (lf 1117021359509012586) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123709085573325) (lf 8412679184486756958292) (lf 123709085573325) (lf 123709085573325)) (node (lf 9076870067985174806694) (lf 8191327221019652587528) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46731190542357) (lf 3391851) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840803) (lf 8634085116382599184408) (lf 3959840803) (lf 3959840803)) (node (lf 122610110881991) (lf 1103492968507588616) (lf 122610110881991) (lf 122610110881991)) (node (lf 13503516619794991923246) (lf 7453376395475658784780) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 972865490711134344) (lf 1116976279800709144) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14295867589) (lf 981879282806997036) (lf 14295867589) (lf 14295867589)) (node (lf 122610245001371) (lf 1103509463061299236) (lf 122610245001371) (lf 122610245001371)) (node (lf 2040055) (lf 7453250300183650320406) (lf 2040055) (lf 2040055)))) (node (node (node (lf 10000375941) (lf 3277089) (lf 7453277332776530870314) (lf 10000375941)) (node (lf 15235080355) (lf 963886877550231636) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104460) (lf 1080992560946430006) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 57731139018789) (lf 7305604282303086018568) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647215) (lf 3178833) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 774702702415675416) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 9150621005030519259220) (lf 6107603027) (lf 6107603027)) (node (lf 16712016103) (lf 8559955859918876213260) (lf 16712016103) (lf 16712016103))) (node (node (lf 954848893111279762) (lf 3391859) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 450585) (lf 8264916049926136627228) (lf 450585) (lf 450585)) (node (lf 9076798002144061472918) (lf 1103496267310956556) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1657386792662138960) (lf 8559964871516177481748) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 119857170497674) (lf 1080949681804935196) (lf 119857170497674) (lf 119857170497674)) (node (lf 12027664488512300269574) (lf 7896161321232462676012) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 14832738461) (lf 1103512761998884906) (lf 14832738461) (lf 14832738461)) (node (lf 1007723) (lf 8781370839695903424538) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9739988966106397196292) (lf 3440941) (lf 8191264192615101841456) (lf 9739988966106397196292)) (node (lf 1368103) (lf 1053959969877868630) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 1117010363385823290) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 57731273482311) (lf 7231871349203642138632) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 3288604689) (lf 3277145) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907596) (lf 1080947480969265176) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972369477) (lf 9150612001129799385178) (lf 48933972369477) (lf 48933972369477)) (node (lf 130307900137643) (lf 7674539165976971395084) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 117657878806662) (lf 3441021) (lf 117657878806662) (lf 117657878806662)) (node (lf 4094009373) (lf 981870486714007580) (lf 4094009373) (lf 4094009373)) (node (lf 12691900407449987481624) (lf 1103478675795738646) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 1007735) (lf 7674611227969055965204) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682645) (lf 1116987274648551468) (lf 121506840682645) (lf 121506840682645)) (node (lf 14564335815) (lf 117653516009526) (lf 14564335815) (lf 14564335815)) (node (lf 15101321423) (lf 1103503967784779846) (lf 15101321423) (lf 15101321423)) (node (lf 3195139) (lf 8560262112390119358490) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 8560262115688654241824) (lf 1106053)) (node (lf 10625756950164884652056) (lf 126453166161974) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1044953874766020744) (lf 1053958868151468086) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 123709890896033) (lf 7305541231908302716936) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1155085) (lf 3309881) (lf 1155085) (lf 1155085)) (node (lf 96768164659336) (lf 1080989262411497483) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040714443) (lf 9150539935839179931724) (lf 16040714443) (lf 16040714443)) (node (lf 131407143526599) (lf 7674737322161552801800) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12013707411) (lf 3424613) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 9150539907251877609496) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 134705744666728) (lf 52232775721031) (lf 52232775721031)) (node (lf 8855504637150434525356) (lf 7453250294686092181516) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 119307280507029) (lf 1026904284635267083) (lf 119307280507029) (lf 119307280507029)) (node (lf 1613893) (lf 9150593952646429409308) (lf 1613893) (lf 1613893)) (node (lf 1794139) (lf 1103512761327796256) (lf 1794139) (lf 1794139)) (node (lf 1728691) (lf 7969687076654419230742) (lf 1728691) (lf 1728691)))) (node (node (node (lf 872488965) (lf 3195163) (lf 7969885243834116915238) (lf 872488965)) (node (lf 2885984291) (lf 131948912001035) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 1026943867054456886) (lf 129207314768067) (lf 129207314768067)) (node (lf 15772459235) (lf 6051207670890045292552) (lf 15772459235) (lf 15772459235))) (node (node (lf 7527046280383705464964) (lf 3293511) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 94569476931722) (lf 1117024657037197323) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101206733) (lf 9150548947436481200212) (lf 15101206733) (lf 15101206733)) (node (lf 66528037642343) (lf 5682263784414951669772) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5704491029) (lf 3539307) (lf 5704491029) (lf 5704491029)) (node (lf 417829) (lf 8634103130781108699160) (lf 417829) (lf 417829)) (node (lf 135804250415255) (lf 1103509461182251016) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175194343) (lf 8560199054298754662412) (lf 16175194343) (lf 16175194343))) (node (node (lf 32437673631771) (lf 85765531074571) (lf 32437673631771) (lf 32437673631771)) (node (lf 14295801989) (lf 1053936877918666796) (lf 14295801989) (lf 14295801989)) (node (lf 999920078253801626) (lf 1103492970520854566) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2023639) (lf 7453376400973216923670) (lf 2023639) (lf 2023639)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 7453376411968333201450) (lf 13221666949)) (node (lf 6778298403) (lf 1008922871206674443) (lf 6778298403) (lf 6778298403)) (node (lf 114912724082829) (lf 981896874993221690) (lf 114912724082829) (lf 114912724082829)) (node (lf 1603338648727093284) (lf 8559982879317617229832) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1695889) (lf 3342673) (lf 1695889) (lf 1695889)) (node (lf 11068316684945203691532) (lf 8264916047727113371672) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5839151123) (lf 8412724221582542372950) (lf 5839151123) (lf 5839151123)) (node (lf 16712016101) (lf 6124994649384040972300) (lf 16712016101) (lf 16712016101))) (node (node (lf 1237015) (lf 3539315) (lf 1237015) (lf 1237015)) (node (lf 171531867439128) (lf 9150359765465805717532) (lf 171531867439128) (lf 171531867439128)) (node (lf 66526426882133) (lf 1103509461450686476) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507192107217) (lf 7453178241490100633620) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15944730714125) (lf 94567328563244) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 9150539918246993887276) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332690001999) (lf 909823890007081008) (lf 53332690001999) (lf 53332690001999)) (node (lf 25502367804) (lf 7305676349792728727578) (lf 25502367804) (lf 25502367804)))) (node (node (node (lf 1188963496839159814) (lf 3408175) (lf 8191264203610218119236) (lf 1188963496839159814)) (node (lf 10847144907794593103878) (lf 1008926169741606923) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465227) (lf 1080983764853276730) (lf 5436465227) (lf 5436465227)) (node (lf 61029942616103) (lf 8191102041038283653128) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10805715085) (lf 3473755) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 963853888912834584) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522515988) (lf 9150666044325327929434) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 129207851638955) (lf 7231844329804901122060) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 18143619768329) (lf 3383707) (lf 18143619768329) (lf 18143619768329)) (node (lf 4765294659) (lf 8633995046589074866204) (lf 4765294659) (lf 4765294659)) (node (lf 119311441764505) (lf 1071939182941552662) (lf 119311441764505) (lf 119311441764505)) (node (lf 1007715) (lf 7305793440084505690132) (lf 1007715) (lf 1007715))) (node (node (lf 990879889489084564) (lf 3892756491) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14564253833) (lf 126450682773558) (lf 14564253833) (lf 14564253833)) (node (lf 14967038159) (lf 1103509465611436106) (lf 14967038159) (lf 14967038159)) (node (lf 3318163) (lf 7453232291282698944544) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 7453367399271520305184) (lf 155653)) (node (lf 2214846487) (lf 116557561364534) (lf 2214846487) (lf 2214846487)) (node (lf 15638143173) (lf 963882476215304246) (lf 15638143173) (lf 15638143173)) (node (lf 53332689952801) (lf 1103503968992739416) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1187977) (lf 3326257) (lf 7969930299621600002122) (lf 1187977)) (node (lf 126455045701766) (lf 1117012563415990362) (lf 126455045701766) (lf 126455045701766)) (node (lf 6375989323) (lf 1053967664244621370) (lf 6375989323) (lf 6375989323)) (node (lf 65428391780423) (lf 7453250292487068925960) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 14026940553) (lf 3277151) (lf 14026940553) (lf 14026940553)) (node (lf 11142328842871013457958) (lf 7896125281440327368728) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 117112149942421) (lf 9150621013826612281444) (lf 117112149942421) (lf 117112149942421)) (node (lf 1071985919098699946) (lf 8781370831999322030092) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5972893719) (lf 774702708119928856) (lf 5972893719) (lf 5972893719)) (node (lf 97322144410151951708749891) (lf 8486457122796149047324) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14564384921) (lf 1103509462390210586) (lf 14564384921) (lf 14564384921)) (node (lf 679987) (lf 7674737328758622568468) (lf 679987) (lf 679987)))) (node (node (node (lf 1204359) (lf 3326223) (lf 8560081973902582349860) (lf 1204359)) (node (lf 123705863938201) (lf 131948911968267) (lf 123705863938201) (lf 123705863938201)) (node (lf 58829979623499) (lf 1026938369496236086) (lf 58829979623499) (lf 58829979623499)) (node (lf 1013430876934635680) (lf 5682263782215928414216) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 81000833945388945089052676) (lf 3506491) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127555161325704) (lf 1117018061242564708) (lf 127555161325704) (lf 127555161325704)) (node (lf 62127843434573) (lf 9150593979034708475980) (lf 62127843434573) (lf 62127843434573)) (node (lf 131407143297191) (lf 7674755336560062316552) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013756563) (lf 3424615) (lf 12013756563) (lf 12013756563)) (node (lf 1974449) (lf 8855401009271242670104) (lf 1974449) (lf 1974449)) (node (lf 52232641372183) (lf 1103469878763061256) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129856897071) (lf 8781415867995595816972) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 119307817394325) (lf 1053925885017407512) (lf 119307817394325) (lf 119307817394325)) (node (lf 11953940561512599404548) (lf 9150620974244193681436) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12765696389844702937114) (lf 1103490771363348516) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2023543) (lf 7453205264187376533526) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483134469) (lf 3473693) (lf 8560199068592405823526) (lf 2483134469)) (node (lf 6644129827) (lf 963882476215304203) (lf 6644129827) (lf 6644129827)) (node (lf 8634058124478159274122) (lf 1035953265466703926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15504007331) (lf 7674521149379438624776) (lf 15504007331) (lf 15504007331))) (node (node (lf 385041) (lf 3342667) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 7895909108658213191704) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178579089) (lf 8634085149367948017748) (lf 132505178579089) (lf 132505178579089)) (node (lf 1621361844068098148) (lf 6493920523659648335884) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 117108525670547) (lf 3342703) (lf 117108525670547) (lf 117108525670547)) (node (lf 4093943829) (lf 8855491081263790243864) (lf 4093943829) (lf 4093943829)) (node (lf 122609976533143) (lf 720652914447876108) (lf 122609976533143) (lf 122609976533143)) (node (lf 16040911055) (lf 5682272796012252938260) (lf 16040911055) (lf 16040911055))) (node (node (lf 85232590831888008332066826) (lf 981870490002604060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182341) (lf 1008900880973905964) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832853197) (lf 1103503965637296166) (lf 14832853197) (lf 14832853197)) (node (lf 8121032793) (lf 8781559988681230073878) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 319495) (lf 3309863) (lf 8781559999676346351658) (lf 319495)) (node (lf 15369281699) (lf 1117009263874179079) (lf 15369281699) (lf 15369281699)) (node (lf 114912724033677) (lf 1008922871206674490) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497435301) (lf 7674566185375712411656) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1140957193) (lf 3490133) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125925) (lf 954846689523843096) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 9150611998930776129622) (lf 14295916691) (lf 14295916691)) (node (lf 1925227) (lf 7674521151578461880332) (lf 1925227) (lf 1925227))) (node (node (lf 84023517438318590189256710) (lf 3473785) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11585104750433446215706) (lf 1008892084880850972) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 66526963769429) (lf 1103492969312894996) (lf 66526963769429) (lf 66526963769429)) (node (lf 132507057856689) (lf 7453223277486374420500) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10478020867438799962124) (lf 954857688331354156) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15503909063) (lf 8855464070661142249516) (lf 15503909063) (lf 15503909063)) (node (lf 12913153249393488019486) (lf 1044931878828441648) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 16577847519) (lf 7453376403172240179226) (lf 16577847519) (lf 16577847519))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 7674755349754201849888) (lf 155659)) (node (lf 6375596055) (lf 119856096297014) (lf 6375596055) (lf 6375596055)) (node (lf 14564335753) (lf 1053954470104891446) (lf 14564335753) (lf 14564335753)) (node (lf 1585320401457250336) (lf 1103509466953613406) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 221195) (lf 3473717) (lf 8191327257303536304202) (lf 221195)) (node (lf 11879637129) (lf 1053965465221333003) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 1080990361923141690) (lf 7449862223) (lf 7449862223)) (node (lf 108203214755541699262988326) (lf 7453277314084833198088) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7674638256168252833928) (lf 3408225) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1369155862660497452) (lf 9150503878454858579992) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9003002018649834406036) (lf 9150666050922397696102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 15906726061) (lf 8560027917512914272268) (lf 15906726061) (lf 15906726061))) (node (node (lf 5972893717) (lf 918817891967762443) (lf 5972893717) (lf 5972893717)) (node (lf 15235326147) (lf 8265105201110486532124) (lf 15235326147) (lf 15235326147)) (node (lf 123709622493337) (lf 1103489671583268896) (lf 123709622493337) (lf 123709622493337)) (node (lf 2007251) (lf 7969903248337021779988) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1335435) (lf 3162391) (lf 7969903257133114802212) (lf 1335435)) (node (lf 10805780625) (lf 112155286781963) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233317385788735498) (lf 1117010363385823286) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6778806339) (lf 7305577260705321746440) (lf 6778806339) (lf 6778806339))) (node (node (lf 112710479126669) (lf 3457347) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831894059) (lf 1117019160754192486) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396716465226540220432) (lf 9150666036628746534988) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8781695141208057757862) (lf 8781559980984648679432) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 46731190509587) (lf 3309929) (lf 46731190509587) (lf 46731190509587)) (node (lf 450611) (lf 9150566928849641881624) (lf 450611) (lf 450611)) (node (lf 103367511432038939215151126) (lf 1103478674856214536) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 110620845065368920025317422) (lf 7453367388276404027404) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7969714099905612644488) (lf 1116976278524854279) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 117111747289283) (lf 918828887084285996) (lf 117111747289283) (lf 117111747289283)) (node (lf 121510733373595) (lf 936838890701586468) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986798679) (lf 7305658333195195957270) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 9463472261) (lf 3178785) (lf 8560289140584953397286) (lf 9463472261)) (node (lf 15235063971) (lf 1117004866834595916) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 1053968763756265526) (lf 42336231399437) (lf 42336231399437)) (node (lf 1876069) (lf 5903651732698609958920) (lf 1876069) (lf 1876069))) (node (node (lf 647179) (lf 3457357) (lf 647179) (lf 647179)) (node (lf 24741897609229) (lf 8633778871607937433624) (lf 24741897609229) (lf 24741897609229)) (node (lf 8855446076609906966672) (lf 8855464092651374805076) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175145191) (lf 7674512144379207122956) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108525670533) (lf 3457393) (lf 117108525670533) (lf 117108525670533)) (node (lf 7986405415) (lf 774704901707366428) (lf 7986405415) (lf 7986405415)) (node (lf 8191327264458147414166) (lf 1103478675124649996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 62129856913457) (lf 7453160227091591118868) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 981870491076804746) (lf 1053928081825431563) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 56630151012419) (lf 1080958476085575724) (lf 56630151012419) (lf 56630151012419)) (node (lf 15101304989) (lf 909820591472197674) (lf 15101304989) (lf 15101304989)) (node (lf 136905708437720) (lf 7305631313796454940698) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 1368199) (lf 3244331) (lf 7453376415266868084784) (lf 1368199)) (node (lf 15369281669) (lf 1008923973335646294) (lf 15369281669) (lf 15369281669)) (node (lf 8707854109071898132676) (lf 1117009263874179130) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9003074083391570215076) (lf 7674584199774221926408) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731785) (lf 3424599) (lf 2214731785) (lf 2214731785)) (node (lf 130303739076749) (lf 1026904284635512856) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 8486511200076538052698) (lf 14698569923) (lf 14698569923)) (node (lf 13355992209000575549482) (lf 6125012663782550487052) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 83573018345606) (lf 3375485) (lf 83573018345606) (lf 83573018345606)) (node (lf 4094124061) (lf 1080949679992520732) (lf 4094124061) (lf 4094124061)) (node (lf 12691792317210438565912) (lf 1103472078725873686) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1085498367919390896) (lf 7453232284685629177876) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88521223397517) (lf 1026915279751708683) (lf 88521223397517) (lf 88521223397517)) (node (lf 14564253893) (lf 9150666019036560490540) (lf 14564253893) (lf 14564253893)) (node (lf 15101321435) (lf 1103509465208782916) (lf 15101321435) (lf 15101321435)) (node (lf 16510730462) (lf 8191264180520473935898) (lf 16510730462) (lf 16510730462))))) (node (node (node (node (lf 548883) (lf 3260685) (lf 8781559994178788212768) (lf 548883)) (node (lf 53328528777233) (lf 125353386082358) (lf 53328528777233) (lf 53328528777233)) (node (lf 972891882010476680) (lf 1008922871206674486) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 123710025179297) (lf 5534653800828964536328) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1269899) (lf 3522871) (lf 1269899) (lf 1269899)) (node (lf 15637815461) (lf 1035953267949748324) (lf 15637815461) (lf 15637815461)) (node (lf 16040730831) (lf 1117024657037197370) (lf 16040730831) (lf 16040730831)) (node (lf 131407277777063) (lf 7674728314962298044424) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 1369155862660481040) (lf 8486457120597125791768) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1761367) (lf 134703328747588) (lf 1761367) (lf 1761367)) (node (lf 15906676941) (lf 6494019602851450667020) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972893705) (lf 981868287690473483) (lf 5972893705) (lf 5972893705)) (node (lf 14161633475) (lf 8486484144393913319452) (lf 14161633475) (lf 14161633475)) (node (lf 15101272217) (lf 1103500666699710496) (lf 15101272217) (lf 15101272217)) (node (lf 2023603) (lf 6272586621870053474326) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597603) (lf 3293463) (lf 7453367402570055188518) (lf 1597603)) (node (lf 1008894837687255184) (lf 126450682773515) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 120410416439491) (lf 1053962166686400566) (lf 120410416439491) (lf 120410416439491)) (node (lf 6913024035) (lf 8191020976244990836744) (lf 6913024035) (lf 6913024035))) (node (node (lf 112711552966797) (lf 3211591) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532266470469812234) (lf 1117021358502264843) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 132505178595533) (lf 8486466160781729382484) (lf 132505178595533) (lf 132505178595533)) (node (lf 1908841) (lf 8560262102494514708488) (lf 1908841) (lf 1908841))) (node (node (lf 5704458261) (lf 3441003) (lf 5704458261) (lf 5704458261)) (node (lf 3959840787) (lf 8855446045267516456984) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881943) (lf 1103496267042521096) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192090855) (lf 7674755338759085572108) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 972865490711117960) (lf 774704900767711243) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15369609413) (lf 1008900880973873196) (lf 15369609413) (lf 15369609413)) (node (lf 120410684874907) (lf 1103512761596231716) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130791) (lf 7453277321781414592534) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11074117765) (lf 3293473) (lf 8560081977201117233194) (lf 11074117765)) (node (lf 12013887651) (lf 963886877818667092) (lf 12013887651) (lf 12013887651)) (node (lf 1495237412451287052) (lf 1117021358502264886) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1603338648727339076) (lf 7453178234893030866952) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 81605370723245044590002182) (lf 3211601) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 33538393350157) (lf 774702702684110872) (lf 33538393350157) (lf 33538393350157)) (node (lf 5704933443) (lf 9150639019429028773972) (lf 5704933443) (lf 5704933443)) (node (lf 1908967) (lf 8781316788803793485836) (lf 1908967) (lf 1908967))) (node (node (lf 954846693886673028) (lf 3424627) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 991287) (lf 8412490002516081475612) (lf 991287) (lf 991287)) (node (lf 9076798001593970114710) (lf 936825696562053132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1657386792662138928) (lf 8781325800401094754324) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1286173) (lf 1116978478555529244) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 8265096202707324796972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8265136760400524181660) (lf 1103489672657010736) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1007707) (lf 7453223280784909303834) (lf 1007707) (lf 1007707)))) (node (node (node (lf 9739988966106397196292) (lf 3457325) (lf 8560199074089963962416) (lf 9739988966106397196292)) (node (lf 56628540137507) (lf 1117010364392734806) (lf 56628540137507) (lf 56628540137507)) (node (lf 8707854107422429315212) (lf 1008926169741606970) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 57731273482279) (lf 7305658325498614562824) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 5436088337) (lf 3359067) (lf 5436088337) (lf 5436088337)) (node (lf 1062944631225090188) (lf 1116976278525100056) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 46734814781461) (lf 9150621008329054142554) (lf 46734814781461) (lf 46734814781461)) (node (lf 131407411962059) (lf 7969687071156861091852) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1253401) (lf 3473789) (lf 1253401) (lf 1253401)) (node (lf 1450145) (lf 1026906483658801180) (lf 1450145) (lf 1450145)) (node (lf 123709622509781) (lf 1103492969447112726) (lf 123709622509781) (lf 123709622509781)) (node (lf 974947) (lf 7231916391796985692180) (lf 974947) (lf 974947))) (node (node (lf 121506840682637) (lf 1116987273641295883) (lf 121506840682637) (lf 121506840682637)) (node (lf 15638077639) (lf 119852807700534) (lf 15638077639) (lf 15638077639)) (node (lf 122610245099727) (lf 1103509465343000646) (lf 122610245099727) (lf 122610245099727)) (node (lf 3252619) (lf 8781623041275036631066) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 7453232293481722200100) (lf 1138821)) (node (lf 10625756950164884619280) (lf 128651921014838) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1044953874766004360) (lf 1080980466318344246) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1013431976714764496) (lf 7453115184498247565320) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 24740957921293) (lf 3359035) (lf 24740957921293) (lf 24740957921293)) (node (lf 127555161342116) (lf 1080989264223535204) (lf 127555161342116) (lf 127555161342116)) (node (lf 14966972615) (lf 8265105227498765598796) (lf 14966972615) (lf 14966972615)) (node (lf 131407143526567) (lf 7969885227341442498568) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14161191059) (lf 3457381) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 8265105198911463276568) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 1103458883646619656) (lf 52232775720983) (lf 52232775720983)) (node (lf 1957999) (lf 7674611223571009454092) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929289) (lf 1035911484024225799) (lf 88520954929289) (lf 88520954929289)) (node (lf 46734412128323) (lf 8486529180390187106332) (lf 46734412128323) (lf 46734412128323)) (node (lf 52232909840411) (lf 1103473179177041956) (lf 52232909840411) (lf 52232909840411)) (node (lf 1108019663920054450) (lf 8559982887014198624278) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1409359877) (lf 3277083) (lf 8781541983078813581350) (lf 1409359877)) (node (lf 2886000675) (lf 136348502523962) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 1035951066443415606) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15369789635) (lf 6124994647185017716744) (lf 15369789635) (lf 15369789635))) (node (node (lf 7527046286980976582794) (lf 3342663) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 128654404575370) (lf 1117024658312331376) (lf 128654404575370) (lf 128654404575370)) (node (lf 16174948557) (lf 8634058127770183745620) (lf 16174948557) (lf 16174948557)) (node (lf 66528037642341) (lf 5903624713299868942348) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5704425477) (lf 3162479) (lf 5704425477) (lf 5704425477)) (node (lf 417813) (lf 8855464059666025971736) (lf 417813) (lf 417813)) (node (lf 122609976631495) (lf 1103512759717183496) (lf 122609976631495) (lf 122609976631495)) (node (lf 16175194319) (lf 8781559983183671934988) (lf 16175194319) (lf 16175194319))) (node (node (lf 32437539397651) (lf 85771235541020) (lf 32437539397651) (lf 32437539397651)) (node (lf 15369543813) (lf 1080958476085542956) (lf 15369543813) (lf 15369543813)) (node (lf 990912328639266970) (lf 909818392448942118) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16577781975) (lf 7674737329858134196246) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 7674755355251759988778) (lf 13221798021)) (node (lf 6778363941) (lf 1026937269984591883) (lf 6778363941) (lf 6778363941)) (node (lf 130305886871749) (lf 1026932871938015290) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474425509) (lf 6051252706886319079432) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1695883) (lf 3375445) (lf 1695883) (lf 1695883)) (node (lf 11068316686594672459788) (lf 8633850929201975492632) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107586627) (lf 8634085150467459645526) (lf 6107586627) (lf 6107586627)) (node (lf 1908965) (lf 6272568601973985820684) (lf 1908965) (lf 1908965))) (node (node (lf 30238650343447) (lf 3252619) (lf 30238650343447) (lf 30238650343447)) (node (lf 33539064422427) (lf 85765799723036) (lf 33539064422427) (lf 33539064422427)) (node (lf 48934106603545) (lf 1044912087619141644) (lf 48934106603545) (lf 48934106603545)) (node (lf 132507192074449) (lf 7969687075554907602964) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 33537051025421) (lf 94561892663307) (lf 33537051025421) (lf 33537051025421)) (node (lf 13893165251) (lf 8265105209906579554348) (lf 13893165251) (lf 13893165251)) (node (lf 53332690001951) (lf 1103496269726875696) (lf 53332690001951) (lf 53332690001951)) (node (lf 2007277) (lf 7453250302382673575962) (lf 2007277) (lf 2007277)))) (node (node (node (lf 10268778629) (lf 3178801) (lf 7674755370644922777670) (lf 10268778629)) (node (lf 10847144912192639614982) (lf 1026940568519524363) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465223) (lf 1117012562409111610) (lf 5436465223) (lf 5436465223)) (node (lf 65427989127207) (lf 8560036922513145774088) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 11879456909) (lf 3490139) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 981868287690752024) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 9150612004428334268512) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1071986469458690250) (lf 7305631306099873546252) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 2214797335) (lf 9328574471) (lf 2214797335) (lf 2214797335)) (node (lf 5033730115) (lf 9150503880653881835548) (lf 5033730115) (lf 5033730115)) (node (lf 15101272279) (lf 1103472078994309146) (lf 15101272279) (lf 15101272279)) (node (lf 1007699) (lf 7453367392674450538516) (lf 1007699) (lf 1007699))) (node (node (lf 990879889489084556) (lf 9328607286) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15637995657) (lf 128649974464566) (lf 15637995657) (lf 15637995657)) (node (lf 1008928926708973774) (lf 1103500669920936016) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326211) (lf 7674593220167616217120) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 7674728328156437577760) (lf 286725)) (node (lf 6375612447) (lf 117656804573238) (lf 6375612447) (lf 6375612447)) (node (lf 14564237449) (lf 1008918473160097846) (lf 14564237449) (lf 14564237449)) (node (lf 53332287299617) (lf 1103509466550960216) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1253513) (lf 3375413) (lf 8191291228506517274698) (lf 1253513)) (node (lf 11879637157) (lf 1117012562409111563) (lf 11879637157) (lf 11879637157)) (node (lf 7449731147) (lf 1080989262411497530) (lf 7449731147) (lf 7449731147)) (node (lf 61029808136231) (lf 7674611221371986198536) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879587985) (lf 3318163) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 8486421091800106762264) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 9150639028225121796196) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175177963) (lf 6272631652368769122316) (lf 16175177963) (lf 16175177963))) (node (node (lf 18143619751945) (lf 83571943850008) (lf 18143619751945) (lf 18143619751945)) (node (lf 13356277955) (lf 8634031075386093895708) (lf 13356277955) (lf 13356277955)) (node (lf 136903762043033) (lf 1103472079396962336) (lf 136903762043033) (lf 136903762043033)) (node (lf 13651140118577370775602) (lf 7969885233938512265236) (lf 13651140118577370775602) (lf 13651140118577370775602)))) (node (node (node (lf 1335431) (lf 3178773) (lf 7453367401470543560740) (lf 1335431)) (node (lf 10805813393) (lf 131950724382774) (lf 10805813393) (lf 10805813393)) (node (lf 58829979607107) (lf 1035945568885194806) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859683) (lf 5903624711100845686792) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017446539126980612) (lf 3522875) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 1053968765970890854) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 9150611993433217990732) (lf 62128917192783) (lf 62128917192783)) (node (lf 135805189808295) (lf 7969903241739952013320) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161240211) (lf 3457383) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 9150548914451132366872) (lf 16174686353) (lf 16174686353)) (node (lf 65426780905495) (lf 1103472077786349576) (lf 65426780905495) (lf 65426780905495)) (node (lf 61030076833871) (lf 7453277316283856453644) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 119307280490633) (lf 1080947480969019399) (lf 119307280490633) (lf 119307280490633)) (node (lf 13758931139) (lf 9150638988642703196188) (lf 13758931139) (lf 13758931139)) (node (lf 12765696388194831515674) (lf 1103492970386636836) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8121147495) (lf 7674566193072293806102) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 4630618117) (lf 3490077) (lf 8781559997477323096102) (lf 4630618117)) (node (lf 11208532131) (lf 1026932871938015243) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1053967664244621366) (lf 1679437) (lf 1679437)) (node (lf 15772442819) (lf 7969669054559328321544) (lf 15772442819) (lf 15772442819))) (node (node (lf 647185) (lf 3375437) (lf 647185) (lf 647185)) (node (lf 33538393350187) (lf 8264843990133075312664) (lf 33538393350187) (lf 33538393350187)) (node (lf 16175079633) (lf 8855446078252865290324) (lf 16175079633) (lf 16175079633)) (node (lf 132506789404901) (lf 7231790286609372577804) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 86321931657349) (lf 3375473) (lf 86321931657349) (lf 86321931657349)) (node (lf 1387141673934684180) (lf 9150638986443679940632) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 135804653068439) (lf 1103472078054785036) (lf 135804653068439) (lf 135804653068439)) (node (lf 1080995317913796814) (lf 5903633724897170210836) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 85232590957989897410068490) (lf 1008892087766876188) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670172895966150788) (lf 1026915279751823404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832853149) (lf 999890384996515878) (lf 14832853149) (lf 14832853149)) (node (lf 1693419988264484952) (lf 8560226081394077073430) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 581639) (lf 3326247) (lf 8191327239711350259754) (lf 581639)) (node (lf 125905692565667) (lf 1117009264881107028) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301325) (lf 1026937269984591930) (lf 121510062301325) (lf 121510062301325)) (node (lf 9003074085041039229124) (lf 8560009900915381501960) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 2214731789) (lf 3539285) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125901) (lf 963853888912801816) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698602707) (lf 9150621006130030886998) (lf 14698602707) (lf 14698602707)) (node (lf 61030076604459) (lf 8559964867118130970636) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 84023517546404981246148614) (lf 3506553) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178115550791936065562) (lf 1026906483658768412) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287332377) (lf 972858891627593748) (lf 53332287332377) (lf 53332287332377)) (node (lf 132507057660081) (lf 7674584206371291693076) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10478020865789331144716) (lf 963864884028997643) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127008023044291) (lf 9150611975841031946284) (lf 127008023044291) (lf 127008023044291)) (node (lf 12913148743045081579550) (lf 1103512762401538096) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 2023663) (lf 7969885237237047148570) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 286731) (lf 3326217) (lf 7969903254934091546656) (lf 286731)) (node (lf 10551960966121102983190) (lf 123154362794038) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 15638077577) (lf 1080976068271767606) (lf 15638077577) (lf 15638077577)) (node (lf 12986944728738332016672) (lf 1103512765488545886) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 352267) (lf 3506485) (lf 8560262138778398425162) (lf 352267)) (node (lf 15637815463) (lf 1117015861950873696) (lf 15637815463) (lf 15637815463)) (node (lf 14027448523) (lf 1117019159478976570) (lf 14027448523) (lf 14027448523)) (node (lf 108203214782563297027211302) (lf 7674638242969750470664) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 7896161310237346398232) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9002984002601856041108) (lf 9150666053121420951658) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175177957) (lf 6272640659568023879692) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214797321) (lf 954846689523597323) (lf 2214797321) (lf 2214797321)) (node (lf 13624729795) (lf 8486466129995403804700) (lf 13624729795) (lf 13624729795)) (node (lf 16711885013) (lf 1103490771094913056) (lf 16711885013) (lf 16711885013)) (node (lf 2007219) (lf 8560199058696801173524) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597579) (lf 3211543) (lf 8560262117887677497380) (lf 1597579)) (node (lf 123705863905425) (lf 119852807700491) (lf 123705863905425) (lf 123705863905425)) (node (lf 120410416455883) (lf 1008926169741606966) (lf 120410416455883) (lf 120410416455883)) (node (lf 6778806307) (lf 7453151213295266594824) (lf 6778806307) (lf 6778806307))) (node (node (lf 112711552868493) (lf 3178821) (lf 112711552868493) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 1080992560946429963) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716473473078771728) (lf 8043744303011894837332) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9076843046387410583718) (lf 8560226073697495678984) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5704425491) (lf 3342697) (lf 5704425491) (lf 5704425491)) (node (lf 483379) (lf 8412724187497681911832) (lf 483379) (lf 483379)) (node (lf 103367511405016791359471638) (lf 1103489669972656136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13503521126143666798638) (lf 7674728317161321299980) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 972865490711134356) (lf 1116976279532273688) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 125907840311491) (lf 954857684640120876) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245066955) (lf 1103500666968145956) (lf 122610245066955) (lf 122610245066955)) (node (lf 7986798647) (lf 7453232285785140805654) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 10000343173) (lf 3211553) (lf 8781650069469870669862) (lf 10000343173)) (node (lf 11476983971) (lf 1117004865827602443) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 1080990361923141686) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731139264581) (lf 6125012661583527231496) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 385055) (lf 3490125) (lf 385055) (lf 385055)) (node (lf 33538124898317) (lf 8855139800492854706200) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 9150611997831264501844) (lf 1728595) (lf 1728595)) (node (lf 16175145191) (lf 7969660049559096819724) (lf 16175145191) (lf 16175145191))) (node (node (lf 702645114753925252) (lf 3482023) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7986405399) (lf 7527046286976412385308) (lf 7986405399) (lf 7986405399)) (node (lf 9076798002144061571222) (lf 882782501033508876) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129856716849) (lf 7674521155976508391444) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119857237680266) (lf 1053928084040663068) (lf 119857237680266) (lf 119857237680266)) (node (lf 56630687883331) (lf 1116987273641410604) (lf 56630687883331) (lf 56630687883331)) (node (lf 14832804045) (lf 1103496269324222506) (lf 14832804045) (lf 14832804045)) (node (lf 1121531563521933528) (lf 7453205266386399789082) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1630343) (lf 3309867) (lf 7674755358550294872112) (lf 1630343)) (node (lf 125905692565637) (lf 1035945571368353878) (lf 125905692565637) (lf 125905692565637)) (node (lf 8117504253868195217548) (lf 1008923970718318650) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9003074085041038983332) (lf 8781388844198808289288) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3288473609) (lf 3490135) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 1035911484024471576) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 9150593986731289870426) (lf 14698569875) (lf 14698569875)) (node (lf 13355992209000575352874) (lf 6272586616372495335436) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 963853893275631750) (lf 3391869) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499757) (lf 1116978477548355612) (lf 499757) (lf 499757)) (node (lf 12691900403601495457816) (lf 1103473178237517846) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 1085498367650955440) (lf 7231889370199221420052) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 86322065875085) (lf 1053936877918584843) (lf 86322065875085) (lf 86322065875085)) (node (lf 15637995717) (lf 112155286782006) (lf 15637995717) (lf 15637995717)) (node (lf 123710025162959) (lf 1103496271203270726) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162371) (lf 8560199061995336056858) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548899) (lf 3293453) (lf 8560226086891635212320) (lf 548899)) (node (lf 10625473221738958618640) (lf 125353654517814) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1044949476048404616) (lf 1026937269984591926) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 123710025113761) (lf 6272523563778688778248) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1400971) (lf 3227961) (lf 1400971) (lf 1400971)) (node (lf 15637717129) (lf 1053967664244621323) (lf 15637717129) (lf 15637717129)) (node (lf 13893198023) (lf 7896161338824648720460) (lf 13893198023) (lf 13893198023)) (node (lf 135805324288199) (lf 8781532959386884407304) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10134659219) (lf 3375461) (lf 10134659219) (lf 10134659219)) (node (lf 1450157) (lf 8634031073187070640152) (lf 1450157) (lf 1450157)) (node (lf 52232775721043) (lf 134704134053968) (lf 52232775721043) (lf 52232775721043)) (node (lf 15906676909) (lf 7231889365801174908940) (lf 15906676909) (lf 15906676909))) (node (node (lf 88520954929301) (lf 1008889885857349643) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235375299) (lf 8634058096983858167836) (lf 15235375299) (lf 15235375299)) (node (lf 16711884953) (lf 1103503965234642976) (lf 16711884953) (lf 16711884953)) (node (lf 1859795) (lf 7305604289999667413014) (lf 1859795) (lf 1859795)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 7674728331454972461094) (lf 7158066364012550996100)) (node (lf 1335331) (lf 128649974464523) (lf 1335331) (lf 1335331)) (node (lf 129206509461699) (lf 1080983764853276726) (lf 129206509461699) (lf 129206509461699)) (node (lf 7181459491) (lf 5682272789415183171592) (lf 7181459491) (lf 7181459491))) (node (node (lf 6346382602072256233604) (lf 3227975) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884532267569981440010) (lf 1117021359777448042) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101206735) (lf 8634040113371674230868) (lf 15101206735) (lf 15101206735)) (node (lf 62129454243941) (lf 8781695088973470040072) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1946329093) (lf 3457387) (lf 1946329093) (lf 1946329093)) (node (lf 12013813906) (lf 9150593950447406153752) (lf 12013813906) (lf 12013813906)) (node (lf 135804250415303) (lf 1103500665089097736) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175194347) (lf 7969903243938975268876) (lf 16175194347) (lf 16175194347))) (node (node (lf 1269787) (lf 774704907143184412) (lf 1269787) (lf 1269787)) (node (lf 13758931077) (lf 1026915279751790636) (lf 13758931077) (lf 13758931077)) (node (lf 999920078253867210) (lf 1103478676869480486) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 16712130775) (lf 7453367393773962166294) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 13221601413) (lf 3326241) (lf 7453367404769078444074) (lf 13221601413)) (node (lf 15235113123) (lf 981901273039798283) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920055308) (lf 1117024657037197366) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1603338648727339044) (lf 7674539163777948139528) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1187979) (lf 3244369) (lf 1187979) (lf 1187979)) (node (lf 11068316686594672508964) (lf 7822194189957278826520) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6107619411) (lf 9150666041026793046100) (lf 6107619411) (lf 6107619411)) (node (lf 16175145189) (lf 5682272791614206427148) (lf 16175145189) (lf 16175145189))) (node (node (lf 954848892909928580) (lf 3473779) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120623129) (lf 8486276978811053899804) (lf 8120623129) (lf 8120623129)) (node (lf 1777753) (lf 972854493581082636) (lf 1777753) (lf 1777753)) (node (lf 1657386792661942320) (lf 5903651739295679725588) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 18143888236565) (lf 1116978477548142603) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027736550504384708614) (lf 8412670155297269645356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1826911) (lf 1103490772168654896) (lf 1826911) (lf 1826911)) (node (lf 1007675) (lf 8191093043734633545754) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1188959098322862084) (lf 3506477) (lf 8781560002974881234992) (lf 1188959098322862084)) (node (lf 56628540203047) (lf 1117010363385823243) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898083468) (lf 1026940568519524410) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 65428391796839) (lf 7453232278088559411208) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 5436219409) (lf 3391835) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693858444) (lf 918817891968040984) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 8855491117547673960538) (lf 48933972254741) (lf 48933972254741)) (node (lf 131407411962027) (lf 6125039685380314759180) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 18143619768341) (lf 3506557) (lf 18143619768341) (lf 18143619768341)) (node (lf 1441952) (lf 1053928081825677340) (lf 1441952) (lf 1441952)) (node (lf 14564384981) (lf 1103503964563554326) (lf 14564384981) (lf 14564384981)) (node (lf 974931) (lf 7453277320681902964756) (lf 974931) (lf 974931))) (node (node (lf 121506572181645) (lf 1116987274916986924) (lf 121506572181645) (lf 121506572181645)) (node (lf 14027382921) (lf 123151745237046) (lf 14027382921) (lf 14027382921)) (node (lf 14967070935) (lf 1103496271471706186) (lf 14967070935) (lf 14967070935)) (node (lf 3260675) (lf 7453223284083444187168) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 7453250307880231714852) (lf 1204357)) (node (lf 10625756950164750401552) (lf 128652189450294) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1663051) (lf 1117009263874179126) (lf 1663051) (lf 1663051)) (node (lf 1013431976714764448) (lf 7674476113383164837896) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 24740957888517) (lf 3391803) (lf 24740957888517) (lf 24740957888517)) (node (lf 1044931881714614408) (lf 1117018059967332359) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16040714439) (lf 9150548943038434689100) (lf 16040714439) (lf 16040714439)) (node (lf 127008828350631) (lf 8191246156226359771144) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10403111059) (lf 3506533) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 8412679151501408124952) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 630578722877046792) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856929895) (lf 7969759128750899150860) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 119307817394327) (lf 1035911486507892760) (lf 119307817394327) (lf 119307817394327)) (node (lf 55531042021443) (lf 8855464061865049227292) (lf 55531042021443) (lf 55531042021443)) (node (lf 50033349713947) (lf 1103475378200330276) (lf 50033349713947) (lf 50033349713947)) (node (lf 2040053) (lf 8781343815899115896854) (lf 2040053) (lf 2040053)))) (node (node (node (lf 2483101701) (lf 3375389) (lf 7674755353052736733222) (lf 2483101701)) (node (lf 3422871587) (lf 136347495383051) (lf 3422871587) (lf 3422871587)) (node (lf 8634004080183119200394) (lf 1053965465221333046) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15369789603) (lf 7231799291609604079624) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046286980775231620) (lf 3162443) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1053936882281627786) (lf 6346382606463792283672) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027432081) (lf 9150566961834990714964) (lf 14027432081) (lf 14027432081)) (node (lf 1621357445551800420) (lf 6051198665889813790732) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 83418980732527781374738436) (lf 3244399) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 499749) (lf 9150611964845915668504) (lf 499749) (lf 499749)) (node (lf 122609976631447) (lf 1071931486360158216) (lf 122609976631447) (lf 122609976631447)) (node (lf 16040943847) (lf 7969930265536739541004) (lf 16040943847) (lf 16040943847))) (node (node (lf 50031738724379) (lf 954848888546885643) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377247941) (lf 1116987273641377836) (lf 125908377247941) (lf 125908377247941)) (node (lf 999919527894007962) (lf 1103496269055787046) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2039929) (lf 7674755344256643710998) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 7969903260431649685546) (lf 7231862348606289805445)) (node (lf 6778298373) (lf 1053958868151468043) (lf 6778298373) (lf 6778298373)) (node (lf 112713566560397) (lf 1053954470104891450) (lf 112713566560397) (lf 112713566560397)) (node (lf 125909316706469) (lf 6125039683181291503624) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695879) (lf 3391829) (lf 1695879) (lf 1695879)) (node (lf 97318390292645) (lf 9150359763266782461976) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 8855446079352376918102) (lf 14430150867) (lf 14430150867)) (node (lf 16712081641) (lf 7231799293808627335180) (lf 16712081641) (lf 16712081641))) (node (node (lf 47830836387863) (lf 3408249) (lf 47830836387863) (lf 47830836387863)) (node (lf 32439015923739) (lf 918820090991263772) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769431) (lf 1103466581033435156) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507192074417) (lf 7453205263087864905748) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18143888187405) (lf 918828887084204043) (lf 18143888187405) (lf 18143888187405)) (node (lf 14430036163) (lf 9150548925446248644652) (lf 14430036163) (lf 14430036163)) (node (lf 52232909938767) (lf 1103500667773452336) (lf 52232909938767) (lf 52232909938767)) (node (lf 2007261) (lf 7969759136447480545306) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1122437) (lf 3211569) (lf 7969903275824812474438) (lf 1122437)) (node (lf 10847144912193109417990) (lf 1053962166686400523) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6376005711) (lf 1026943867054456890) (lf 6376005711) (lf 6376005711)) (node (lf 57731273252903) (lf 8781397851398063046664) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14026940557) (lf 3539291) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 1008889885857628184) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522401300) (lf 9150621011627589025888) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1071986469458690218) (lf 7453205258689818394636) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 48930482233367) (lf 702645106632753163) (lf 48930482233367) (lf 48930482233367)) (node (lf 6644342851) (lf 7896161312436369653788) (lf 6644342851) (lf 6644342851)) (node (lf 136904298930391) (lf 1103478676064174106) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007667) (lf 7674728321559367811092) (lf 1007667) (lf 1007667))) (node (node (lf 990878240020267148) (lf 112159246352438) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14564335813) (lf 131948912001078) (lf 14564335813) (lf 14564335813)) (node (lf 1843297) (lf 1103503968455868496) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 7453250305681208459296) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p43798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45fc06a520d85fe451a905c10b230123064b588c0a303025c07044418132110245bc06101aa206c4b4880500ee001c8a443218642038240fc0d52302059203ac0d51036207c4b4895d100a22dc03a800907a5480e06a881b103e25a44ae8805116e480c1e9444581321112904c06d01c146c603d91b10439481e2ff84aaa40b0184901c00900ed480625f80e0a3ff00ec05351fda35e21b28fdc0ef09061fd2873c31321ce451a8c7c47b00c2463a8fcc06107a947de24491e0a3eb035440d896911a612b28f9c4c501c147c6030800900e9209641280d490c7218c43651ef80c205ec0b251ed8dce10b28f5c605218947a68d788d68feb01843fa51e7858a0c2a8f2c81b01a92026404895d11020c4a8f1c06100f5450e06a91430625478606a881b12d2201403b45218a4242ca8a4d14904f5477e0c09156a3bb439c189495392e2254c3c351db91a612aa8ebc06123ad47668d78880a283450403d51d7807e01ca8eac17b01da0bec8ab51d380c201d28e8c061008201d28c4c605095d455e0309189120e219413c8013000e455a8c4c061101a20d48c4517fa2fe09fa8adc60501aa456c10e5169803203548b487f290df241c437516b812e45aa8e7c06b0a6a05ba45ec8a91179473623e91bc903b207406a50c581aa12bc862881aa39746c410b51c9a35e204a8e3c4d70bb2168a157c08f055d227e4b8889ea38b20c4428481991b622a440c51a190de241c40b4b87812603f417491a0959b2b340988135170d2b3658b813b1599470e48387f8a3831f6c4af897112dd46fe2aa819f0a95200640088e491ef25c447b496192c625828dec82301a9237e4b888dea3770d6457851b981f644f28dbc49501c145ee07c917aa36b0ac406a916910d521a64b48868a367257443051b190a246be4ae8808a34f01948d351ad82f6085a8d5c06301aa46040b4489d92f622723f8c2b110d21fc48b751a990d6461418751a7807a01ca408c96b102142ce3c387db216625428d2c657229f1e1c8a78916a3471b843b551a180aa02da8cfc3fd053946460478065047a4644158885f233b25ac435517fa2fe21828cdc22b06ed46660329190a2f7024c02680b68ff7217443287f10ff6201445d917aa32f207c06a47f581aa206c40f87f10fea201445b917ba2f601da8cac95d116d464e43289071175464611e827aa31f0e041ea518d870214941ed518b80c600ec072818122ed4626039800502c50c4618880d4a30f028c1858811230b25ac43f51838132123c070517da2fa0352418c95d10614606418917f92ba207a8bec82121c2058a188c8230622220e3fd8882a2f700241ea513d812607c489e482d92d220b28bcc063007e03b40bd917780e6450606a9141100920f64a0883ca2eb075410b517385860c2a8a9d15310b945c61048162a2df21f4185516d92d2217241dc96b107545ae12482c0916725a4459516992d620728b3c6dd0825459604782f922c703cc8ae5161842e21744b4884ca2bf038423c915d842e03548add1411099073e04a81cea2b3045c0b648638fea202403d483390662504431515782c601cc8aac82d22a725a44025151909e20a64b58828a29f25ec4a842bd812e0af286bc09921ad45363fd8864926725c4499514b81ea085a8a4c86501aa1fec41141d3812a074a8a3c23d04f1074e08f81d2a28b0c2c06a914390fa45064b4881aa27f0a541bb513d80a602da4a6c7550fff1ffc4a6513b894611b244ac09503a5200e3d183b30b9e142a3e6c803112915e63d185790f9944e612882530f3944162e99104a26f1ecc89ac79f0dc61f2a899c22d22630c8c1bb48019002259a897c21106ed44b6109860aa25702b423b5129873611da893c1bf03c522264b88888a24b1f6c306896f12e2243286cc7a309be15ec2e881490a19222e3ed90d91115448e3db858322431e7c3e6495592aa1e1a88fc4c50ed9447642188e192c6238288dc10906ed446647e89151149445e46e88f592f623d288ac22b0c49444e3c388f912c62552888c529221f2374474c97b11d14436883879ca217258c445510986520382883c0310066192a882c227015a07f2881c7b10ac2058429651018f1642ea87fc5cf0e2a0efc23648af8746006445789690fdd43f638590fb8b8a10cc23650f992c2258c48750f78f42199c3f0850aa1eb151429e8128a1e7172c11a50f18236053a2a9c38f0aa543be04c8497071e1112876c19721d7045c0a750e9800e000417d827b061e439e42e896910f9439606d8234a1c722e4870c94110651a5e34886970f39437e06e80df006d437632d90db8fb6246c86cc96312e50936125824d0f39435e24c8444a1ab1da4869c4a101c143462e58472a19f124c2fe490192d22402866c5cb08ed1f462c987d0a1971c643f150c98f3e1f42863c79f0f661f32862c96911a5154e04c8497087915362a987930a99430e30d87e2a18302641c48459091e10f285fc719217b1e3485dc5d30fc542e63ea8425216f168485ac7db11ea42ce4bd896ca163093c15d50af8faa109437750ad92be24664b88918a1570b5c854c7db10ea253c4ba50a78f1a429638c90a38b961f8a850c7d5084a169a84fc6a5212d427625b84c901c1073609381cca137426c663855b19bd426e2af85651971426627184e5006d425e1278284a12b1f542ec84d70b41) (q (ReplayFast.packedGroup 6 0x206c0fa8343203a49ac7d7817901aa03dc81f840d081e088c82290410f8a3db420190350a2613dc8648b1aa4d7013491a803124cf499c934c2ed0fc5499e07d80bb248e09c240dcdbb009a03ec8bd90a501720b0c0ce87191f5e206c07b903f24cb119c3f1526390b621b2930c95b12261822917c2fb243b03a402282d3229147fe467895aa3130fdc82e91890ea23dc4189811710fa05bc48a8545228e41828b7c0e905f608e4169827922da45ba8f2d1e5056147ee8d9920ca3df014c8f751f981de372c91c91d31ee200e48f7c1f1214947b60ba91e2a19f09fc867835aa3cb21b48d98278a3ab0b0c22380baa3630bec06380f720ba100c20783f720ae418c8c9d05b06f619fc13f9191a3260f528c4c7510626220443e8897122a462423e905f07f6416a8c6cf7123170d0c80f5189831a461e3e2835aa2ff46bc03b407b80c201ea8bcc06123611fc617c87f0a293022c8c350f380ca4522873c06522fd25ee04891fa92f30bec87347fb80ce1fea4bbc20522f125d6045918a92e703c4255497188fe46224b7c09123d925b6242918c92d7174c8794969840a48ba4b1c06f2439257610291ee92b308148ea495588fa47e24a7c08b23fd251617f91908fa31e7c3e8407780c201da03cc06100f11bbe3e986ee8de31f4c37846ed8fa61bb2375c7d30dd516963ea85a48b431f542d041c3811a070a13cc06504f1029e04580a6856b023c15a42b1811e0ac20e2c08d0389071e04681c687af019c1eb43d580ce0f52051c08b014510ae048842a87a7019c1e943db80ce0f6a1ecc06707b109f6032827c85030194140427b80ca09ea13fc06504fd05a6031816882cb018c0b2416780c6059a0b1c06302c510a60488428814b022c05249438952114215bc08f056d10b6048842c86c31f5c1b045a78faa169a2d1c7d50b450d9e3eb836686cb1f5c1b243638fae0d8a159c08f05651f263cf87c89283258c4aa492592c62492476c96311d9224e4b188929237258c48d493d92e22562464c971119121064b888409257257449548f192ba23c244bc95d112d216e4ae885a90572574415491592d247923f7c9690fdd22fe4b4893c915725a445f48a79156229a448c8ab112121e64558878909322ac424420f922a083a489c915122523f648a88fc91df245447748e5922a2392467c915119d211e48a8846870b253c1c24937929e24da493c94f124d23364a788cc923b253c48e47fd92f61ff2498c97b1261248e4bd8922915322a44a2492f915224ba484c8a91211236e45488da920f241c4a1492d920e24b244dc907113524164a0890491e72504479489992822262429c94110a51fce4b587f2916325ac458485992d621623edc9790fb5256e4bb87da92b325bc3ed495792da1f6a4a8c9750fb522b64b987da8f0f256c3c3487b92b21e1a425c9570f0d1ff64a88786870b22b41c2430590f60c12107c84b041d00663fe80188ff31fe400c47f78fee00623f9c7f300311fbe3f78018a4bf03b4039c06100e54836032920ca2e304540319170a47f080c91f51c78faa471a2bcc7b70af143c602c90f0887b026421e40bf812602fa05dc093017519a63d08668a13f01b484f443f813210fa221c09908850a1603682848583025c16042bb812e0aea858c09721610afe04b82be8a1b1e8c286416d80d605b20b8c06b02e105ce03581728173024c05c40b7812602da05ec093017905be035816e8ccf1e84333466f8f4219ba335c7a10cd519b63d0866c8a271e8c289450f8f46143a285c7a30a1514463d185108f971e7c3e547cf8f3e1f3a0e6c0950399072e04a81ca83a302540e8509780da425a92ec04d03e2068c85240d581aa3f6292ac4690fc5206e07c80930412018c81982f9011e495c8a240d581f201a4049820900c640cc81882f9011e4954162901d052e411492b80d5103625a443e925b862649663a68751208e46dc81f525780d2494a92ac06905f2023c1048063228a494e23c80e0a4a30be404787f0a34f080c8d3524f809a053a926c1d5249704fc924c4d52165491e38a87e2a39708f417d87f080e7472c03952458586490e13886dd0545490671781db1c394566035819722b148fe046811303ae070a8d8c607236148f63238036a34f03bc0c381d72396469a43ac94f10e948ee077886380c2218a91cc0ef234d48de31d8702a14b03ec04980b9016e429411a523580d606740b6514788fe12248a351858e320bc23e4c5830f9121ae82d83f120ad1f263db87c890cb21940ec81d71d95219677f81db1ebd217616487f09047461443543cb81d2019411c82d3008a09e4432885d120e25a441187f9102e20d443e80d50032029c0b4830f079612948a3d05b07ee417289ec71908d9433e18986bb052e418a430c23d011e019407c914710ca2184483895d106a21b40b182b102220b0c89e8f5a8c2f185c867407b81de01ea1f4c06f07d1477e07791dea46708248abc34b22ad231645488c4a46312f4236483992d220e28e1c01923862192917c11102ee058a916c033078d48ae04a921aa4530cbc1b490b2a44f00d41e3522587ca1542911c49d0d65208641080d4a4431d44256521f8b2a189290ec10b0922038290dc10b2433124c0705217898e189290ac06122ed484e3a784aca42322cc40250e780c2439a907c74f062547b61c091eca2ff) (ReplayFast.packedGroup 6 0x4afc20188671e5a0fdc45e8f330cfe0dec1ea41a987a203dc06380e300160be404981a91cc6403403482ed128a4664184886711521cb48db901485db103c809867f07ee40220d4c00b035225ac9388e43168a03dc75280e30446015469980b701720bb49324b4580aa34cc85281f50fc60bb4952496b92d638bc8ac928c92d70d0c735482789220fa20d4c0f701c6002c02681a903e2068c05c8235249e12ec08b92828353013407b80e3001625ac16182c5061245ec05d81d503ea369c7c78113168a06740d4928324e2209c7e04b45a4e22d126d3c2c322f607d46d39255205525ae034809301ee038c005823d05f20ac48ce887f248225ac0ce9283081e4ab418652c185da4ade23480ba92d708f417c82b1233a21fc4b5830ca50749c47df496b852e01a404980f701c64ab40b8896b03ea4a0c04980e10926125495ac7bb0fd925ae02680b9046a25ac25d92839bee49aa920c0f7102f0a742078f8b068640aa30dc70d05e10f46005823d05f24a0c1e88eff1cc60b24158886f102e4ad477f8865256e3d7a1e8c23d00ca0be4047861b1c3a0b244a282b10ce221b44378831102e49048ac8e43041204540b291bd0a2a0f4423c8e9907d20de41c387f9008e3a4a920ce1d24824adc717461b80d2040430d81a325760a5c96082c92587456496245718f8a15c2960c23d235245649568985048a269230dc2f925764b0c9608297251e0b249628f3b0c36477495f52c7898e1dc295fc10100d24afa30dc1010e92186c3a8874d1e6a3cf424a81ff12d61332961c19d258a0b2496152c5a4e23b8a961c23d05f20ac4437881724e23d34771804303b6028a960c10100d208f417c808f046a0a5c3f882c91e7649c4771861b062622048d992bfa33219ec33f92351e7a3ccc01592bd893e038230dcecb020201a43a88f35081a100c30d84b71e6e144c79680e109ee264295dc23d2573023c92d87f105923c2295bc04301454ab6938929da53a3f0a941c00b25064ab473192b5a55e49c4959d26f1f494ac607c8053230a02e2957c199254d4ab611e808f255746e416187f0a51b49c47215283801608f494692831cc54aa625e8770a3530be48d482b0a54f49c47d25283809a03e404792830fe14a36005928d1c5e0d0c73592711c864a3c16192a580aa03ec05b81f5017634cc11187e30e2a4a8e94c816ca5231c2c3f1528da5220b0c8bd82232519209e11e8065011e11947db804909ee04fc41387ef06f60fdc7dd52a1a1b6196294ec7510e9a3efc8db8fc4a51b002c162804d01f60b0c05d917b03ea3e3c9469271253e49b694e8b4581f649b414b804d017645ec94d910109461c0c3b88b44a53b0b0c94e529f852e45ec0fa8dfb24d63f0a94ec75125370a5c07d804d22f607d405d9295252e48d494cc03104e14a5e1da87152202199a94acd7524aa3efa946c29d251a1044204840f205a144c23684f70e162c5a7c7cf651f1e06747a692718696483441991709f1f359403480fb01260a5c7c792710ea23e2c949c4b101c14a46005928f847a4942946c2970812409a945cfc1080e3eda944cf8f0ea219fc7c583f71f0547f6294834f91de21ea06ac8f50b41002e0058ffb01e6035473b834f00c203cc10182f9011e063c92d901d00aa47f4161928903aa02dc07f903f23c62014405880d122a214c441821d094e0c4a944c18f01e64a1e10b8851250b46bc8f151fd85f2023c18587f11102001c8d0d1af23a5459610181d7007a497a3e6c7cd0f0d36f623280ba8a3308ec01f82b123fa474a06ac00b1ff603cc06a834f9e26076416482f9011e452400387f0856711f448a42458e1a0bca121c0450476028c8d082b081ab3fec1018dbd012603e406a8175250a04ac0d3819920823ebc12182c322f607548b24243822a03cc92d820305f2023c18587f1110221fc1218245106246740b1816505660d3c28c835d0ffa221c1a352859ff6013407c80f304060be47b681d7042e2154441830b25070b0c940d17b24ff02ec92cc5d303f54596031925722c9035607c809300d203cc10180d51eda496c80e8297208a495c17c808f24b20c4c43e891500c649f67d7926f822e05b292dc08f058a49ba06ac0f9012601a4079820305f2075c0c48343042e407442a82971106496c822400b81aa3c4c07482c905f2002c7b681db0086452293dc18b23a5002e789800b1cee00ec07482c905f20c2c8bf8880a4ef042411a400ba4ee40740d1810100b203a416482f9011e0c2c3f8887f0016001c8ce9149056607540dd914524ae00ac0a75279a3fa01da93bc0e90592023c937c23b0fe10e36406888324dd0e2e1c6838b0f3949d602a82ed08d602ea937c0fb044649ba939c20b122949c63f1926d80aa0bb405d87110e162d122efd1d322aa45c206ac0d51cee03bc6dd926d203a177c7b681f123de49c48f645dfa03a03bc01e818b23a6177c1119271901a220c02a80fb05f249be8b980b68bbf00f4077818b23a6203444180551b760be485281d503ea177c7d7806b02da00c402a80fb012636ec189830b0fc6496416190450cc209c22efc03d031603bc8e988071052044c1a0813f100a20e441680611b7a0be4047820902ca24540e284d10bbe42da936c0ef1b760be401f82c504760d0c1588f6d10da47bc8d7817523a5206e3dd85f10fd903566dd925d1eda))) (q (ReplayFast.packedGroup 6 0x6a6005823d011e0bec03281a91de2083c0ba8861248203cc0c7819302fa06243f88e551fd63e647ad82c301f2013420883fb022e02ec2068fef1fca473c2238fe90ea211f47f6820723e921860ba8d8105f647bc7ad818b031a39547f58407081a10441fd8fe31fd23fbc7f2847d102d083e897800b03523bc46c0823d05f63f3c10791b923de0b0c0cb82b11f320f46436834b23f5083e0d48ef11f9e002c8e58e5507a23f5402a886101a2030c07d823d05f63d6c91c8805101e45b443488db241a0ac415b834b06920b0c1638f9906c602dc05d88a503ea111c10792211fd23e3c0cf8feb0c0212aa910c1f51b0249528e5c86101863604047925d1eb60d0c7ea91cb06863f5402680d1018603ec6c0823d05f60d2c906885f10ce467446d82b1058602dc05d81f5088e49547f4829724423fba430cd8105f6218492e91ef1caa065c07791571f3121866c08f5b06863f5402a926d01ee03bc72a88611f32067485281f524d24a6a936cf5b01f6024c04782fb00ca49b472a9239100a4a3e8b68915241a11e41a58f99251b01ac070526d9eb60d0c7ea808f10c2472e7cc819d052e3fbc8e582c324d9218617d834b10c14a2e0cc926ea5131d4423e91f4835344bc0d45265869645c2121c2cd048548fe91f9259865e0d82927c44f0149002e7ec800b20611fde87087f68ec71d8c3f1524da4a611f4037906ca497494c23e806f20b5119e07f81f708ce02e2924c89d12ad49060d48fcea38b180c28e8219238a0592847c67f1289422e2928168a0fb19ec33f9077257a41b26a8c8a70f0d2d160c98b4490bb220c189453b870e0fa2176c2c3017506a6005823d05f206a407782ed0a763bfc164803b056221b48d7902b23a514ee17681a9001614ec11e885d1aa206048ac8ee29aa308f442e92c28a770bb40d480ef00e2002c11e806505f2023c83e81750a760b1c1648d511d964b14089803d2472201440391af22da21a43f7882904f2466415b8633069a0d248478f3521160f34799923b87ea0a8a847c6330226354417c808f2112422e8cb81bb24954226338837908f20f3423f8f331e7241fe2a283e88a7705d429d507d801608f40d4885d05da41fc83e485d81de0be4047885ca0ff062c765507d801603bc038823d05f2023c3f892b905860b2476592c5247205b4402801f22da09e41aa8d64a057062c7af8175204f060495942ed85da0dda6d4c67107d135960b6803104e20a8c36d86610cba1c0c5a34519a01a120423f90150fd64042176c1a901de002c11e808f05da4aac0c585188adf0934138451982ea03bc92d81811eca3d346b28055214a07d407d80ef00e208f404787f10fc60b0c05d84691f1d0bb628c82ed00aa03bc17c838d00f50bb61e8823d00ca0be404792711f56067c0cb902d05da3d9416182c7022648e401e8805100e202c3f7916d105223cc13c91990f5e0d243198da9003e015c0b990270a2a13dc1aa856e9b5336a407d924d016d146628c902b229a203403d502b80aa03ec29d82c3016e07d40ea80bb23720b1c938902b08d21f8c3d092a31ae940ae11e82f904f20d248cc87af24e201c4032808f00f62014403886910520adc3eb8f8f1e9a044c01e87ef027e18cc9244f8f82da4a6438a846d1f07198c151453b847a0be491d82b08a3301c414d43d181de0be4162851885db03bc11e82f90a320ac47b2886d235e48e20d4c00b047a023c0d482ed07a23bfc16480e90fe10f4617c83d1018e03dc0748e1d1e6a100c796840f1e760fdc7c78f3310ce19fc1bd88bd07a90f4611e808f0a760f4470e453b82ea0be495d829720563e0c201840d07ee4a3c1648f3b1e5a3cdc7998f8f06f606340c2867f10ce3b2c77188bd022e14ec0b7502b85f24a3c1648f3b0ea247747c7c23d04f24afc1a58ee29f0708f40478f3507a30b243f842ed8352002c17c82ed1cc60f4406380f7201a100c20783f7200a404c804881786f619fc8c8919887a305d417c925b1fee0a5c80983d1080610341fb9005201e40241bd818d030a19fc7af8fa52332045c433816f117a14ee28a83d687a305d492d8ff7052e404c07c804d047a0be4806875123520b0c8bd80bb24b24acc186c065011e08241a58185241a403c8a683fb237a11f480442ed835205d400580fb05da03dc1868d331d4a47bc71783431cd6015485281f525821f8a186c0f701f6024c034804d102e0a5c18682c301764a4c8dc8f8307a10c36034823d05f22514158853b10da467420683f7236621fc13c834b061a2d140c6928922b24a725a2d08f0cfe41fa40bc0f7102e46e40f892b08a77422433f867b20fa4af484542ed81f606a40ba800b05da34cc8f78e2f068639ac02a90a503ea4a3c16180bb02f206347218ea724aa34cc0b681710246048494c853b0e2a1e7432f846c85db03ec049800b00d20134176928f058602ec949804d23720a5c17c8b4502b64a7c7c187511f1a47749064f8d86ae48d418992991102193449586c49f07056c94d4b45847a019404783d1168a044c0bc818d1f864a2c7e0804907f63eec33f837b1b4f470c8cc4b4580ca023c7a68209069606149068f8d229a0fec8de847d1f0525ae33f847d21e50f467c581791f7d0bb614e8411251e0b0c16291b91eca063481641a980160be41e880c701ee03a40d48f351dfe387420792c51e76) (q (ReplayFast.packedGroup 6 0xadc0de82188353002c829903303ea031c0d483cb9e4e03ac176d06f05ab100c83482ff081e0fdc83a881720d907d6005905320663f849388fb503523c9c0fa820b20e606e414b9075033a04040349033246a05c401585470a6a1514869907d20e21f3c35887c5168506e6819823d011a0bfc0329023053a0114166824307fa102415881b920da41a4437837b0ff108fe28a820f20de100c1fb906920da0dec33f83d6841f11f423f906d0a8a41ca0fac10100d208f404682ff00ca48d48ac802b021e3ddc0ed80430486408c14b907520fa4664879885f249a204441487f320de029409f8403073a41a20d4c00b20a640cc7f092711f6a06740268dd9214a07d492e8f7724d60d0c811400b8016019417d81a91b963f74046820f02ea08fc74280ef031e06540c0818b1ffe417c7d98f7123de045c78d816f239e00ec29c906120b6082c8fb423f82ea08fc7ff818902fa3dc49378fb2847f0b54074823f1e350b567ee82fb05aa3c6c17680d104123ecc252916f203e0a5c83187f1079641723f8c40307ee464c82b43cb85f61d441898881110a46cc46d827f095a19fc227886a85db3c6c0ba8fdd011a0bec03282ed1f6612948b7901f052e418c1e5918920b50f2e7ee808d0cfe439c8a3848b07964182252c2fb246a456400f8f7103b6010c0c6922f2292417c80f82c308221034831905d0ea23e32176c08d05f601940c2905f080e104482b9063081a0fec82e905b089e4a2216ac1011b960bec049804d24ba1fc47b8818d231a417c14b840d07f6418c82e905b249619fc430827e841f002c0d48fdd041e3ffc10182d51d0a0bb478d838d8076076492f42ed80ca0bec04680f3040648cc7d991a71ee20e3482e824105d90e3608b917920be066c8e7906108fe456a176c0f301fe0e340ea821724be2154020888320ae0c2c23282ec871b03fc05b80b9058611941859057110201048d042d59ffe3f7410180f305f63e0c0ec8217245e214442a901f2366225c44190cf1fba3ffc07982fb071a49947d9820303b2085c428882b109e204441d8065011a213448a885511060c4c18582d5094a0d246e644a583b206640d08f7120be044c021923f014a04fc45184a509ee23342284dcd9fba3ffc0ec82031b9a05b408781c320ff49241b04f839e3603e404982fb071a49947d98069040603cc046806520fe06647c1507f81f2024c0348203011a05b408b8f839ee2075c8af438d840603cc41a882d110621341858217058607540ec917b1e35083e00581a9041e03a40778f1b1d0a08fe3f891b0841f002c0d48fdd011a0bec1078e8524663ecc11f8f1b0076474c4028807116645b44088829228603441059061071a067c0cb905f1ee2044c0ed813f01460d0c27b82c3203e415c02e907f04f208dc7c18270a0ff0bec8b9905b20fe475613d91cb802e0f5283fd07f079545ce1f782a2871b3a1417d92331f660e3400f816c871b3a1401d91d3100e2044402916d11660bec9198fb3071a09e411b80170472407c8b98f71022e05bc28a854507a6416a8b9ce850076076c92280a2a2873a1401d91d3100e20a4408880510720bec9198fb3011a019448a91cb22e6007c8a1816ea397067c0cb905f1ee2044c0ed81c5038604fc05284d306d20cf427b83611146229446688fd08a211fc2d0517380ca0bec0468e850076474c402891508f245b441c92331f660e3413c827f002619c48a1816f0066045c1f48f7120b6076c23e8489038a4174830859b0c2d450e8a1906108fe122482e923b20b5450e2a2905b09160f2e3f59064871b3a1401d91d3101a220c8ac8f7106860e3480f423f8352002c17d8fdd041e3a149198fb3048208fc1e5507f80ca19c413a86870fe6416c1bc8f8f893a41fa6b2c2fb0cf61d343964d51870a212a1e5c2fb1d0a48cc7d982411b9647e48f790a5100a20347b881f522da220c1a1901f071a09e411b9266871b0d548b98d648483014c02a918c847f065c7b8838d2471083e00581a91fba083c11f820b041241847d9915904820a5c831819d0202372c91a81710246048429a85470f3a417c3e78f8f0f8a2d1c3208b42847f06a41078f1b00163f741e5819d03463ecc11f8f70879706a41078f1b00163f7417d83cb081a100c1fb840f20be415c82d90630cfe35447d9837b008e48d40b89159021e14547b883d703b613dc45a8829027d35461a59171106609fa1e5c1010352083c0058fdd20ba0f2c8ac8d509f1f418c034867b0cfe419482d849f07f6038482f87cf0f8a26ca6a8c08d05f601947d9834b22e24384410898924950f2e82e8f1b1fba023417d80651ee208fc7d98241052e418c3a88101246a00ac925914284833f7478d8f7103b648bc80f423f8086076c089808d1b9a0bec1a59171079620bc41a901f102220a441d914d052e028c09f81c5038609e413f906305aa0cf42698361048219f46a8420f801606a47ee8dcb05f6013492e87f1047e08241074861a2da21f443388db0ea20c3c8ea84ac847f372c92e8f71022601340498101011a3734032886104f209fc0038241047e08e480f9257103a465c414883b1062058c7d9819d214a0a5c0ea9063038a070c09f867d06d20d842698d5090c30404034914d24a646f23f8cdcb24ba01341a5820f9f66067485281f524d646320d4c00b047a06a416480e924a1) (ReplayFast.packedGroup 6 0x45ec16183d1056101ce039810301fa041c0858e1d1cc63a940ec820305fe023c0328217109a2454240847f1d5a1fac754407390de0dd4731820305fe49c4721806b00e638740ec82431b4e39ac01582951d56080c17f821710a246cc47891990cf619fc0b98ead1d321fac28a85391d523a9c301857080e7080c17f823d011e01940498da701c221ac039486f85fe21bc1ba8f4d1b76090c1498ff7040601a47898ff69b77026c6dd4f4d86ea0bfc7a682431ed93e0e31d86669edb0a4c9388faa9e9b076495349a7a4ca3d32437c375134e0dd44378eff040601a46dd8f139b4e021c015816c9bb71c1c6e6c7370e0136ee945886490df01a404980e108f20bfc437820304164044869921b093a405480690090d0e466443388a90e5a1d2c14c901290df01a404980e108f2013417f823d011e019443691bd03aa21bc6d382b1058602ec2e981fb022e4abc0b649a7a58a024c4d08069134e49c47d28da785fe023c032915e934f268417f823d00ca075443649a1840608247d2486d80d2023c049917b01c221ae16184792369216e8fd885085db0bb417f823d059a4792176c2931fa9028e18b917a80e707548bd80b71cc6014c0eb8e2e8003002c7ec80011cee028c78981bb1ff6080c17680e5007601ca417d1a110a1205e3b387e2902b00ec8e942ed83b20dd47fd40a3801603f40008e771fb236ec0dd8ffb0146069c01f8041007a407481a8f6d170e0ad693a81f70fc5069e101925e814703f40ea81d71eda014c18b80b68003002c81881bb00023fec78980e71fb207641018293203a0a6411d8045059a41140518813102a216c42982610432194c81a8407080620ba000c00b1fb240c40dd8ffb040601a404980010526407411d82ed018e03d481f921b20860ad43f88199034e3ebc82081150c0614740b2882d109a086a3f8c293203a0d0c7b642b583aa075c8bd8f6d058606640d38faf056a4102176c293203a024c101810300d21fc41768301208e0d0c7b68199034e3ebc8208115238a205a176c7f10126040c03483431eda06647d7925305d920be81f860720811fc60498203020601a404681d503ae45ec5c38f6d058640740cc81a704763ebc82087f101a60c0482382b5102f434c82142b5822a080c28e860302ca20bc41b919d12120ad40df85e28fe3018c158919d24a62072000c04d2062040c6dd8293203a0a6482283431eda000406280f5207e100c23390350096194c3f882c324aa02ea3f8c23b0562498c13040018526407481883431eda080c6dd80010602411c3f881d50126040c026925700d203848698495208640fc302821910ae236c2558447062e02ea3f8c04d020645ec05c82eb02b212962e787e287971904381400182060a4c80e90310126495c14c904506863db4101808d000245ec0ea82ed24f90d362bb84df10050bb6101808d00c64572000c23b05860bac18d82b110da467442d881d0002269c4d082610d6e1c0c320899c85ab181c255423f86f60f4a0ddc375001506e639c80e083530c5c8dc400b80163f840d481b91d1a063c0c0818b200608fc7da41b9a0a640cc0dc80c703760bb480141bb818e414c0dd83ca837305d48199053047a023417f834d1e4e06e480182030312064c0be8f7720e23ed408b91cf02de41cc208853920ea41b433f820f891243ca0dcd03302ea04042528fb5041e1fc483681b9005648d20dcd03305aa41bc034808d05fe205c10581b920e60a5c869907520ee19fc430c74b23321cb44548866902f01a411e82ff00ca46f4879886f20fa0ac483a82cd052e408a3f8c3fb20e2063411fd1591eed083e03482ff041e41bc20783f720ea41b433f9253233200ac433816f117a08fa107c20f249a00ac0b744a5811a0bfc0328209030a0d2c838920d081a0fec8a6906f239a41b21a6c06920a608f404682ff012603e40dd90030406064c8388411094906ee0ba80f9012601a4829823d011a0bfc0328dd923de3ddc089818d20e2101c20883fb20d241d4836837b009241f46d341a980163f84829903303523a349388fb50376400c101834d071a3c9a26ac80523c50d3604980ed040601ac04682ff00ca478c402891524a603fc8379165041e3ddc0fac11702e506ee82992711f6a01ac17f81bb01c603c4072906f1e4e024c0fa906d070a41dc3439199069a45340f8880d1eee00f403c438580d646da1a6c2ff128a4664161914d016e203401c807883eb0bfc1fa83eb20ea41a483e80412332454c03c41bba4e23ed4035823d011a0bfc0328ddb23c62014403916d10d22044414920d23320adc1a6834922b23ddc089803d0fde0de431981bb1e4e076c121813f014a408c27884d5088e0e744259069070a01741e3867f0cc641d20ddc08d00ca024c07d907d20ea06ec83692530d0e245483b820b21a641ca0ddc113011a0fe41fa83ef20e241bc834924d09ee24540dd813e8353002c0d490032066414c0fa80c705db03d417641f5a0663f84801820303ea3c9c0ec82ff0486408c14b90750fe241b433f916123311fc61fb83fb07e241bc83890690c0e113c0238219014a204442741f5a066080c034823d011a0bfc04980f903ea0a5c252d07520fa494c87941f5840640cc11e808d05fe0194811829d0812103c20883fd20d241bc838906d0096181c926837b103a24548ce87f3109a)))) (q (q (ReplayFast.packedGroup 6 0x2e40ac89a18b9e26163d187e2841f00040ba81bb041e398c186896b82fa49bc72148658ba21f8a186ce63031238ba107c0730002002c186820f1f9e090e20681931fd5083e14982ff10ca0a641fb840d041e024c43681930486076479b486d9dfe3fdc8099009059a423a107c175081a0fdc14c806905fe08f4047921b041e064c0be926f1f81083e8099009202219fc105820e90cb0a4c17f886510d70a4c081804d05320fdc206886b058635448bd486b928a2d14435430d801601cc17f823d011e00040ba886d05320c347e78fe91fde064c0be8feb1f320fec08b8fe5239e19fc23e8fed040e43ca121cf37048640b2186c00b000201cc0ba886d05320c3493789a0861b05d417f823d011e49bc186898502fa0fec7e18fbf12d63eea4c2c30d02fa064c7e0430d85fe40341868fa490db040c4c2886d03f201346a8c1f9062e49fa4c2cfcf03123d6a436c29302060bfc436886590ca26141218f6503123fda4c2cecb03123bfa436c2ff047a0194435820310d921ae7fb83431ebd1fc62be83d18be21872039c00100e639dc0dd818f1ff50e461c983910f390ade45e83d280e700040ba807303763fec0be927c80e71fc40054001801601cc1e880011d0a03b415b438da2a609ea000c3d100e6038c00580011ffe039c78d838d01ea41740738f1b1b96038c0268984871b3dc41c6918a80030f4403980c7018a0004005886b1e3603ac82e829308060fdc207901f20ae416c83182390cfe0dec8c8827a90d7002c43581f1014521ae00583d11ee2216e149918a87a301cc005885b01da0f44039885b01ca03b4005886b06ea3bfa4d3c80500f121ae039885b01e203b4071800b10d6014c1ba8d91130a4032435c07310b60004005809301e203b411e80c1018a038c03283751ebe4034089803d254e0e144b1901520121a1c8cc894510be0b0c3f9837b200a015c6de485b80e6002c42d8e5510d63bc407383d090d73604071804d10d60dd47e780f5130a3fa2435c2931faa0d0c7ad485b80e60004005885b1aa2269c1ba928b10d535d60aa85d103f9354642d8d511a66014c07183751cc603d4752898588ce26143f14d51a516038c1ba8053254e03d49418467130a49c46ba87e2930b0bac95b485b90b626144d3ce1d01ce0dd4731498586ea0904149898501ce0d0c784498586863fda44dc89b01ce03d479a489b9dfe03ac806486ba58a039c953485b818e0314071809310b60dd473180f51d4a49c4721838512c63ab474c86872332219c454873290c7250447c85a090b7038c1ba8317009a4a021c6c04d170e0ba493f42419ebe039c76541c18e7a1fb2039c073001600040e08fdd04823c6c1ba8fff056b080c1c6424190b60ad47b88fdd012603f412081f11ffe478c101808d00ca201440591af105a214c93282191f6601ac9468479232e0c0c832838521a64174302906090b73f740ea82411e36076415bc3751ffd090615a8f711fba372c07e8241170e02dc05c901f05d6475c402882d24ca3ecc08b84a502ad0ad67ee837522ca3ffa0e0c0730002002c7428fdd03823ecc149901f06864a2c7b841c18526407c11c829920c60d2c9328835229a226c13e867f20b60fec8c3905e80e70004005807303820ad4778803b1b060bfc11e91d3100a45b4434920d056e0ac41b583cd86620bb69248362856b03f40e08d8105da0f3440291d723a63f54020803d170e3f8c15a8f5a879b03f404982ff22da48348cc837506963f3c7cc8207251a3fb4250849d1fe21a1c7f242ed81fa024c26a82ff011e019494741c185da082c10182ff047a023c03283cd06ea268477f90110076474c402916d10d2466415b867103821fbc3f58379202a1a1c7c790088a3312741f443cd85da0dd407e80930416080c06882ff13424044035928d21a6127480a90090d0e1fec8cc42ed90d60bfc047806506ea0bb4085885b079a00ec01e8eff1e6a3b2c8bc81171e6e066c8e791e31e72201423f8914879b08f417f8863056e023c03291d3100a202c8b6891510a6466428c838d042e3cd40de90890fdd0bb617f808f00ca478c402880b122a214c23c885b251a00ac0b682ed008200ec01e8f2d1dfe3b2c10e819b1e6e45e43018f351e720fac3f58f3309163cf2176c23d05fe218c15891e3100a45b490682b70fae0d7442d8065011e245423c928d005605cc0b691990f5e202c4298807105220441af83cd059a0bb4437c88b068d0f3617f916d233201940478915047a3bfc8b28217043a3b2c0de819b0fde3cdc1e686031e66151479c485b85fe4b141c6885a90d70dd404980fd05fe019404791e3100a245423c928d047a21a415882c31016214c416885b10d645944d3486b81fa014c8ba80b690b748cc7d245718076113c8e991c90149137640788db095d0bb641c82ec873b1c2c38142ed8226076c3f781c5014a04fc31983cd09ba0e746a840738002002c0398e5505da3e642b8885a90c31d0c3f6457181a20dd47e782071fda040c03482ff05260a6418b8fd51fde15c4869921b1fe23fa433d886090b70dd47e7810300d20bfc11e808f00ca0a4c18b8fd50ae203846d3847903aa2074436919d1de20b34158457181263bc41668343130a06647ad42ed85da08141e8c3751f9d0bb617683751f9e085c1a5885a85db07541e88ef106960bb21e8c2ff047a) (q (ReplayFast.packedGroup 6 0x4b548da92c525b21f5c1aa89bd06da06fc96ec32f05d94b6e0df82eca5b30d5450652d78be2187a96ac099012a4b4627385bca39300ec8e991c9129d46d68da802b02da05cc86c92c50fae024c04a822325a207e40fe812b0b8e0d545028a13141a134c1b4856520e54b4e502856514254b4604980950b9a08940fe51b5805605b49628223005605b496881730fae02640498097012a07f43f085d30b9a46d45288a9314560cc41b48377060e0c5c19289f7157a12a449e907f12922adc3ab871d0e01200640084faa5a3024c04a819b033e07e2967c31706ed4b361838756a5970d545205073a0e622b2964d1c109f14b16015817302da161c961ca4106aa27f2960c7370ed94afe3e3895f2577246449e877b0cad161e3db858722414ae602b80baa56f1dd43c08528a0ff0aac83f425584aa095c3ce52b391ee243430552b182161332957c48707021a1c1ed52ad8d0e0f62955c115103d42362e2923ca02302442428914a01f40448468605201d4046300860720214a9e08380e085bf0b7c952c24905754a6e035929aa54718ac32c529fa12e0a7a94ec44b08923b1a4b5c96b07a5060e76781831d714a6e037854ca533127c3f65295821203ec7664f1388fa3c4c1ec400b8dce002a949c03b251f112c052528b80b20552944c6a50509070e104811503854a0e489895aa5031c2c37f527f824a225293ec7f3100d207e031881e90470c7438c80af05e50abe17c830b10460aba158c2f904760b141585275891619e41ea526d823e05ca935c2eb24cf03f405d52638ba602d4100525d8b2a187a929d25306ed495e2248608a4ab165c86451fb846217248fd5253a4361892926c6290cad492e268855909f549163ec91a58c524692920c5c90fc548fe2e4850aa47b139c2dc41598232072a0a9c159003e054a91dc3b50ccd48e61dc8666a46f1e5c333523389c2200a917c4e10a15488638387e2a3f7189430f91f9a4360dda8fbc65523cb246c49a51cd8e1e1dc28e2c9510ffe1d628e1c0ff01754706472895aa36b1edc89051b191f6233422a51a98b86138428651a78b9e0ecc28851a191be246432a878109f146762708510a3271b5c333518d8c7609ac334518b92ae24c43775189864a1daa8c3c3b922f3137c28751758772144a8b9c10721aa18728b7c087036945864a889370de1457e26f850ca2bb24c4438515b8e220c9495451538b12142a8a3c3bf0cd9450e31d86fca1c7171421985b6a19f24c446350a58b0a153a847c90d0c1142261dc90f6a0fb18fc01b50778b0a41d6043841ca0e7238427d5071864a0dda837c8490fb5235645888d4a0db053428850698c7e18f401b50659262255a82dc4a30c11415e27085b6a08f1e243f1504584660382114c22901c1410e0a4850ca0831e7c3f1503f8276079a81ac8d1206721e416d50318e121f8a816c49b0e8d40ae2c4861ca04f1eec2ba854b0c3a408e1f5850aa03b0c7c1bb5003913a20fa7fdc7a10fc53fc645288fd0b493f9631d8668946b3fc47f28a349fef47043e34ff186d228d27f7c8cd11f53fb618f876c9fcb1f5c046808f1fc749241b24fe18122022c7da4fd58122023c7d94fc192c224d27dac4a908a53ece31586f09f1f134c2d34845811a024404581e108a623344224f8d80ca22ec8ca914d232e003c13d4f6d8122121c48a4f5f812603ec0704f5b8ba64414070809303f93d362e285bc9e7b015c05c4f2981e203940778f289e670e04796c3d51e27484403b4e6b893a14f423385b1045217f2717c1092431372e031852512da438c0b44dbd8082360e07780769b03190437e4d518b9a08025a2c04107aa25ae90891d2928b013405c489b823e48d2436c5f510d7139c2db485b823e072a350c71908e9119e2d881cc861b1d2c33c872c848716543114241824a072a107c4e70b8217a42db41bb82da05cc29a81b4835304640f581ca81471f1436140738e1248da022c1cb039e049c2db400b858a08ec8d44001801600040399031008a3a14051818f1ffd028e0228e8502ea06540c0818b20be3ecc7b8811702de473c28a853920c2416c2448d811e3600ec0728077100a22cc1ec83d30cfe0dec831840520ad01160ba8293203e08e40228fff032605f40c4905f1f663dc408b91cf05324184831840707f6451c82b905b0cfe0dec1ea88bb229a0d4c13e40458526407c11c8fdd10b63dc40d48f1b0532011483180a322b23eca051c08d00ca04541a5818520be101c1fd905720b619fc1bd91c304f901ce00081750016083c03980ed06ea409c6c14073841e00040dd80731caa3f3c07a82431fd101ce0dd820f00e600040ba800b01460904186896b1cc50c3610780730002002c149829907ee1034186886d01ce064c79b430d800205d410780e3009e10341fb800b053201cc233926f09461a845a28945058602ec0be929484830c34149840f07ee21ac120818910d9028e0dd820f000205d40058dbd24de226c071830d009a3544051889a9b7b083c0008dbd01ea05f47df4dbd80e608f4032808f001636f40dd8e631f4a0a4c08a8ff706960fec203920d2012401442f837b00961fca6dec00100160dd4350cfa5030a403a107c1bb041e1a840004dbb807e01da6d3c64924791a860c7902a8d371a6c350879c9b07062c0c78f5e8c97192c3ce4d81820e46e40f8805305d6) (ReplayFast.packedGroup 6 0x27dc09c800101ba035c2668dcd156e0aac5288a6b06d60cc43eb876112d225f418390aa92fb1dac3878aa5074218ac1b08659123622824b4c2ab06d61f5c38e90a905b602844ec87eb06c21c844518a89126e42ba3b0c09d0ec21d9e6e68ab68ec302745288a6b13ee04e4049802f003a025c155876123121c3c3b38aa5078e0e8482882d31e2d1d864db8093012e00b43b0896905a63b741a58f0f0e760a124b4c0990126025c78a9053014210944ec8a890fd61c82000c9b7013a04e489b89f715260cc44be8001157a1b8419287710e0e276a000ca5114d60264049802f003a025c04a84a9264e2adc0008073154a0f1c1d0896892fb29445358331013200bc00e8097005a0a1436a89c1157a12a44be83c700e6276e83f8ab693830c9439d876e92fb0264049809712fa0e845528073156e0aac78e844d20b925f604980971e5e416416482cd20d60a1c81449698b0e0d2c81b481d8aae431a3fbc62921651c8604c80950b8e16ea2c5c7b30b2e44822c3c5871dca112476f4587889611347dc442785fe2452154c7b50f9505462549260827302743eb8099012a28ac4ed836b0272284c0a88a0d132228144ad88e525ce2824213924b0bae16ec2e382a8884f1f5c1b5895b11ca024c04a855909a20cd410884fb025607e4154c13b1379054650989db06d61f5c049809502a226f415485d10af207f45048211044617644c48561066b4a0c30542a982a226f450989db06d61f5c0498095140a448c50482a903fe04ac199d1c124950aa65098a090bb2281426987e10ba6280489a8099012e1e4438190b9143d054650980d70056007404a81d5037e0aa42bc8587140a262411a8151042604cc7ab42a99426276c1b587d7141242d48e34139813a027c515412d8b16431a04fc7b30b26448204ec9b7264227049868355137a284c999809d263a283204eca0512fa0dac3eb80930112025c04a81bf09a61f6c4ab884911ea24c47c785a3013a280405084231dde3b5c0f381e5055204e409687f712d1027624281bf12fa0dac0498089012e025498485cb144e4c6c50f82ab084e3bbc7ca9249013a027c1068783066a0ccc37687f30e422072984c5cb26114cce4c88a0d037e0dac3eb87db1122026404b832f06b249244c482ab0b1a08c450f81af00e604ac50b825d068d4cc611881aea65f08c41bb532d8976189298dc09901261c2c98d532b87421952776ced706963bb2986d30306aa284a969c87b1f27239427c4f598e1e1f8a54ac22303f927069908a9513813bd62e98472938326dc1aa85ff06d61f5c0498095137a3bd49698a0512b623944898f591312088c0fe81f90b8e04ac4e04f59812602547c9821103fa07e42e38f589f27026404986110c16175c7c985d30b8e280450684d325fa13e4227844902f23b8a7c9c099012602540ff85bb1eb304ac97e8a0c9deb024c04a85d103fa088c1ac8988952b4c841b587d7136e2a541aa8a050fb6255c4c8884911ea28340df91c71412137c7ac8ef503aa17fc06b8095131208d410981e302f23e4a77ac4df012602542bd8ef50142200c5004f598aae15ac4c48803140202840f381e5025608440d74ab18b22143254ad3210aca4c944728f59152a1ddc3d587a9261a13ec27c8a0902660e6c4c48aa9810e1b542c28a9d87ca106254ac5650fae4c94489836b152a285c49e895f0f8e1ad435e86b9144e4cac50d4a958aca1f5c1b58099012e2aa49938a991b9a2a7449e895f0f8e1aec9948a9495531594992891306d61f5c49e895f264e1f1c35a86bd0d722aa45588aa726570c941bb82110e761844251876e9553373404c809715524ca6320873f0e0937363838dcc9eb3159499288e509e2075404c80930056007404b809500e604ec0ab84fb099e0d5450f8f5905563d3476180a114014c9e198907ea64b0dac991c7d712b54c861aa89daa63f0cc41b1531d8b824c12984c71126114c6e25d8472a6332474446531784d60bba98ac093012e0c7c97953038126025498153138f7a4892988c5c90aea457a987c7db1092079a986c7ab0f4e286a985c2ab24914c2604c8093098211ca983c62b0cad4c1604c80950bda16ea7acc097012a26f45028a0d143e06fc09d82ab1eb14c0e2e6822b03f94c0621286eaa5ff10942d052fd8ace46d626984fa938313ec2698a0c9323026404a85c3236926064c08131027626424c0c981026a270297dcf451d7207647a352db89a2157427d52c59122239a6bac0930056007404a8d7503f146d627085bc936f4b148da89b7005605cc97387d702da161c4ec8a2b15120db419892daa5f30c5c17752f789464bd64a887ff0ea53bce55e8a9301ba035c049809514a2133477952498fae49241b352f38e260bca978c93711454bbe4a689509de712a40508ef2a5db2544975c91d0ca94ba649b86ec9e67120c79952df8fc24b6604b809325d1273e83286ec936f4b7c8da92c5005605cc96c89bd0f561f840498097139e4ba44db49cf937a0cc43eb8099012e00b404a836b20fe1f6c4e788a70e0619041b18627050a42cc00092e70b3e271283fc7d706d641fa1e6c7d707994b66962802b065e05cc973836d0fae1f6c4538363037e4b62973c099012a4b9a6e6c099012e3732974c31705e54b9e27385f70b7d4b961498376a5c708c496b52e1846245ba96fc02b02e6))) (q (ReplayFast.packedGroup 6 0x42aa518ca310fc2188430e8593045608c44eb89bb06ae25fa517c369011a02442eb85a5146217b45174a438c5628ca377c98d05b202440478a431faa1bbc78a86f10e3a28d43c091f7148e175c3e989512172233453e8fe10bda2a2a523d1f70bae1f4c38b8951217223344f48fe10bda27aa521c7d320c9279e2c98a8b0742163c52d42d98fa60244047836f23160244045808f21520b643a789df92a22334229498d8122023c4c687090e2e1c5452489df0fa60dbc83286f10f06279a516d0a905b1279e83f8a2c931b263452387190e1627b454b836f0fa641943e9808d0122023c378878312ae22741b38a32931b022c047898d13ce290c388870b155e27c4522cfd504ba0dbc49dd0331275290e4f3808b011e292c4ef870704ba0dbc52482db22ba3f524f3c7130e32292a4c6d25513ce1c3438c8a490fa63f543158935126e246c470898d21a2293a4c6c6e30f922914863858f0b2e290c9ef898ca4ab022c047825d06de0b6c43c93db011e022c12e836f05b621c44988fd510e6246c32b86b50d6e1af451a82a9156a1c2c52749e793be1c2c4f787d31faa18ac49a8939126e246c47088fd13ce27d4868c6bd27b9279e86889e30dc61f244f393df24aa260a9efc13525b54346046809121a2133c27085a713d14f764a8833f0cad4f6e3bd87daa7b315dc28546d38da60aa203ac075000600444b553d78696261a9eac63b0e1219a2307c2110c1d4f4e0b881f503694f4607f80bca79f126c37c87468ff73cb43fd53cd8f76139c2fb854aa79717dc91e53c980b2055a9e3c6bd0d76320a9e2c3a12545358e55289d914a204ec1d08d62a787172428653c1831a388a585cb3d16160e8458c53bf99a60e8465445b1824e16c29dec06901f2434a9ddc607095d251607c8944a77313842dc53b78c8a00da9dac565257d10a61be844908514ece12782bea76307ac0e653af831e03b48e943a58096194c1d253ad807a03bc8e953ab848e0a12862c75121894ea602b80b6a74f38cc0c08f5094db15742b08563199129665368a590abe294a536c5650ab629b29d2d137135d4d1e3439346a747174c10053a18b9e14429cfc78d0f1215529cec1ed01714e6e26984f890bf217c13d5283a50618429ccc5b303a14e5e106852502c94e562e284728fe7023c11e87f2a727010c0ed813ea723199c9c7c7970a214d3e33f82fb01e63e341ed8011002e4d3a9c6c06f00da1ef43574e8185f60bfc740538b847209e24a7c447129d4e2611e90f2a3330bfc8cc53878e261f8a9c2c17f040a08729c1cea5089a387a9c0c8b9232a43848cb800d02c94dfe31c86688d6318a432a46ad8d621e44356537d88661bf29bac719016a11da9adc7b926b500a606f802926e94dee1c08428a557082495553638f764d8a9bcc9f304ba2a829bbc25d0cb54dd63888707087d3cb600b80071e594dce095821103554dc602091d3074a22c4403535d80d601a49ae536f8f661f2a9b6c7170fc54dae09a84fea6d3475c402827712294d9e26884f8968b0dec5a25365a3b20c3a9b1c06f00d6137c2a8536191620e8a9aecf4726ba06249afc17d1c454d760358f4700d2389e71c81791c4d3d1e0c7818b03023d1a0b4c281106605a29adc06f00da1cec35853598b8e1f8a9abc06f00da4d5631c86aea21f13449aa910f22054d5609a924aa6a708e445d914d125a09f41aa86c0a3e3202c45c91f107a54d4637c86fb0d514d3e17d90f2a2af06048ab47fb8ff609ea9a6c125023607ea9a5c5c704014d2611c9347860609ea9a2c155029e1744285517fa2fe235a9a1c6410e094d061c4843c8b6316c444a41c78b3a071a99fc063041a46f299ec3970f394cee2d98552a6731714217886ca66f0f1402c866ca66b17c494dc57d0c3a4a6c84e5333a13a188a993c23309861882990c1fd1aa24c6e08c8894a61b126c37a8397087d408e2f885750c3a137c811854aa617254449b86eaa61324dc47d4b83a6122b2409a8b82a61304c409d8b12a60b01ac0b7802b01c14b2e56980a11581492657786b915d948b639d91f78f721fb289ac7a70f8d209e20c8827083943462c78802a15f18ac32a50ab8b9a1882835c78109ea1962814c373205141663f0905183fa07ec02980baa06f10cc23a4a138c72284a814c0a11f73254446684569f2b18ac8fb86ea9e5f47fc4a14f158e3e18c43754ef3831e06543084eed8e3202d41794ee587560ef401b4edf803e48b276bc057017d0f2e04c809707951d8648d894a800300044fe913725950e361c68076813b021c15240018002027c04e413982664b6a04ec001260604e404e89f713b21d842e58ed7260a2a2276bc9f706d64c0c4ec8331037e276c9858ab693b7172c98d497d897643423b0c9b70132024c04b802d012a2944050876105562adc98e8a89037e3bb499482848ec3024c04b80951dde06fc98e8a88800304e4198809d226e27dc4ed809d226e04e419880010ec2264454489f7012602544be89d90ba207fc0a48353136525f60df8dcd1de51d8604c80930b9e1d8455b870b076611d23b0d07f13ed000604e913713ee0dac09c83310fae29ac000876112fa276a509c6c90ccd27063d78631216525f604c80970e161c0c313864121661ebc5564969827627623b0c099012a133c2698f4d1511000606e80d700021334370809d226e) (q (ReplayFast.packedGroup 6 0x111c78e85b5004610fc24b8f190ec6385c028804f1e0e0d0c76145b58192022c0478f1d039a211443b808d1dde3c844c684470b6a126c24b8f190ec6385c3b28f0706863b0c08c8087029d1d9614b82930edd1d8e06080030ec601da2dac08b011e0234777870f0fc2110421f85b5006a00cc1c4838f04e23c5c78389a30dc2021c791814f0ca63b0c2888b828ec7030400880cd0116023c402880f1166236c1e984af12e2149428d85ff1df23b7478f819f21c91d6e0e6884510ee0b644c684470fc21f74048808b011e4ecc3b284a30eb61d8c2478453087e231c1c789828ecb0734422887705b24ecc4c68447057e00d421f849b092e26fc3e98091011e1d9435689b4937f1f4c048808f0ede1b344dac9bf1469260e3568931146a18c437842e78d0e1fea064c1cd108a0b643e9898d088e260c17380c9135727c438d836f1369032606480ff0fc203ec31082d905ce0244045808f0e1e0af4830905d1ffe18144f58a451515032616c82e7019108664e48a3a819326344ee84470176014c02680bd03aa1f4c060800301920234048808b011e27348308fdd1d0a3dc40f68fff030e474c4058853043218144ef42eb8dc21dba173c98d0fc21f740608003019a032c048808b011e0b0c38b871324d20bac1738a9b20c2407c8298fd512720c3c4678881110a115422991af11b6194c03b84af20c63a14300841120bd260e0e6884505b22634223808d011e278c06d80ff01f210fc1c4838f13561c4c05589d106e2260a4f1c2d9131a111c046808f10ee4ae405d8023009a10fc2478497135727744d189f10e3628ec4d5832f11460d9a4d1c6e1082d21de16c871313060da451d42d9931a1f84048808b011e2abc16c870f06de2a5c12e82db10e221dc47a88cf08aa114c1cd83a10946297c46889e71346142c26f84e114612726046808f06c923463f0902a908b07344c687e1011a0244045808f0bae23444228aaf05b21c3c54b825d05b621c443b88f5119e169422a8a7f07360e8452f84e10a16268e2c8858f134521160e685d711a2263422380910116023c3e989831392278c78d89e904b2015405f87db206621124f4c08f0122407c0458f1b131a260c22389ed017e014c4f449ed8122023c0468fdd01163c6c0f789e986863dc24f1c1cd0bae23444c182bc939b111c05d8021057d27260e6898d0bae23444c187d3088e03040088003019a0234048808b011e126421f8441006a008c1c785b3057e3bbc7ed80bb01f2394403b880511660f544dfc63122c126d64a889ab8122022c0478875119a24dc16d84550de209641cd86270c6219ac3658a3493071f4c38b8713153641947ea48d186e20dbc16c884513a21c4c4da4845931a1f840468091011621144f8870f13da3f5449c88cf11fa11542d2839b074227a44f184e10a22052428589830b1e0d644fa4845931a1f84046809101161c5c3898a9b1faa24e446788fd08aa16941cd83a11506298c27085110292142c4d5858f06b22aea16ccaaf0e2627ba0e6c1cd11a20b6404680910bae21142d289c914fd266e2548608908b0b644c687e1011a024404588fb11fe23344248fe108a6279c2518a370c4a0844115884503ca2732468c98d0122022c047870d0e1226fc4cd87d5149227a453e8a4304ba0e8416d88d108a929264e481cc948726fc384870d0116023c4f48a7d14ae097481a8a4291a321e446849c985b226342f689c8937f1c344ee499b839a175c0468091133642d42d2499ba3fe1c240e682d9131a1f84048808b1fc2115422989e70946290c4df822b0c4a266c2f68a56937f1f844c687090116024422a82d91fc2279c22984a314862974386844702a629c43128233017a29245c183a1137e04c44c74a719336164c4c7835914d12976118921e94870244045898d08a6128c22a839b05b23f844f3870d0fc2023404785890c4a144c91f91b909c24ec477886f31ddd28de16c8a4293370e844cd4a31812229c484a8a7e839b0b644c681cd1393279c7f088d1119a21e451989c9146128ce3eb836912a128c651889dd86d20dbc4ee4a3192a21f5c51b87090116023c5198a4b13b928be38e92cc93931c3451b484586e20dbc4e6870d136907861b8836f1369073616c898d0fc20234048808b1462187430f84a304220424115823108a623444248845145e07344e6837103c90736048808b131a128c22988d110f2212422387e1011a023c3868709017a073409581e1139226d452dc36f1497097416d41cd811a0244045850d0a2646a40e690c11de1211622384f102a6211438680bd149204d409d897e94930244045808f1d861bcc7654845939a2b344224a3185b216245178a3113361c24521c5930b2a268a4cdc5930b2a2a8c1ac899a9463155c4c6809101160e8422a88cb119a246c47084ff09f21df4835834512a128be4c687e1011a0244045808f14be1c3438489e314ba0dbc12e82db10ee211c467845309461884108822b03ca26fa4d1cab506b2268a4f3c98d0fc20244045808f151a1c3438489eb15160dbc12e82db10e221dc47a88cf08aa0e6c1d08a5b145e142c4f3859115220d644cb4a2f811a024426784e10b4e29ea377c5890c490b663778369131a0b64517871713b928be377836906e22634048808b011e290c3788939119e23f47f08453094628bc5184a478456) (ReplayFast.packedGroup 6 0x4b22a44c26d0cdd32f63ea87d31979521e3d587a71831521631f82650cd948ee36e923aa9070dbc49e5481892610bc236547f89a24b22507c355141d51f61aa8ad2a8f7471c2ec901ea7b7126424d93daa8f318c438f86eca8ef49b40d55475812a024c0ff54738faa1f4c67c54718faa1f4c61a5061a0c211d2a37c95711ea4282a36c355237551ae1c4843ea8d30d4c621546786aa51529ecc4df0ba24f62a32c4df27b1518e2ec901f212951862c790c6a8bf17440a485910a2551761aa8c36a8b7133c2854f598f423d62a2cc3b928493c1e38a8f06a8af1e8438a90baa8ab0d645755453836e169aa05c7d52815514625480a108a5513e8bd8416a89b1e9c3d58c4ca89702846a4544984260cd2a23c8ed11f1511636e8666a887014c05b544182da1552a1fc77b12a1210e421884922161f6c3bf8346a87b4c64926543186de0974a18543ba21650e63c18346a86f0dbc5ad543586aa0d645764b5586e20dbc5aa44a58f461c442525433a15a1f1aa18c8ad2843442c48d834728421962a17c353182150b61aa8b68a8570d54a14c3591581509e31f82650cd1509638786390d8e199aa11c7bd0f3950861cd812b0a21507e59f857b19c950762e184e100ba01642884fed8e263fb2a0dd0af1f273e4c48f541989a23362a0bc6b526dd44ae2e9912aa82b0dbc4ad5413826a13eaa08c3a12591503e0958346a81b256c85988e5067a13eaa05c4d3259150261aa8bb4a7fb0dbc9fe5407867a42caa02c0870835500e3ea888aa80302840f453ff8aca30ea9fec25d21f14fee07d80b6a7f3155c20d53f78f121e2c35453f58d6a49329f9c91b24994fc649688baa7df04ec90792a2a7db1e141a351ffa3fe247a9f5c32d0f5e1ff283ec3270ee10f0e3378669078641f29f4c6d90ee13b7688588e11dba0d1a9f3c1b703c54f962608620a7c744241bb53e18f7a0f942a553dd897a1b343b453db8f661fb236fc6df26dd4f4e3f6871d0dd54ef602a80bea76308c430f533d872a4cf29c9c3551759336e2ad856519b54dd648d93c4a6430dbc985c35516954b8e1968346a59b126c07052b98f2616e249dc93b1f650b6e05090a905b54ab6050895b119e1152954c6d70cd149ee02a80b8a4d34c641a3520f923e248444888e5241e0d1a92ac48f0c39493e13582f0a41f1e1427e51ff91ca13fa8f8c2a5128a0bda8f2c6390d8e19a254bc48f152d477e247843ea383223c44888e50fb61df427e518ba38213fa8b2ccfd0ab233928b0c3a126cd454e3de86a8a2930e3c24b843ea287156c5c651278ab6337287cc7d30c56434686d8656a11f1f4c315930aa0db1eec3ce506584b20d1a831cf151f823c3a830c445091e11da82fc60b20a743e43e350378b9e0f04836503586aa3122819c119029d408e0d4861ea03f23dc8474fff8066008c0aa4fe386a630e27eec4e9006d3f6e27f84f9068641aa79bc39708893c9e3de854a9e4b12ec30e4f2186aa30d278fc4fd1e3b239448f4f198f721aca78bc257049219a2789c4eb006d3c3e35d91349e131e5c3c8854a9e0f0ed45094ef18736199a777c6390d961aa276ec78509f53a1684a91172495394635e87549c2f41bc0f44e058c521adc9764dcb84d619ba6cac93312921d4a5c1c31704d60bda52fc7af14bd2c3e275879c955f23d44854a9b8dc21dc254bc49b0ed92a361f293cc9517159427f4a83a7a606ca1b2c36906c929fe18e82f694fb04ec9254a7b84de19b2538cba914c704ec66b4a5f928224d252bc6390d9219a2524c3b50cd929161aa8c3a94871f4c8b04a3b8ee624f251bd1e50cad28c64af87c693e30c5c17b49ef86aa2d9a4f6c24f058127ae1608031039527a61aa8ae493cf04640ab49e386aa2db24efc55f161d27264e486010c0e365a4eec9371e2927463e989d0939b0da44e649d18c5645824e6c7d71fc527266ca86051c0926fe2e6932081d303a48a449b581e24eea4d5c0f123e1268e07b920e931b03c47894983841a372a186c48b061925e617d91de92e303bc4bc496f81264ef24b6c36d224d21de01e927a90e3044c9c947f380ca1fca0e3c20b038d21162e290368ecb122c956476381d6493a3adc58125c516d638892a88ae303ac2b84429830e4592172c0f512e10b86241896e85b3019c4b642198b92454a0f5c47b085107862e99374839b1eec81140cb8d6e4932064c369139103063849142805300a438381cd0e122a6c045808f0e1a27c41b7825d05b621c444e8218811301541384029839a263422380910116211416c87d3019200a479c80891356022c04780911e3626340608003019a032c161871705ca0b8454d8f091e4e3f5418789391102221446791af11b6115422986531e7601dc2578e1d0c02104479b408981160324047809100523c6c38982bc8053073442282d90fa626342238877005226aa028c441087e13841c4851080532634223802901b610fc1c4838f099602144d140298e1e0734422887701921f840608011001e000c045808f00a20af4014848f0936125c7928f1901123c1c3b28e1700ee2014459916d24ea4d1c791828b1e1d0226045808f1e3a02347778f2106863b0c0f58ef90c4218144f5825d151500a6014808901c101460e6884510ee07840e6884505b21f4c4c6809101161d6c02884a313bd014606481cd108a022c0478f21131a))))) (q (q (q (ReplayFast.packedGroup 6 0x7362e481cc9ac71e846b1519180ca4da24e0c7d3138145f6031917c88e3018c9c0446f88e21f8423749ab8d0e46449a3496b840a557a4aec17b135643844ae8015000a25aa88ec08d255542ae1f285850835287e18e80e08b274474acc87cf0b262ff41b68b6b215617cc50f4593a23a56642c98c1b264717243774593a23a56643e78c350b2630a42f8857d0c451f3e2e095868b272ff43e785d709a2562c2c98c550ad21f5c88e932309f604ac0998b6b0b9a07ec0db94aea64723949918bfc8f9f13442c98c552b1615a43eb9599223a42ac5b5813320e5164e2c987ce943f287c50e8bfd06da0dac5b5822917751f3eacc958b223a189431185c10b9217342eb85f1186a306c5b58c2909ae157409984fb11ba23d42d181bf17f915fe2bf87ceab33287c50e909cab2b162430f558bab162bc488e8a1f143a565c2ca84b72b29565e40d849501c2042c1bb559581c204145415593a45a1cec363921b0ed5563e33394271dc9562e578958b1036447450f8a1d0b2a563aac8c12b0355563e1bb8623150617ccac6c10301c1562e88e87eb0485513608491b6a7cf1f5c1b6893ca2431cf4070511d84562dac1188af10466084450f8a1d01c22ff42f991210f261e243dd87b31852447462a52db885e16da88ec56306da513460d8133223a4b6c61a88e70b8216e442493e6a89b287c50e85c90fc64274468512184562dac5fe836d0fae287450f823301c217cc1188af1042207043f68c530e8a126c24a9121008a18742dd8557186a44742c48c1aa23b134c09984fb223a25b2890cc4d0b92186460d912118aa15a4a2686bb1fed56262c693b0ab0f17b43105585892a1fb2ac1c6ff21621aca23ac093013211d2ac0c095013216f2abfc7930f2a04a2abec0f901750ec631e83b10ccd55d62e39574a8ef51dc0fc557b8d461e72abcc22b1aa155de26984fcaaeb21b40705573844e0ddaab8c4e109ca2252ab7c63f04ce19a2ab6c20103fa0464945556b80b6055216bc2ab05ad45462f4923c827f454409f55698762138c28855678e6a1bfa587c7bd161d4aa638792a8aac70264ab15539839254e23b1c2ab06c1011e0238762a74f4e9c0c581791c8d559608f816caac70e2401b4bc586de0da45e2556182ca003448a555f82220592aaec31f05ed556e24f8554aab30da492c5557872a10f27eec06b02463f740b955558a4a4aaaaa9c5c709de072486f9551a94e16f286fc5c72a7e16e421f81c921bd5066a8a9419197d553e197907eaa9b048c3ce554b89ce54faaa4c5d72a7d551e2e89099006e05142864ef5816a3bd2aa2c56517e101d60338074aa87046c08e879c8443088407055418ba61a82a9fc5c70b6d54f6197832d17ed54ee0908550815702ac0fe42298452038405589beaa7313bc2dc55378b9a1f8aa9ac0ab063a0bcaa99c49d083554c62b18b18aa5f335c5a4855d19d554b6015951eaa5705b42a85529a4da07eaa93c25d17d1549631586ea85d7131c17555238b2a485aa90c71b0fc54cb62be932caa3f00740aa9474aa3b09745f654ada95a255aa8dc0872a33165420e47b5a9960b72368c7b50b261b443e75517a29e032a90fc4bb243d545626984d719750b2e35b871f0595130e26184b301c1544e2e8850ca6134c24850551186aa3092a87c35518612c4e2b58b12aa1b157c659550b86a62cfa558c1491561542612e836f24d24a8aa83c35506b22b92a37c7d328dd4ede3de879d0c87190c9db52318e220ecc91846458c8a0a0c357545b8736516aa82c3ad0a21540e46d8856aa03534c8e354ff88d61f8a657c55f0aca32ba5e9c55f0aca2f4a92bc90f24ad53f62bb915ea7bb1c449ee54fb825645be2c2916ea9f313a43219422a9ef0e848ff93c4953b161454e54f5810e1062a79ce2f036953c639d922d0ed6486c3b442d18bf61fb2165c2cb127a255c87c894912621d5416294ce85970b444a4891912664c1c16594ce953b021c54e54ef86aa30a2a76c25d17bd4dd63e99374a9d70c9c265876ea15b1f1c8569306a9d315a42ad8b1ca9cf107c7d954e58f620cb443d54e39e3a4f12a23c4d7288d538698c92a2a88f511c2d154df9fde114206ac0d5122d537641089050bc5536e1b788aca9b3246c06554d78ab251faa6ac32d0f622502a69c1b703f50aa635a82a8a9a315648b052b38ac24acc84a4a3789524a0a168c62b0eaa0b1c1688a37299f18ac37654cd8fa6436c85754cb90f2248267bc7d50fa633da678c7d50fa633c2974c9510c564ba21eec3dd073153261d9945ea98f17e421785baa88f511c29654c58bf60f842a654c3893217f2a60c49b267a1112900c4b1240152fe98486eaa97b01bc95e54bb87c21d1aa55d4ab292152e62128450a6eb4dd445654b78ee20a4c20b541b8742506aa5ac05302a9292638a8a48a277107c89d54b389d20f7c1cc501fa03e1682a58c48f088152be85a9490a95b23d42d154ab91f223849cd4ca18faa1f4c650548fa91e015c0ff510389ae17648814947877a19aa491c68b1246251aa54c35518a5529e24c843ea94b0d5460954a38fa624f2a50c6392931464e3879192a5fb04d497e549f8e7a12e43b4549d87ca106aa4dc6390cd552661f29152a92f088c83851e58e1e4792a4ac70f0cdd524e46688e2a923134c2d1548f83f607fc07d80baa91b134c850548b8eee) (q (ReplayFast.packedGroup 6 0x3e341ea95bd8022005c87955bba6f216f42dc866b2b730e24a5351ef891a120430449758e1e47ba42fc70912e91a3635d868c8fe71fcc42f55b78e260bc2adac4331e9956ce2e085ed0b7156c608b816ea4ab17ac92a85b6ab2f08c42f895970c454d96077936500ed56be2ec860aab5b4e4c5e855ab80ba489c13855a988f612b2ad1c0e10996021420d559b80ba09c2ac8c5c9098e40aaa8cc08721554ee635e92bfa57e1dd43b990d0a74b131ca8c5399aaca15529bcc7970b7216f41cb94a697ab126421e4ad797aa2b6c2b28ad6a6af2f6c5f1856715bd2f562b5856917a9490e2248752a473173c23b5219a132142a54bc6d505491ce654b87390df9484e36a82a0a3df0c9436c876aa3c310ec2db518d89d6154236dc6d30db6422e84b829ca08703dc23f9144a07b18ac48e89372b36195a6cacd950dd540ee02e95629fcb17dcaa545a3a232168a7d8c7d704260db49414f6b9c5e12442a54f1181ee484a6e3c06123c12ae607b830f095a236c44243a588920e92559c34b24192a16244823e949b147c11f4a3d820a01a490c4a1589060e041e94257857a0aec12b86fc941f047c9cc49f3841a422a4eac7090dba3f924dcc70d0dba46324bac63b0dfd1f3639b876a8d0335ec34080df1f6226e43e687a312ea371c4ea837113e6283c38387370fc61fb42e185fc941f283c6bd8fb113721f343d189751b8e27541b889f300da01a400d80271572285414d82a30dba09c438683770fc608442e185cf147a2a1452687d70bb22a862549124942b3ec44ba8ab91af626e43e68dc713aa0dc44f98a1514531c2431d8a238dba48e250acfb112ea0c5c00d80d91af626e43e68dc7016e0c1c507868113aa0dc44f980df00da01a40138aa126f209c415086b5257625243aa87590e3a12a43f68a4d0bfa0ecc42249f380da01a400d8027156628544f98a2314522a841388f6b27f928a655987d3115a442c514832d00da01ac03486dd054209641a3812b1ae30dd40d54a2380da01a400d802724860a6a50acab300da01a418b829b0546096413586b521f22a824bacfb113721f346bd8681141e0d544ba4a038e6e1bfa4bac7a90abe25d24ffc5c3277125d6037806b00d21644ad181b3144608444ba89671226184425189ff076610524dccd7114e91f367d88d7b0d02283c8f787cd0f520d5450189b911ca568c4b38a2312eb1f1c4ba86b50d7a4d5c50a47cd94ce1f34514924b065a239c4488f11068e0da451e4f1180da01a47884fb18b1635ea6e3c06b00d2371a6bdcd7b1f620d4c9d24fb1a26e28a27d6c80b23a53dae35a82a09e23096414d82a10dba0c5c9bc4a1d8366053a503c48b047226aa4fcc5d120851a063f486808dd3097406546818d02283c3dc87bb1ed625d44af889f1e221e4c3748a070b8e16e40db8a1906aa27e2503c6e90f7225d44b389130f2601ac03480250036072c2dc85c30c16055c108835506b206ac4c34841837e471a374c7b912ea257c3f3884106aa1f5447b889f0f4a1e4450389f909ae4254197955912a6107c37482a70e0a28727b5ca0f0abe35c2788ca0f0d021eec2eb87b91af635c42af85d912ea257c46f8355141626e4501879300d601a401285c30b72072c6e3c223029216440d64ab18ba22ac26bdc35506b2261a50cc32f06d20d8a4bac975143135c61aa8a0695571b943a349ff944612a44ff49b980d601a4925812b027606ac11189b892eb3c3c1aa95a3144521061aa8a0a8d0321043f486808c1f0e6c92584150256128c30781ac90831eec4209137145235c453a91ef14ce1e945078aab0fd225d26b8ca7523de299c0358025003626bc0aa859902c204d47a84aab89a21f3492588dd11d20d2c29749758d02210489b87bb14ea283c6e385d9150a176c2ee87b9155647bc533879300de01b40358069004a006c81d8fad1cea1664ad187e7157240f439289751e221f347b5815703de07dc2dc47cd80d601a4ad44681908244dc3dd8a751b8e28a419687b91556299c26887a50a4a35ec3f3806d00d635c47d886810f9a0d426bdc7b9155628a453384d100d61a1c34187e71af628f4a6a904f86d222b26e3c7bb108244dc53a91ef141e28a453384d10f4a1ee455595ab11d614b4294890d065a182cac888dd06961e940368dc70ffa1a043f3904eab23084488789af00d601a4ac8924aab57443c4d7806b00d2237c92595a9825604ec4ea82230355559eab3860890831eec3c98a0f01be0364037806b00d21ecc53a8a29065a0d4c4d78591150606c44018211044604ac52689d52b52210448695a3099a1834308851d0a363ef2420c37100da01a4420888903d20d1c050825913e60c5c14d55a980de01a425184a908361b8455c55a78772464a50cc35514312a3e0ab81b0941f44dc5078a8eab4b139c2fb8554ab4701b403483250dc20a8aad0c5912add567e3eb832f0ff956761ba82a2a4fb49f403b480190021f1aacdd4cf04b20a9c17855998e260c7c3b5558b81720bdaac3c39b082955be1dc922eaacf0e6c2518416aabf0ee450951ef8a2a29645338559151d268e3ee91ee92f30bf44d1496b869625e23dbc17712d515fe3db857eaa831c1cab35539816a5502a63c5c5298d4e06370915aa463173c91851478e2a451a422c70b108945462e09150a6d3171ca9c52ab8e2e55ba917c5c3245d) (ReplayFast.packedGroup 6 0x88408387711751578e3ef879f040204341938ba8abc31e843cf87a30fba015c07e83c70ee202b45d449c98aae04ac3ef87a10f3e1e8c6698aad174a13dc070929b0442080405480ad19fe272407f83c71bd1577e8fc8087025615140d854f3a9e6298e3cf87a32bbe1adc53155df8f3e1e8c09d8cd2abbb1f7c3d087a30fba007404c95db88e60f1a8fcc0870d6a04ac3c4878d0a96106c24991f8a9e72e9435b8ba8a71b021caea86b50aae04ac3c587890f1a4e341f290ab0a9612548fcd5d702561e7c8fc813b29e5575e3ef94750442575aa79c9d929e547e63cf87a314d638bc8fc55d78fbe51d410080f901c157562ab812b0f3e1e8c3e28cbb026a04ec5938b91010e574e11181b4ab931f7425c8769093e106a8b9c7df0fba131c9639173242d43563c487dd0f1a036c1f084b921aa152aacac4cb0ee1564e09a8b48aafb1e7c09a8b42996b1f7c11080e101fa080207cc0ff01f2106a5c7c7a3171e04ec65a4a558f3e1e8c53c856514a955063cf87a3213633aa529c7a3171a04ec65849c38f46294c09d89c286cf0cbc1558366a4871c7c9218f14a647190496bc73f0dfd40f6183903c90cb1e8c43252458b7e216c2aa522ba8ce48aa1cac3950b5e11127a6c1591e990b5e1b582d6a4571b4c59b51a1a34228c290cc641243147ee1f291faa4330f9439f91fb8daa454a888c73f0d5143061aa8aeaa063014c05f4ff584d61c5c3344feb820208d27f3c5cf077e142a363c73b0d8e1c3cac987689f3b12849534f9b894212646c04f5d8f721cfc3554f4589ce555a74fc06100c6019c7204e398412080c71c4e9d81de1d44ae54e5b8fc207f2231c46323ad395635e8b9c9c8f1e8c2e187e295931f841794a1d8ba24862026c04d2af90356269862b0742195421280d493a7016c28549cba6ce134488849c589ae4bfa4d5c6412a811d7e3af93ce93531c54337499988b6014c8e148f1823204742dc482b8ba2144240bc097289920563ef81fa8ddf19fc5a1459f8e1251122b9c67f2b7d15b624582e68a0b173c28944239d8e3b0476481df891608e41bd89aa834f2a9412e89f6808757240218507034e077c0be818f0326391a19cc11502c9077e19c85ff03be039c10f8851235e069c10885c90086141c31295c9077210041f58815036613c42ff821f10a223c421182110b92485c8ca86250a0a4c0c2b689a9213915b698184f10bfe108c10885c90c4a15b44cc909c8adb1af435b85731d3a4bec753450595922b3c35e90c715a1108e7248eb50ada3a8219cc5ff03be039c10f8851235e069c2e482110086141c30f86252b92026c3d18459218251ac2f485b303fa0ce456290311592485c20083eb0fa220545678ad10d7a392475a851f1d411086aa1814e867308440218507034e57240d941a78b92084402185070c3e18940ef80e72b9217fc0358117034e087c4289195235e0ce404c90c10bd2108219cc5c90a0e045c03585050672083cac08421a3f605ba19cc5c90a0e18941f5806b0b92141c312861f09461e8c1bb83072436205c915930313a627141dc84010fa21f5440a89cb13b21af47558e5b1d423ad48e283810906167c3e1833f067249141ea41a78422045c0ba84208087069c0c48042830f3a7c2ce8e988087039cae481df013655e40d384f10bfe010c0c382112ba6087c428882b10e216242e486250c3e108c50e8e36830f17fc07381a703be061c10f8851235e20520d3c2110b92069c3774e2589324d020d3d5c903be026cabc82112ba638942e4803b2b2a39541088613143a108c7a88f450322069a72ac20502f6497a712d311042239543098a1d1c4a0fac7164e558b925652712ce331c4605fc28f8ac4943b4c442e486130a1a13940b744238b92108a479c2550575118e8ec830a8847187c233850c88434b5c0b741df84220ddc2ff80e72b92077c02d8507143a389499195d908c61724108861f092607640ea87a3102e042c1dc840107d6108401d88151016395421188f309e23d747cd95d51f393d76aeb928d1fe602647f58f330cf21fac7fa4e558422108c7f395d71f2d10862108e531c82025408c806b23f6053a50ec1d502ea40cc7ae44218b92084430f8493021617fc3e884210847025408c928d1439108672d8e591c6e575c94687c5117202644c88abd151229445528e550842108c35b83d49c4b4c8c10881df0a0e016c0ea95c90bfe13c40ad8e25023228722b6c51f0ad93896102815b00b607640738f5d1c4a087442891af11e220542b6851f07d6394aaecc5c91309575e27888f30ada14540fa55d58f8a15ca7aec1d903aa05d40a781171eba389297dc38109060f527aec19102fe38da712c0e71cb23e6c01d820502f620bc10e41df83be14062c493c283bf084407395c92ba64c440ef81d903aa026c2e485ff0a02139430f84671c4a3d7401d819123a6202c429938502de4beaae9c58d036957460918172a8d7123ca35532384224c8aae7c0a115bd4d7e0c482111e8e4d7aae6c2ff0fe505de7628ebf24b63b0a021c111008504fe01a80332b99010e102817703be010c09f821cab9b0cdc1c55145811e0be41629144ab970be418955c98b92084420184070c4953fe02b94ff0175571e08f816ea1d7013c87555c5809e0552ae1c497071e0fa2ae0c67b2692219c49786bea6a719fc9a983d4ab7f))) (q (ReplayFast.packedGroup 6 0xd041a1813b09520a94151881115a2437458680a5048e0e6c0f080891ab5044669381111ad91a2e065868b04b209cc14d555b86b21e8caa0cae502762b02a83c4310df947668ec8978a7e70d5462251bf8f121e348df53a58fba025c04982f300012e3e3ee92d90001270e98a800090ef4e9443b8585171d21de9d28223045a0dd40548dfd1bbe270c9f980f702561e243c680871a6e06c44db8877101a220c4bc94a59c16434c07083e10a954fce5c793a586ea02a43d0943506b20d041a18355274a2a6e3ee8a9aa74b4ee457951558276541a8a7c353183d436e6938dab1ada03c4088c877022241f68aa81669a2b04d468a4b8f8f462e3a68ac79f164e088c5314b8f86aa304c09d822316c52cc61aa8ae6965f0fe42aa4b29aab61fb258ecd27082236ba4c9c5b30bf9260607880ef1bb920a608881668d1b126425086fc815302a42ab87df0f421e243c6868d171e13dc09a907d0aca2ca44148b1f165e152c9d2861c90532ca45c780a90d1a260427b813520fa15942ab87df10522c744c9909d0c3920a62ab87df0f121e342a58829274a345430e8cb316612ca65c780a90d1a13dc09a907d0aca2ca486d85f124562cc286dc68d171e02a427b81350f422c7c57d87d706d20d0c86e4b298d1a2e3c05484f7026a41f42b287a116522c7c57d87d719652ca63d085f10bee2cbc59487d5196541f62ab87a10f3e2cfc5938829168618a432a891d14662c0a659c341068632be9f988ac971f0634346879f0f46541c58d4a558dc20c6c2da4a538456187a438d14f0ca920a636a907c8d1b155c09580872ba606c40da89c3046208b43468a55105221c44938b8f14a521c63ee86d5051e0a2c84b82f1251a21c41424b8f8f46298c2b294a494ab04ac2ab8087136e06c2414c557010e04acae989c3036a06c434688290daa08b411887a10f121e8c3c680e114aa0a6c86d841507360174657838909320f1c2a5842f171d32be043812b0aae06d411695d3138606c4070868d10521b543ef878d195e21b493685bc995f021c2ab868d0256574c0d881b5046208b486d84150736270c07087890f1a2e3c2fd854a971f1e8c05487a114a6298c5c78565195e2dfc65987d506e245ca86dc55713861e241c28e2f0fd929560958557010e0dd40da48718fbe1e843c487a30fba1e340108031006a02dc0b9854b10e21264aed841490531e843d1841908360a84151805d062e09c4ad5802d24011a360958557010e06d486d959d0152436c68d83c90256155c04381b5045a08c4ae989c3105209cc4938a5314aa1a341f180e0924f021c0da822d03622724af0468d8f421e8caa08a5314c62e3c2b287c316fe32cc1b8862912a2249c34650db87ea0fbc36a812b0aae021c0da82312ba6270c41480a90fbe1e843d187dd2baa550452995c314c62e3c2b2846d16fe32cc64b83710c520d0c25486571a2e436aaeac12b0aae021c0da822d03620f84af055c9a42201e222fc45f078d03e620c841b01f211962328f3ca9e71514ae153a587d60fd46f6529b8f421e7c09d8ba0a2e718a49764d159a360fbc68a50d58f3e28cc6394f9d81e247424e1d1f913853dae01795dc9053155c3ef87dd1052021c37092c7098e485c9d295c90c3a106c3b4838700de3e747af95dc94c71e7c3d18cbb02762e4252cc5fb0381271e5cd813b199121c68fc87890f1a3dac07048298152298c0ba855702561f7c04386e12b9234ec01e8079100e20a452c8095012651d44b48d851ab6076c4388565138d29662ab879f0f46038486a8a5914e9298e3708a62962704ec5cd40a9abaa02a42ab91f90d6a41f44c08b132bce155c4c08a6321ab47e486a80e0998717bc94d4b138d6a155c3d08b130ad2330c8b994f31672358e35d8b3c998715a42b295e90d722cba589c6b50aae1e843d18d6322e6330c35c8b131981330e661856b162957b612e8b3eabd71e7c3d18b1b02622e2aaf4c5650ad22cc2af3c7a10f3e1e8cabe95deabcb04d45c554f39ac61af435c94f2930304ac3ef87a328ea2602af1c5650ad22cd2aefcccf2baf335c35b8cd2aafb1e843cf957d026a2d2435b8b3eab472b445c58567173553ce2b48b40a71b05b48a9c031050941f68fc87a10f161e243d1878d07ca1aa42a8854b094205b44db801f00660384042841b083248041e340a98aae1ad4aea808713921f140544d638f421e8c6b18ccb8d761af46654d638f421e8c668cccd0d723342531c7dd099641f24e4c7890f1a0f842a58493083502a64b480870aae57548fc86b502561f7c3d0879f0f462724667813b1742088410095d701c20f7c07f80ad01520f1c20e49c992d2021c2ab95d523f204ac6b1915313920f9453181ac92d304ac3ef879f0f4651d44b48a6a94c71ad43cf80e1044253aca7949c98aae454c1f083df07ca47e435a8545136e272407094eb14c5454e04391f90d6a04ac3c587890f3e1e342a8854b0836124caeb9153136e568ca794d638aae57548fc938d1ac547e63c4878d00d601bc2a84d638d6a155c09587890fba1e348fc849f07be577c2a789c903aa298c6b18771064e57864db80e09ac71e7c3d183eb099612f40708d6314d527262ab86b502561f7c3cf89c90d6e578c07095e1021203fc265820117515786af180872bc21072af1c7df0f3e51d44ec55e18f3e1f7407095e12bc6) (q (ReplayFast.packedGroup 6 0x1094746874d1d590b3e04c8095059e16ea4b4c7b90c824442493c0991d52249c2c481cd1d4e146c53c492794a22af406e80d701322a4c26684a91d490f2e5358aa5013200bc00e8a51078e0e842128e92859f037406b802f003a17044c885c5099a0f1c20b4187859e505c35a83cb0fc2025472980990f72249c4b48187151125a604b8e8301323a6475186a90dce190455b49278f72026404a85bb0b7a1e5c3f586a887970b3ca0b8aa5012e3a0c04c8e99012a0f2c55b86e71d4625bc544899114d61fac2dd85c514a225a4493496f812a394c04c81878fd6061a2c1c09901264c74544842512fa2942167c583282e024c70d80971d06026474c86b5154a1adc55e8dcd156e0b3c7488417089a12f452842cf8132024c1cd896914aa0ecc25e871113ee29ac20d9395059e155ca058a8892d300bc00e8a51078e10944c88a88924f0e8474848b189ce16fa2c1c6b5155a432401585970b06267c0b78a6f1c82058450d43c38e2a0f0a43bc6e10b6921ce01a8033066d20ee38a8666905f1f4c26b842529aa24d43754829828605ac2bd81b08fe717447ac47b78b9e0efc9c791468ddf50cc85746b3885e17ac2db46af812e026403943c58e2e0f1453d462d85ea03f405c41138c7e099c8a341118bee4ad2054c0a9022604441a083430c5a0d54a7d87a120e230949dc8c2a8cfb20bc10f462d82260ddc0888113025618b414981ab29f6298c93688148c5b0d0c088811302561f7c31681fb22de298a316c79f22de30b493681ab1ada0a341a58d9c88530e8485743a3851e1aca19ec5fb171e0382088c33d06b2044c0888376873f1c743f64111867a044c054878b0f120d0c1aa8111073e2c746d78d271b660a3421486bd0d720e8c1fd86ae88531e84a1a439f8f420a4c14a8d3b286a1af48388af28223044419e835502260e7c14a862c822300f4038833d06aa0d0c08980a91b0e36bc6d5842901da4ebc6be81111016571c29a88531b6218be3028207043918b601e8d9908524ebc6c28805105a20a4ab28d78873f0cf41aa839f2ab50e8e8388b40873f01c419e83550686044c0958815073e0a1cab290da873f044c09587df0402075435a803d00e20cf41aa80a90f420a841748089006208dc1248079100a20b48b68829073e36246e08d6f24be473c1038dc4873f483413c8d8b019e497a19ec113015204ac3ef87a10f3e1e8c1d18b1b167e26c44d6834106860cf468a813d025e080404d8877060e22c4377867d01da18bc6d582e915be022411b824704920a5416e8dbf1b9e474c7008873100a246c3f7839f0c591bbe3c587890f3e0a4c14682991b5e36746d983fb0d5e1bbc6d2467d860e04ac3ef879f1a2a080404d87a3163604bc09e87a1167e344469382e915be022411b824704920a5416e8d291a5634ec43982ff123641ac316839f0c9e1fcc33e89408c5b0bfc3cf87a1167e18b432c86750fe518be08983a30f3e0d041a187a3163604f4097812b0fbe34541008877116203d409587df0f3e345410087a3163604bc09e89ad13621e8459f8b270152474c402882d0f6e18bc1cf83a124fa2c3411b9263265a022459b8daf1ada181429a8db08c5f04ac3cf8d150c5a0c1c3ef820101361e8c58d812f027a26b44d887a1167e49f4317892715be0c6c93182e9107636bc2be8dde8c5b0c1c3ef820101361e7c3d08b3f0f460de4316892715be498c17480b1078e368a493c2dd29961962458c30701361e7c4d689b10f422cfc3d18b1b1b26361c14982e91a4a2b7c04480f105ba08dc439927d123618b41cf865890ef044c1bb43a38226062c0c48d2506864b946c34113815221dc089896f1a2a0d04108879f04560e8c6fe8d17082234d40c59283166d0e8e43b896f1a2a089c1158375135e02a408988b1124e0d0c1a0883b0d6a25a43d0879f1baa0fe420884050746299c59f8ddf21f22d1c21880e094cf1e7c3d18353026a307a4d7c79f0f4626bc09a8a66874721dc493896f10761f7c3cf87dd08da377c0c58d2f1a660e8c6984ddf966e12a45864dd58f121e346ef91f90e9e529268ac79f2bd604d453ac13b15a125be49388770f3e1e8c4b78cd70276088c5d4496f91621614054837510ee22c44b48dfd1bbe47e43a78e0b045a434c070849f237d249e1ba8a9a9163044c35a887712d20dd43d0878b0f3e1e8c3ee8cbb19ca298c53a813506820d0c59390f919d222c439c822091631e7c43b83430f4233940898ceb0daa339c065891d21a9044e43b879f0f46044c68a8cba82270dd43ee87710256044c458858523f2249a458c8b110ee0dd410880a90f421e7c3d1883b12de3774696803d03162cfc58d86b72afa26341f28dd692df1d446fe8d1712dd22c643b8211015222c46fe8d170b0a25be2be879f0f460d049418b37026a3322458c08710ee0dd4054883b0ea21d2c6f38ddf020201a443b896906ea1f7c3ee83fb080e375c070849b08da37646ea83a388fa1e7c024837b07a622d44588449161a04d41d1483b8f3e1e8cac98cd6822721dc4b483750152381c6f18e010b0a15f49d6806902020fec2038df51bda0dec23e83d3046a22d445d81d51076204444180471ab607b46c28979022638444b78e0d01c2082c24d81c50b3a37ea9d6cde31c0203dc68d87dd0ee21e843cf87a31a7600f40c593ad167e2c6c5a48b37100e) (ReplayFast.packedGroup 6 0x74016831a83bb41bc4b641d9851210620c3c0d70056061c2c182a9152607640ee8a8913220b5c22882350b8e547a228c9b3132229ac2b38093012a14240fc845104262762284c991005600740aa4451812602540fc8f610266276216bc991013202542cc85310a6616fa0eec2a90b0607640ee8a4106d2276454987d51366037406b8099012e11442848307062e27dc155895112b621d447282d725fa069c53585d1064a26bc55e8a51099a1094254905c8a130aa40ee89d914820da419787d50126025c0008ac905de51d412c812b10dd1146154868e8657024c04b824483bb0aa40ec89b30b062a4c10980d703aa08d40ee81d5136600ac00e8095029e04c47ab41dd837e29020ecc2a90da22adc0ee80dd01ae160c0ec89c309990c6e18d827083bb0cac2c882a908a217444ec87e103b229442c18a9313222a243ea80990126025435a84250a1214ac1cd83b9154a18ac2ef86eb0e3a1da455e84a91e5e3fa40ee8f348bbf024c04b89351272246c46792a308aa096405082f513ed14ae4c88a891526037404c809322f229e42fe85d920f6421c2278f388a130cac2c884510d6a142483a44518d6a061c2c182a9065607642288a5113222a2454980990b2214ac2eb85d914f21eec26f915f0da242948ac8ab7084a403c8068603210914ae154832b0a561ad40c3858303b21144528899115121f545498677157a177c212868f8da22ada33bc76713222a2421285910a561f544ab895b217224c446784cf0f022ac428586eb13b20e6c38e84550ed2028438989f68bbf264406e80990952421c2fe8f2f07365192295c093012a0dc454a89d888a329444c88a891526037406b802f012e13341f583f307ee5194a2f850b104e29e44ec84cf1356176455b8371217107662c1832b132203740ec834d0bf9076619584510946173c2c182a91526264454487d5030e0264049801d005a02541f5867729921a844d78a7913b2176413881a706e2449478581d91fad114604c8093076611ba195c1750552160c0c38099012a29ac368832b08a214ac54485c50b7514ae1548a6b0d1e14ac154818712220f945528aad0d6e4e0455e452b8132024c347846f0736134c2c182a91526061c1e48a7907da0fc42ac85d926ce272c75994ab1e8223743d8803b01ca23a42ef852a8d1f0aa43688ab70fa6160c5498187012e128c1f9867714f215642ec947b0c12419c486893d06ba290233bc7bb0da2061c06e83e5097a1d1c3f64451956e1f4c1e480dd005e2944228871d0cee0fa455692e70c622a2426984250dd624d449b892514561ebc42583490d1d19de52887d31526037406b8099012a48b455e84cd095219dc54492e70b7e1c842dd8a79099e27643f0855914820db4964839b0742284c5524677813219da228d1f708a119de212908707ca176453c445181ba00bc95a83e886570aa43688ab70fa629ac0ba818701ba00bc01686b50bae1f241f48aad0a8614f497385450c622a2426987eb170629442128a7b0b4219dc33d871f0e4e1ca447c88fb157a2504466832b08a21f74387864a88a3037401783e90a2a026404a87690ed6128c1fb83eb08a2114c1d08aa50cde0a1c7ec8e771f5e039488e4b8385521f243f58aad0d6a2c7455e86b7154a0ed438a866f04d6000258ec4bd0e221da253dc425297e1682488c09901260ed423747c98bae0aa43688ab714d6160c54981870d6a1f2453d871d0e762af43e983c907ca3c1c53c8a510ab212a4304890d121e244446f8933127a23b43ff9367256e1d5c1cd86ed058e284c38b89f694f7175c3e98a9314f62af41f28f0714f229442ac84a90c12243446f893d26ce0e6c5098a410e2e0dac4fb4a7ba84a1c3c1f587688f93175c15486d1156e1f4c53585831526061c1e48aa50c560f9453c855909a2290451587b1066247f2368c2a90d5e37345528abd0d6e29ec55642a9830e037401786b505521f241f44583830e037401786b50b0615fc36883e894cf1c6485d458394ce160c53dc73f1435160e55b8a7b14f24c74544930313b2135c5158a41000206fc1b6931f0b0644642d345838b06109438c8a5094f7299c1f2818694df0c949634a67830e037401783e90d6a299c19284c70afa4b1c3f083d094cf061c06e802f07d22ab455e86b7154a1abc531c7471035286e04c809726851e563ca87990d5125be05084569207024c04b92f2830f270c48186b5030e01c4a0b8a5513b20dc450d8375054a09641188001030e01c406e80d70126025c35a896f05e61c3438c8aa5156e2944266937514d6164420d4a558446286e4938376935f1c541da8474935b19fc7514187924e061a4cfc71701262e0a4bec7171705061e0c3800112df024c04b9316830f061c0438903a82e240a493c3170001240e4d9835314550b3e75f86531d8d061e1678187005a0a1404c8097120625f47388e7712de39fc24183810cf20c043998927127d25f633f94171559240e35a89030cfe4dbc5564903805a0a1448189b71c79240e016828512061fac73d4903812a393c10480991cee0e0424185250b3a179c481919507a525be73886e71cfd249e8ca83d48797227450c42cf8d6a25a49b78ab7030e024c04b8001262a2af418b82f315921c64528896f0fd60b3c5448425124e0f2a4b7ca510d6a25a455b87b90132025435493791512)))) (q (q (ReplayFast.packedGroup 6 0x3e2c3388259100a2034407916d125a236c2988ec10d4a1a6476a8ed30e961afc4da82cf23d70fb4767453184760bfc13d42518206384c0838ebd02163b3407191eb1d8209448fa828484a3038c0818e13020e3af48f58ec10a623b2412882848a63041c75e81031c2605ec102808f00c2042c76680e312ba14948eb8ed1100a2454180906e84a3038c0818e1302163b340838ebd23d63b041288253006a05ec06d8d4107d214c476791d70c0e202c4299384a3eb350423d847d08fe3b2c7648ed10a7a570a8f5c20505fe455a8eec17502f6473e0b68eb888c70be41628462a01f1454292900ea393083410582071d723aec75e889b058e384a6fec08501c637f28d6c8b3213e425c764917f8ce20f628acc47f23d544768ab8ec090671b941604015802a005c0b2883304f5446645c88bb21c245340b2801304f5444646b88d31062558286dc099030e3b2c769840f1d9a43561fe82d51d9142be034958c941f354450750a587aa48448f1508785f60bfc762920b1d8539ee73d92949edf0f5433f8f6e8a6b01a408083fb081a3b2476684111da6061c8698f56834308141018eb91d76068429a95c685ab03d4033847b01220a647628fd905aa235c8cb8207040a080c7688eb91d76047c83d8d6f210b3b3c0d091cea0f71d3c837c7eb1da90b568ca8a150a2a0b5410290678406419a16acfd900ce024423d80f5122a234c20880f508f63b3c83782d49fb30bec7ec506f88124a72163c0671d8a03dc01f8077100a22cc1638ec105f63aa476a84a109363b447659011142a0834105851520cf3ae49368eba858f3b1407b803f00ee203c46d880511660b1c3388e0b1daa128424d8ed11d962854292851b1d723b3c0cf938c858f11e407b918f1d96126c76a874f058e12ba82ec03f1e65403e0b98eb89fd3120476a4d65891235947684fd985223b027ebc2991d893dd628a8f750a3e23562088ece874b0dec0c38f571efe3b1407b87511fae126c7658b8511aa0e927ebc10100d203827c5c0f100ed230e46183d49eff028c76784071d8e0dec23e82931d7e0b3c9a98f6f851a3b027abc0a31d9e101c763837b1daa386c3a58ec505263d5a051c187020201a47b783811d964b3423e8ed50cf2028c1ec85150a3e3dd675c819d02e1028e3a5867901453dbe7b78ed50cf249d43a580a3917624b40514f6f820211f47b783d30a2a147c28d8eb91da2067425093049edf061c080806901c2465446b847d09423b443008f6306ea3b127b1c0f70ea212ba1c1cecf080e3b1a163c48b12aa463c1ec82c71d9617741c18ed09eaf19e4167927511874fc435f42e187020b84461919524e90e5624c83949e8f023c9c44f41811e02447618ecb091e4602785c40f1da61d34343848b081a3b3c3e286c3125222cc8b68f0a9e73103c76649799e6a22044bc4f358d0e122c8ca91b31e170f54759c017268d3aa607b8ea7860615b2748cec71d1b1164a354d65890611f47658ecd013228f211bc237047a0b0476148098e9a061c17d8d65090212347668ed11d1a001c51e88091c253a363a6867b05f6477413d48d985f601948798311046e08f416182bb1d851cb63a6867b01a20bec7668e1b1d9201bc24b838f11b23a348c08ec32332219c46d88a91e221cb422386e5087d23661c784970e9a154c22284470dca12b46b2890711b13a3618386b504e63a3475d82031d7a04041514e8d8b663b4410682071d723af408f8e89844e072a45bc8a90e610e36766867105f60e3445b8e7b890211fc738ced51c9f1fac7684e27821a434a1c6c003001e0e32712c96b1d7137f68f18e12870711f46fe893f117e465446983d51e220dec22383831d8d37f617e874f08fa1cc2397c22d02d90e0e24c80991c4a16cc75d820304123af475c806b1c363b4c07081011bfa384a163c01105fa1d3c07b847d00ce20948fa88a90e5e0e041bd8383002203dc23e80671a86115446388cd1262254437882c70621386e4bc867905fa1d3c23e8e0d90fa22fc3984e0b9d8a0bf43a780f71bfa3b4c42e8e079176203490292749bfb0bf407b856d1d821d3c1458ebf007e202640480769bab061c3a5874d1d9a258c7624dc1890203c43a784dd23c531e684b896913d927e628689f902b1150e3e98c788a6f3d8c7b782c51ee914c629b85310f3914f629e8543227136be07691ac9b474eac1524ad795ae4d5a6ccd24915e931e63ea87d718f1362e2e9846c9b0b4a747bf4d7d9afa3e2c2268ecc9afb113c2248eca9af303c48bf8b849adf11f49dd4a9589022a526b6c0210171345e02e83c69a2b03948e4445f80a6055a02bc0570f421e8c22f4b8f80b6055a22fc38908bd2e1622495a897071e843d18021244d08d611a82f4952b03c425791e923a5206640c84ac944f055c6904a1381e2475c8e88da29353207c238801507a5267eaab843d122321cc3ce484b959604d45c245ab8b56073a3e4cbb504ba30ea3b3cf4726be389a394ce89212e39f233bc4df2845061e4e18186844b1734112952285530e6ca054187830e19dc35e82a906aa285a33bc677030d1c9e1da883a8da30ed44d4468f8fa61f6a33bc355144d184625486108bbf0dbc050813b03d1160e268855b09f5114638a84508a57018493e45098b12485a228c5cf077e11d218dc3b928c90b5e2e4858922e90aa64cf8000846b) (q (ReplayFast.packedGroup 6 0x3b0c018831d05754c5e76083031daa0bfc76180310e860b02843c3031daa125484349098fda1e4437e4901832a3b3a2f1c60108fe479c46d890909563d8c2238ed30aa60fbc2cd8ec723a2178a2f0ce130c02479c8f1847f23ce2014407890111b617842555305a79e3b0a8e8c06f0c02479c106820b040e3ae475d8ebd012a047c0ca91d1101e236c95b838f092e4a9c76293050a2a180423f91e723a22014407890111b625cc2f0c4470aa6166c2f0530587d205bc34981751b823b52469c0610c02155c23f91e7232e24548d788d323a225cc95b81750306111c2a9859b29ba14540b852f3840e4562497c67b060609ec43388a9125d4b96240848b090e3b347648ecb0132258a966c28f1da6061c966832324114b3624f872b1d9148461438ebe9c4f122c34383d4950b3b24542867905323b4a542c605040e3b241bd847d07aa465446b82e50e963b4c2088a851d9d35be04c8499215e026424c87eb1daa35bc75e8ec91d8e128c70984171c4e1a1c9084e2788fa479c0c78b449adf3b2423e91e70026041c70992091d821a1c18187fa952b242445e8ec723ce2a54764847d1ade08fc3a7851b1ce12a5630391e7152a3b4423f820705ca3d8c255874f1da6111c76a85530d26166cae185150bc52a567638607259a0ff47138e131daa01040c8874f15294b3624b806f0aae128c20e92bd810a0382713c6070422479c251806f060e0ff41f78e131d8e06448e8880f11b64adc04c8e26a56f479c2518ecb1afa11ec255427d893e42bc0c3827ca4fb061c7694423a3ce3b047648239268e219c46d80131d7a108c6b7874b08123b4a924c86722da22f440283d5001201e2913c299051a1ab290bced30e563afa906d20d24230a3c760520d8d0e41ba238c47107a5482e0bf8ecea40b478c402882d24c9479e07880f523cd47f61fa8ec8a3f3095416051f581e603bc8f3cebd0026384a8cfc2f923cd3dfe7698f759daa27ce17e89f29edf0a2c75f4f578302384a542c51b150a179448288b89e5317242884f0b83023ae263cc52507b121762468291051a3b4c76282fd0e9a03cc42e933e93e71d34189497780de061c070492f860611e439849298cf257241ec48c7893e0fa244dc0d3018a01b40c38381113619c484b828527563b0c0188ebf05f200fc7628077100a22cc1e9851502e63ae4292825121a63b4244dc0c5118e226c76248c787921ad417c8c791d85226e143905d1d7d2026083928c8e5711f401f8f8b101e236c406892d100a22fc45980f110123b543a5867924ea12b435f918f06f6115446389310e561cc41808fb2901300fc7c588051166126c2508ecb1da2463c50a851b0a4a3b3c75c8671007e3e2c4058853271a067c75e862f81e218ba163c4a305220a3c14586951c263b147948ebf007e1b047648f8b100a202c434885310120b1c2508ebd1da218be0c7862e90133b143a386e505621b1684b8ec28d8300fc34a84a307de0a2476386e51f16201443488ab05623b0c9e78ecb1afa14d623d837d08550e963a5874f1da60e0e1478ec48513127c3a3427d87fa3b4a0b4c28d05223b1470d8ed281473b2c00cc38107a9004e14480a31d9e004c1fd8ec88027028c76785351da2101c76381691d8200647698187020201a433f837b09120f548ca88d700263ae4946944d09363b347658f7f1d8a03dc3a88b8480273b0400c8ed30cfe028c76784071d8e0dec29a8ed109120f5445d914d117243841a5827d002627ca167d1811d85028e00c8ed302d2028c766818700d25132051c16900323b4c0c3810100d2028c95e8ec882d305a42038ecf00323b4c20183f11d9a028c764416980323b4c7608ed50cf60c0c16783a51d9e0e0c1498ec50f8a1b0c494916d117e09ec0b482370dca20221d2c0191da610341fd8ecd1eae3b22167cec700323b4c760867b0e961d347668ec505263afc167934910ce22f449783a51d9e14d476883f7091a3b241bd8f6e874b1f1436043839d7e0b3cae0401987fa3b241448299052e3b0475f823900323b1417d938b10ce22f46b28f75047e10247634289820201a4144828d05223afc7628ed3030e1b140708ec91136125476683a501460e0a44dc18700d23b547ab86790e9a3b34717840d091e3b447678ecb0f8a146c50a93f10d851b160348101030e03842488ecd093e3b543a5849d1da211e41ba8ec501ee11643e28601095e235c49586c505120fc4167453187e63b3222cc3fb1d9d0ade0c3867f0cf63b2495e8ed480333afc760806506963ae444d9235033a0a7475d810f02e210248cf840f011a14547638ec91d9a012c23e837b056e00620b4c0f71d9a03140718069233209fc761809706963ae48c0838509223b547858ec8801b003400781688623023c3528ec900ce1a5476980e301b6035c22c8e13020a04048578ecd1d7a3b1423e875105f20b14188830f040e221476888db034235bc7674459847609643528ec90d2a3b4c33880e301b600fc03b8f33100a201c4068ecb10d214c442c88831d8a0be416282b104c20c3c37282cf0ea20e247668459087d14c60858ecd0a6211f42408ec90d4a3b52298c1071d7a042c76680e3007e19c40478d410a623b244c6851512ee0c0476a869d0d4626d475c90678a4a393a4dac173024255324bbc06112ee419c48a4531820e3af40858ecd007e) (ReplayFast.packedGroup 6 0x10b60e38671004a4664167435f804a00ac90d42e78082479c6bc84ad1d96111c99d41c782c6047c75c8031050a059e1a58ec082c7047c75c80630622043c0b18479093a125c248849f1da23b2c7668ed5041a02448f388252356236c28e8ecf07da0fe47638ed30e962e120b1c11f02c6438440582e71c26059c76081c71d8a0d740c183ed1b7a3b1a1aed1f523c50b861f78ed2846f00c424092891da9071e17092e5038d059e1738e1302c643844058835229a0c4411b81671d8a031c17042e782c620dc46d802b00260fdc1f883fb1d7a3b347638ecf0c0e4adc54a8ec505c209f47f441678622059c03b42379b06059e003827882c7047c75c816301a2083410282091da23af475d8013024a049c70982371d82059c1738ecd252a0fd44bb8ed282cf047c75c810f0a2a14cc0c1816685cf0b847628311006635041f486710d3609fc76a88670e9e22da11bc0c3046d058e08f8eb9021e058c7ab801307f6482c75e42e1823e3ae4188810f004a00ac07090af01c6041c7098ebd02f608140b1917d21c2000c7d6423780560094070811f1d72043c0198d41041a08141048ed11d7a3aec0098e6b024a384c19383e90a2a14cc0c1907d23c5071e9968ed4823f047c75d8123024200cc012802b1a820b8476081c701c2038c1738ed5046e3b2c1ae8ec9085a3af408488091d8a0d7c1058ed10a8a0fa439686971da50d7e0158025038e03842168ebd252a0b9c76a88091d8a1d3c24080e305c23b0408f8ebb011a0d7c46c442d86ba3b2411b8ecb05ce3b54170842d090241743fa8ecd0c820fd47ae442d823e3aec101835f05ce3b540158025038e038407182e11d8201940468311006246f44838f470e6620cc761435f86ba3b2411b8ecb05ce3b541708ec1023e3aec0468121062219c433d95c31da614e487a83ef07ea0ff47678ed11d8e3b344698e1286bb0b9c76a802b004a071c07080e305c23b0408f8ebb06221a1c245835c846f0b9c76a802b004a071c07080e305c23b0408f8ebb0622121c11b8ec90d0e0d761ae8ebd040656fa1aec0e3002615b4709423785ce3b5424381c705c23b040918121062200cc6a0835d07d219c43dc879d0c821a447698dd50e6224fc8d9823704f50d761738ed5090e00ac01281c701c2038c1708ec100ca047c75d808d02420c4428a90f51da2082c2ce8821120a179a173c02b004a071c07080e305c23b04032811f1d7602340918121062200cc0188d410fce1fac3ce8ed1041607e4765848520221674410882510fa241446285e70a2a0b9c1608ec31e8e19c43a3874922120c4c76242e78dca190421688c707023b220fcc6f526ad071e1708ec103f20b9c761847900ca047c75d808d0622071c764849d092e127c7688ecb1daa082c2ce8f6d0dce209440288c51201071e1708ec103f20b9c761823d08f2019408f8ebb011a0c440878d431d663b54250849b1da23b2c1058821232e43cc41e91950d061a240e38a1506ba0d7c2904eb3847a11e408f8ebb06224d1c34388671e8e22f410593851da20e0424c8eca83f30b8408f812323ce472c7668493091e16fc0fc8e1301de03b47628ced86ea3af20fccebb23ce3b342478ecb09263b442ce84911daa004c0fc8ced081e1ab2676c0131d7a3b048f38ecd09223b243438b95042a12dc67642e788f20b84760811f1d760c44759820b04063b4475e84a1093a004c76a8ec905ce384a759c47905c23b04032811f1d76023418891bd232e20948a69195118a4d4c76a9379092e3b243438eb3270b11e41ea5379823e3aec046831108f20b847608065104a23149a9803105823b2c76a8479011a0c440328825118a465c8d791950dca24042ce8ed1093a3b243438018920311e4216838106fa3b2476383f107da384c48091e2a6a711e4018849f0942126c7648ed11d9616741c09352a6af111421f85c50b714d0e37a87e50f39472e012802b01c6479c07084951d990a068e58280a0bb048408f848d0916121c7688ec91d9643d4ae147f5806600940158479090210fc9008ecc8d3f122c0b48e131c160a3c3fa86791da50b8609181210062350414282e11d920c9e34f86a70f390b866a08123024200c4142869d1daa19c408f8ebb06220f2419392271c260b849a1820b1da212642498ecb1d9a417470542e1891600c48f380ef1d9a3b142478493051e3b2c7688ed3070216741ea82e1116a3b0c4609353906610b29a1cd410d3a489c7098ed5091619c404687f4a44f3b54245806707920234009922705223af47628ed3040603cc8de9317910627ca193cd410246048401882850d3a3b54012802b01c20c9c7098169020a3b32193c02b004a03840718d410246048401882850d3a3b542458671023e3aec04683110fea00ac01280e104063af494a92a71c150c4618883271daa00c498b873f05094cfe7669295020a3af4709817b23c541767648285050e19c49138ebf20ba384a193c2fd1d8a0c9c188931700620a141478968864f4c5c99683271da94cb60189288864f00ac01283271d96125c07082fd06463b12193c41f06224c5c0188285251219046c087050e1a0aea188d31706223b5418089ed1d850c4698b8031050a1d1498b8025005600c407082c11d860be4762832706224842193c3270e8d1a7634e957aa62f3b0417d8ec500564c5c01280e105fe))) (q (q (ReplayFast.packedGroup 6 0x15b403b8ec1100a01b443482b1059d05de0e58eba82c7058c76291f51da61d7424a840f07ea102c2008e131d923b3c763819523c60dec4028869116645b40bb8109046e3b0413f8ec3012e205c94681ad1d720344526427f821212540018ab31d7205cc9468515001a0f4a11bc06d0d2a460414587471d863afc37282b082ef3b4c0b1875d092a08dc0bb8ec0846f3b4c205840f036a3af40b18ec51c26000c8e7834b12b105de76291f50d2a0a2c3a386e5212e05da0d6c06900d605a67128e1282c73b4c205816300d201ac0368e131d7206c40c193d71d81058e493811e818b01ac0768ebd23ea3b148f38ecd018e03140718187236e258c90d81631daa3b2476888bb0cf2453400a8929000e00fc13d8ebf050e3b0200ac0030a2a146c0b7819f1d9d00160c391f51d8a479c76689631d92031c0628eb91e1600142928ed1243601b4760867f0696492413f40059e163ae40c391f51d8a479c76689631d92031c06180c5000a3b4490d806d1d8219fc00a911907a900167858eb9030e47d476291e71d9a258c76480c7000a058c63c806d0cfe3b02002c8b9117a43844079397000a01e20b1c0e323ce3b340c391f51d8a46dc76a896301c23b24247927507023b2a00cc8690032058c7614019890e006484b41658e1a0bda00cc8b30ce21a6400c8ec882c71b9c1c182b11edd057e1039010824f0fd4769818712c60a8a08fc10b236d003604c81871d963b4c24191fc8007350401981631d92059475d8125024e000c23c848b0912120c76a8ed11d9616cc9a184448007003476881ad02c63b2408f8eb900063b040068ed10622057c1028ebd00261fac709856d1da9057e08f8eb900063b041a5800d1da241bc0018ec102c63b2408f8eb900c60c44343815f232e46548d9828082bf058c76480031d821a1c38e800d1da2059475d8033011e024451a8ec31d9612642d984450df63c62001c1651d76049c09280311a8216740018237001a3b440d681631d92047c75c81691c2625740af8ebc885b06048f1415f82d2384c0b18ec9004a00ac7058287051e485c9534003846e003476881ad02ca3aec0b18ec9023e3ae418885150a3e3b3c001815f085a3b540b48e1302f63af430a85211d96024434f442d82ca3aec0938125006235042164003846e059475d8127024a00c46a080031c2605a42ceced5085b1a74142416982c605a4764400382c63b2408f8eb90a2a08dc0068ed1035a0c440188003085a081475e87eb1daa0dd470545218932264a001c00d1da2059475d80330122000c76591d3093216cc21e880f0bfa111c46d9206885b018c4129215117a0024142867112a908de0068ed1035a059475d81631d92047c75c8063062200940158ecd1c5e124c75e80e1040a0414709817b046e145428f8ecf0c2617f42d98ecb01222454402933e846f058c764831100e906b6012802b01c6479c07084931d9900360b28ebb0bae00c40068ec1050a350409381250d3a47da0b3c28f1da500360b381631d9208dc76a8687023e3ae410685250622043c0d6800d235508de11b8ec50a4233b48e5811f1d7208340b18ec90a4a0c44087859c846f047c75c820d02c63b242928311021e47d411b8e1300263af42168ed50a4216760be881e8a4300c404780911d860d7c765442da3ea047c75c820d02c63b24292831107b71a1c0e34237a3ea08da1afc6f9058108de08f8eb9062208348ab41c79f1a56f41ed4165846e071c76a81651d82047c75c8209062200ac8e5835f215e455c709435f838e3b5408f8eb9041202340b18ec900c60c4423c849b094220947658ed1117a0e0429283d2846f047c75c81651d820d2c76281651d82058c764811f1d720094015823708f211f46b280e1252a384c4ac8ebc846f3b148fa81c71daa047c75c8209011a058c7648311021e419c8d541c782c63b240b28ec10d0e047c75c81c7069606b20e3c11f1d720594760834b02c63b24245811f1d720824188808d00c6209445e91bd229a05947608687050106b60b18ec9023e3ae408780250056038c8f380e11d9a124c2478ed113063b2a0b2d153036e06b408f8eb9041202340b18ec900c60c440e38ed502ca489c245828b1c26245475f88050302475a0e3c1c71d9a06dc0d6811f1d72082404681631d92018c188802500561254070933f100a24542448e4e838f071c76281b7035a047c75c8209011a058c7648063062211f434f91bd1daa220c34a8ed30ea20c4a0e3c1b7035a047c75c8209011a058c7648311038e3b34143869f051a3afc76a92cd1c25071e0db81ad011a058c764811f1d720c44012802b0216486c8db80e11da2059423c9555081e0dd43b341ad82c6047c8fa91cb1d8a0a3c0b2d57f0f2a1aa43cb812882c7047c75c806302ca35040e381631d8206b475d82090622023434c8ed30d4a3b543538671004a00ac6ea8236864f124476642378fda1cc424e88a901c2038c41241ad824a049c1934167823e0d2c75c4163823e3ae41a5816282cb05947098479004a00ac95e4165823e3ae40c08165018e478a0b2c163023e3ae40b28ecd046e059a0b2c479021e034408f8eb9100a20b40b2851500e2071c1f983f51d9e3b4c28e8ed106be3b1421684c91cf617f40d691a9219248ac2ac855f163510b64068883100a45b40638479038e10b476086a51ee9) (ReplayFast.packedGroup 6 0x28c24f8ed506060312051c06f001e384c0028ed3052a3afc01f80131d82000c8c08ec3011e0bfc7c5880522da2acc75c81730a8a028c7684077800a004c76080771d9a003c7098ed3052a3afc01f920d1f163b4440588530c5e33b2066c60109ba3e2a062c49d092e3b44765809101470fbc76383f91d9e003c70991d111a501de76981631daa1a1c8fe401382ce00160078e13030e001433880131d8201b423182871d7e01dc76486791daa047c0814077801e384c03b8326802700140c3867b0cfe3b54a5e8ec8800b0014036800f1c263b040358eb903020d2c6b88986800b004c76a8187000a028c7604005818a004c76a8187001e384c001920907c63b240668ecd091e3b2c1c09275117a203c1438ebf007e05fc03c8487000903368f3817f242103160c3800f1c2603347608463050e3afc062817f1d92258c03b8ecc818b003c7098005018a05d49c6417f801e384c01f8f331d96123c081c72b1d9903360098ed5030e028e0708303030e003c709847901461fec76489631d9a1d2c497823d1d860b7c11c8ebe8147003c7098003000a121c0624013830e003c709811f1d9a038424d8ecb093e3b248c788bd101e479c0078e130006478c8ee8cec80230b14187400f8026479c76683f7001e3b140088ed3030e42bc764800f1d8a0a4c75f828d1d820044769818700d2004c8f38ecd023e3b5433d934910ce22f4063848f0145004e0078ec5051a3b0408180111da6061c0098ebd00d2000c8578479019a033c84383031d9a3b5413e85e309420adc7648ecb1da20e0430283d51172241480785e4819b00447698187001e3b148578479051a3b040098ebd019a3b5413e84a11d923b4433f82072b7d03360088ed3030e003c76290af08f20a34760806505263afc0098ebd0cf64d248d980cd232e081c76884930342127476684231d9d03367698ec10cf61c740488a351d96125c356400f801e3b341fb8ec9019a3ae40078ecd020a00447698187070a3b5433c874d05fa122c706817e819b004c75e8205001e3b3408291f500223b4c0348f41019a3b04843867f0696359487340cd80d204147a080111da6061c0098ebd147a0384768849510ba3b52007c0131d7a003c76080cd1d7208140be821d03263b2210ec0111da61d448fa80131d7a0a4410e88551106572c4f98ec3213e3b52148c0131d7a181c22c419380263af40668eb902fa08148fa80111da6061c0348e1b1daa064c3028ed1010a434a0c9c47d043a540c7b140cd8006021c0b6400f80223b4c3a880131d7a000c17d800f1d720a440668ec902fe221446d82e51da215140b9417fa3ea0c4a066c2fb08fa19fc7b188d7232a46cc8ea400f85f647d40088ed300263af4102800f1d9211f42b9400f8326003c0098ebd040a0bec03280111da61d448fa818700d245647688085019a12048698ed4819b0bec03290c4801f004c75e820505f601948fa80111da60244066800f1d960e3c24b83fb1d9e05fc7b188d7222246cc28a8da904f5064e0098ebd040a004476985ff0c0a181c7688ecf0326024404680cd1d963aec24c85b30bfa1454299934f1d91064e0098ebd0c0e3b3c10282fb00ca0044769875123ea0fec1898ec9056621f2008c53d05aa3b147ec81931d72103c76680131d7a479c46a847d040a05fc28f83fd002226a21fec17f08e10b560098ebd21b60b541fe8ed485ab103c76680131d7a09f42f18ec905aa3b2a1fec4091d8e103c76680131d7a0ff47648a8505aa3b446b78eca8327064c79c459da3ea08720c9c59d00263af40018193040e080c7688ebb0a8a3b2416a8ecb0b6622520c9c59d03263b1420486130bce3b442a28d6e8c27004c75e90d51d95179e0c98ec500263af486d85e31daa0ff40c98ec508123b1c0098a851d79178e24d90ae8b3b004c75e83fd081e3b2476682d51d9616740c98fd68b3b3af410382031da23aec24c8a0f1325064e0c9853d87fa3b22148c0131d7a000c3028607210a3b420c9c41100263af416a8ecb08fa019c7ec91e71d9e181c0c98291043a3b044288855109a3cd444189152b7e0c4c76a808f0ce21d249824471840a147c23843d39d923b0417d806723ce11e400189791daa126c2508ecb1da202441c083d30006081c1068ebd1d72004c00a8e13142a22f4407851ba3c6121e0ba816c87d30c1c76a849b1d96128476883810122019c8f384790006091c1278ebf1d860be48e483d3a32e465480783d280173b143a891f5093e125c76a8ecb050a091c1278ebf00163b0a03bc27f1da211fc8f382871d7e00fc1f4849f092e3b54765828f1da61d2c03b8d79101e3b1c46d84af0c0247aa13fc49d04fe0fa6231828f24f909fe24e8d411d8a09fc1f4853d050909fe1c38ec700820e3c765849d23ce01dc6bc875104fe3b4a231c25124110e96942888084a3041c75e818f050e3afc01f81071d7a042c766807101c6000c84b92cd1d86474c76a8251101e0e9475c88db05ca0e360dd8ed08707118c7614311a3ea000c8d791e302ea05b40c142e19ec60b82173c4a323ea0e32167cec70082128c2ab807120f635e4765841d0503203c46d95c307de145476385e31da2151475c907b12d6034410482e71d7509fe40788db100a22ac23d83ef1d8e4a740208d7906fa3c44215874915563b5211bc63b0cd906b601f82fd23ea)) (q (ReplayFast.packedGroup 6 0x41c75e818f002201b47604011800605b4002800d020e059c0078015002222cc002800d020e3af40858ecd02ce1454071800f1c26000c23e8765142a0f6476a8ecb0ce219fc769875f1d860bfc03a8207071901b6001816d001a003c70982871d7e00fc002800f1c260034128867102163b3408381670a2a263400ac1b50a723b22008c805002100360b380151d92151476885391d9e003c7098ec5001a3b0400280e30622214446b806f1d9a11fc30084ab095e0b847b1929d0e9e3b1c7698ecb1daa01b4349828080df059c00a8ec90a8a3b4429c8ecf1d8a003c709800502123af40c882070c06167200acec5001a3b0417d81670a2a004440288b322da005403b827b002e0f5a00ac00f000a000c397810c8023003c709800501c6000c28d400d800605b47628167000a038c06c80d7001e384c0018d4100223b2429c85410a92151476791391da20a1494483e70d323b5401b8ed3091a00e43a680cd001900460ba800501c6003c70984d51166059c0ba851500223b440078e131d8a001407180150ce2368c145909707063afa00ac48911660f62008c1670a2a001400780031a8214fc2a381bb22724a54142847d22fd003694a81b4801747648f14005801e384c001800500223b2400a8ecd0206002c24e849f1da23b54103820d1d7a3ae4037800d01463b3c3008dc0801b040c0088ec900161274768820d001a3ae2037c10300223b24005849d1da2083475c800f1c26000c0ba819502de14e4767400b8206005476680111d9201bc0058ec1000a003c709815d1d7208241068ebb1da2460404a90d31d863b543a7816101be25c20b0c0111d92002c760815d1d7201bc8c08ec302c220148b68ab282bb05740b3c00302e505860078e1306ba00120aec0111d920f9408180151d9a0044764800f1c2600140058ec123ea003475c820d1da214cc767818312ee478c76983ef059d003628a80151d9a00340088ec9000a47d40078e130a7215147678ed1032a18042f083111d96235c25582e12539040e0ae8ec3012e00340088ec900de00140058ec105f6003c70991f500c2040c8cb80911d96125c070415d801a00140058ec105f6003c70991f500c2023c8cb8103801e384c00280151d9a46bc0368ec700223b241f6831080db01047c5401580223b2403780148033081475e400d80223b24037800500163b040078e1323ea11e403681030306460476180191d9a003476a83eb1d8e01048e983f5100a3b4c8b6867b2331006600c8ed100223b24037848108f63b54765809921a5003600c8ed100223b24037800d21a500660088ec900de0062081c0111d92040c768847f0a61040e0088ec90a6614c40078e1301a20044764800500163b0423d8ecb05ce570a036c0111d9201bc00181730a8a3b4400cc47f090a3b348c18eca8023000c00880d1003201b428a81728023002c76080111d9a01dc00282fb001e384c8fa87fa81bf000c0ba815d239d028e0cf816e80ef1a1c03b406d803201ac051848300da3b2a051c0111d9a00140058ec105f647d40e383db00ef19fc0b18ed480db00448c18ecc803300140058ec1001e05a2008c3c9000a002c76082fb001e384c8fa8ea907a611f476a87fb0ce219fc76980111d86025c070806b1d72006403680911d961b849e7406d80c224548cb8dc7240620148d9800723c6058413c401180163b040078e13000a3aa476a83c907a6004400c8eb9251a025475d820b1c9d00661068e4e8023002c760823d011e11f40078e13000a0bec8fa8061000624548cb9203100a46cc28a91e304f205d40b0816f1d71002e036800b1d9a460c765801900223b2200cc00b1d9a01b400ac49101c2061c00a401180163b340368005001e384c0088ed1092646040708ec3030e3b4c0b18ed50dce06b47b74011890602440058ecd00da00148fa800f1c26004476981631daa0bf400c8dc7007e3dba00cc00f1c26000c1068eb9003205b440291ec802300148fa800f1c26061c07084951daa4c5c703400b80da001418380111da6061c070807700163b2470d83e9050901de769807707c63b2203bc671001e384c002875123ea386c76a849b0e823b2c8c788bb11063a7418a8ec305864eca008c005060e003c70980771d92004434a8e0b1da9004603b8ec9000a0c1c1458ebf001e384c01f8f8b101a220c7058ed523ea0b1c3a486c505f2004203bc00523ea003c7098699051609fc75f8ed1007e11fc03b8ed50e9e03341fc8ece80ef00140078e1305163afc37086c0802701046bc4005800a3b3476280a30025009e01f8f8a800b3b140098005002b0fd47694013800a3b4c764801502c63b540098ec108023b1c1bd8a07052a3afa00ac0151d9201dc76680271d96037c7619181001e384c8c788bd101e479c1ba935d23c5037e7648077001e384c76680271d96463c45d914d0026466476040279d9a005404c92091d823b2403b80df1daa0384013810306be3b0a081c47d001e384c8f382ff0ff5037e181800f1c26479c2b640c5850e0bd200ac00500ee3b2406f80dd1da6003c7098295051e3afc760803f018a3b549a4886722da22f440293af1d7a3e2c766921b091e3b4476582d9255e005475c40c5801e384c01f800302c612847668ed1201e263203bc0c500ee3b22062c013001e028c0938ecc8147001476980131d82) (ReplayFast.packedGroup 6 0x3c7499547418e262192399c7bb27c252ec2a54731864655ca397c32523991cb6194870f0dae56520e0c5f903811cae108901c8bcf179c9b346fb899614ee20e853b08351b160a583bb0a1d1b06ae881f50a191a9e2e6925285671b7415946a38752142a34fc1bf29591a762e691148d3704aca6946978dba372a349c26b0d231b74368468b87ca1ef426f854a8d1317345294657a45e3a3482b46138f424db2300c629074245842f3cf1d0ca917963708a6e8bc7099416745e186e622b22d6c5c92b1116762e593e48ae71c5c18b924e89ff04ec27f41e38276078a2a4c6572632121a2a0c355189d14f6150949b050914e607085f90e8614c628f87e11211147e02285ba8a370384282c5f910c113ce1b980a121520b7226ec73f1b021c1438690b089ab048419b44af876a464a246c5cf0a150e4643983908913154408b952a890f0cbc1b48346890b0a1414d447f847a5732238c42526121baa231c04d035510b638590ba87fb1b8c1fe856506aa2eba1fec6d507fa10b435a871d0eaa1ffc5198bce885b2fa45ed855917be118c0888bbf17c20cb43d78bcf09a60da436e87f717cd08de384823687fb0ff42b286e3085a2efa231c7d7179d10b61fe86e30bfe159456b83070d6a1b7436a8be717d218a43d78bcf0fae0cc4216837106ee088c5ad44598fae0cc44a9442d92ae45cc27987fc884717dc207c4e721c50ff618386b50bfe1b8c36e86d517b62b5c5eb8bd9010e2f4c2ab840f0e3a0ff42518bd913c227941bb8223045a2d440708bc106da127c3eb958722e5103e3dd89e113ca1fb42fd840981c208b41bb43fd8c521e9c3a9894912962464492868a87eb11f425643e984ba246444494390cad0f9e2b3813507ce04d443743e78f0a41ca1b2c2ab06c901de27084331e9a144203ac63b00ee1c5411b884504920154171807487b71ee42f983d98e8a1fb21ebce9508963a4a1e9c5871f6d0e96425813b02622c521c7c0fb01790e3623b85c5088a11ba1c1c553082a123c21e4367889249821afc1fd00a607ea1aec2ab28f10c9e37692f106c10c4e3898e4683bb0db40ee4311a01a1134780430b81f6014c05c42ff8fc20c949f442f98b0a4892173c60b155e1682172c087152d0b86385937c85b710cc6ed42d98aca3fda16ac7b50cad0b3e834866a858f12a43a942b78b0a53d2159d58f284e41a4772948885231c4c18f8770850318e4364894684fb09f4128c2510f521eac40d8c2084ff1ddc3b9907284f30f949aa425184a209e413ec7ab185d09e63a287a90f5609e4610427b8b92189213cc7ab0be22834505857d208a4cca117c22f048509463d387ab1865093e2be854c847300cc011814e843b04d40988b8884172fb45f184a917a1068653681a10ad215ac65841c78132126407041bb8bb24aca006c00d1e563c341628f22834329b40d08ce0835b12ec86641a194da159c65d41939c921d2c725418b83263d3c0c58e44832705e40c08e308323064459b8b1b0ab22c9a0c8c19129d22c420c8c56513bd060e17e921c82ff351470b417b8d6e18a43a987610ca905de21294df138905a61cd86ee82cf0cbc1b8825d06ce0aac52581db068d059626f8fe682c74ce427387470bee438a0b0c373255905761b982da824f0ecc28241038e2e19b206fc7910f26422206cd3d52b75034e2ad916081a306dc1b240cd8736096495140a3aa5206aa03bc433073901d605b80ff21fa0afa037c0ff016d00663ea94ae802b1c6477a40118e2e09ac52b400fa74e06140ca93c0801b003482a82cd2049003616982c9204100163858d808007001419180031d82003475c800f1c26006475e817b0022034c00280e31d8a043417e82f9002a3b547618ec902c6425c44d86b50ce21a8c7658b4526a23a42001c019000601bc75d81cb26962252037c00d1d7200140078e1300323af40bd80e3240900660088005020e3b1417c8ec305fa3b5417d8ec101a6003475c80151d920064402906723590066002800f1c26003475c80e30859005600882f91d860bf476a82fb213e3b02008c00d1d720014071800f1c260044068801500de4a5200ac011001e01d4002810d1d7a00547648127001a3ae40078e1302f601d47628011002a3b2400280e300ee3afc123828b25123b4c76a83a5003101de0068eb9001e384c0bd80751d8a001407191d70706203444180751d8a004400a8ec9000a038c84b909f0d323dfa03ac01101a2003475c800501c6003c709810b1d9a01be88e80151d92003c709847f09023b4476a86a504fd006600280e313e5005624584891ce100460068eb9001e384c0c0800d1d72004400a801880db05944f64015800a00440068eb904123aec0018e88802301b4760806f002a3b1400280e3001e384c03091770072010401f8ec700223afa037c0031a82023c048808d1d863b2c75d824f057627b444a870d0b5a1f8a036c00f1c26003475c8181001a3ae400280e3001e384c0308d4300da3b1403788051016203403a885311063af418582051b5e24541b9808d261d01d6416800d1d720014001822724ca05da037cdfd000901b60068eb9000a038c0078e13020e3af41029156802b003475c8005020e3af410280e3001e384c03091408023091c00280d901ae003c7098003050a19c401b9563070e3b2c4bd8ec8801b00140078e13001a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c7724f2b8036460278ec01b254d3c4e00d8f5e9e23006c7ad4e2f803638ba785c01b21a53bd600d921a9d23006c88440e1803603826e6c01b213900de00d80369333006c84c4815842207a23b6c5c5279516ce212908e8a73096487c432180361c4439b8dcd08663a4416d8321223e14e216dc7110e6e10cc12b82da8157006c2e387370e0e373491087890f1607043f686fd01c216cc1948227102a02ac0fe89990ed93a4600d80db1d213b5631487ad2a2d3b4e15586ec9da3006c1ed80e094cf0e843fa87750eee3e4c32a490380364c5418f87110e6e1db426284b501c11ce618f8e131dda0924160801b14ce0c7c481878b0e221cdc39c91f30ed907fe05a953903fe107ca294ecf94b645747d94ecd8c82560a765c70b25ad3b2638589e49d8f442c2434ec58be6291a761c7ff207a1d52760c36b0ec5242600d87070e6e1da43e68dcd2436242275fc01b01c2287cab94ebd92d222f42a984dc8b5f1e4caab85af10c1296600d80e10646296275dd1c1068d3ae605f8ed700a61442759c0bf1dae015411b4ea98276200274ec5c50866147a74ac01b17ae478401b4da78036369a749c01b0bda4c745e98e069d2310e429c4e898b8a4a423e6c7070f9939ee2e284330e16438c2dd90bd09df13bc0e5461f8bda187a738c70d0fc51e0e2fb854e8bc7006c2f146ed8f721fb438e83610f061bb2735c73f23ed35ee38a90cc8adb1f5485b43ad875a1232185c30b03e2053c0a9811d1005042e085920887af0f5c70c401b803635ea181c3030ad939363dc8e078bda1fb2340c7730efa20022d1c4d120e501a612c8486803701a43408e4d00350e7e35a93f880d7266c16385d7073d006e03585851c0e088c00d421f86da168a10dc70d0dfd030e10f80c3043501a62ca806885bb028416e406980d601a411881b29c9f170c8ce4e4d8aee4d8a71cc25913a938de38b88649c4b1f544564e1b873648ba70bc7db0ef61962709c0b50e320bda706c3b50b3d382e47186b70c524baa703c06b00d216140d943cb92da06fc1e5883e9bfb17248154ddb8b9218726eac71f0ea5372e31486b70ca9371e27091a68a13172428440ab844e02aa6e0c9171242227443c889102cd2d661b88b589b7b17e44ff4daf893236a624d87ec9b4723cc3814463a4da118a6c0cbab06e62d726bcc715077e173c9c84d718ba2144a036c06d05dd35be0df89cc9acb0dbca054d438fbe18726a0c0a1000516be2d784992aad057e302815e99db1624658c5c90a2531e684c851083430e847dc419183420642610c9050a1d00661b6801897b31e745ebc4ef17ad0be617c84e91e252f5e276803687a7161c1e98ee3089e3efa0d6c719035929ee318871f14f52f4e30f944d0c392f469e48b8f0cd92f062438c809713084c5bc4b518e1a27c25a6d09b1a0633ac2ac8cd6962b425c14d4ad79c7239341028e3695672acc7d482031f3d2ace10482051fa508361069042955f156ca98412989de04a2555c08d24e5057e23d80f502be476a2b6c0e50ad92a5e32394650fc2137c3d1870304aa52cc48246478c8e1924482499f97aa191c4cf4a959e1e3f04a3c4a8f86d22d32542c7930f2216e43f086fe94eb087409d8ace8abb29d42ae8af50ab62b9a2aec55d0ad230b253acae51826158c60f4a6fa1221d3483c4a6d977e0d4c56f4a59a08a0dda421c84303d109be38b86d704de4aac7724a57874247fc99545ab8b6205642d5850c94a711cc9d4846c8caf02d438c906080a3195c4348591087e08e40284a4d89ae06fc2384a4b89364d0251ec081053528d60438414941f3f9c3cb914680ef0ecc03b4a0d8c76569a505c591024d078e2c8923283bb228445288e1108e23f48da81e30c06524200cc4d3037e1f5c00c90730c060772501c4a90eb127ce39a93dc907b1b3c41e49e58e7e36024f0c6b51fe9277e1a193b89353126c21e499381260bba137c26f0ccd0096019802302ad006e00d802500d22a3a137d06904de19ba2d1c1bf09a6168c98f498d96ba04ec5f8498784c609a401b498389be48fa4bdc97b026257924bdca75163525e6120910d039525de09d813115f125c61da80748cd319b41f7866892d72ddc09d8c6892bb139c2fb93cb0f76216c2a74959851e27b4177494b8536425c1774947a61a16da49fd2c5068d24be27393cb048241b2494d0351a1124962fd9298920f072c2de49058286052c01b44dd8c82137232bc5c30cad078e1b881e285f31ef417c46778f4619da480c2051b5d23662e0925491ab120478847398e0e1ce2425c0311095234e241937a8a6b112429a46c58b221b12117c4c9045d09462ff825085131a9414448c58b9e5412359c5c10d6506660cc90ea917b19047ae459f8c76167a45cc31f2b6d22de37094ea91531c1c501489b8aee461a43ec7132ab921be2e5932690d3170c82b430b83e20c2a433c7091f0521763dd8a5890ab024c7b5446581fe1192425c01f2aa50b2e3e982ca907b4d6ca78483786e24fba41ac371207d20ce2e5921e904b1714a40481f81f63cf240bc0fb273920260a7815300b648ba19cc20906711fee0a681450c85179e31486b90ab6179a3fac3a10aca46821b3c95b281623f41b385a08f6b522c16c47958ba205242c891748ecb128c20f8d8a8ec31b54a8c475f8bee170c9e6914920ad1d7631494d10d6e) (q (ReplayFast.packedGroup 6 0x2db460783a106e2455a1d3c1871b990be638e91f682d70f940c386b5056e19141d383b7006e05ac17c455b982e156c612438589920f942f8881b0afa0e142a65237a44a1594620522b8f521eac61252278fa652a2356c1b5022e06ca062c32d17fd01f60c386b501f21ab403e828313da266435187e1018a2b22028c5c310d2123c0285225983a1af460b509ba1361af4660521f8aee45e290ec3b92929486e1d98476a42f0eec02c8512a42b2664351814f006e0ea463c46a38b2214342c886a3120948463d587a71889483684b82f0996f15942af8cb6a3a3156c61150d38042098cac54b878e26434c45c45b589721cf43b744af8a9e0fb42aa438d8e1e12f436883b5095e16d45c3863d0719473e8e881870d6a47f40428f47239d336e3bb87ab0f4e521c9068c0a9983336c660520da8223112905c7a72391481e57585691829481626992fe9d1b45247468418a4071c4425e834d0b9e0ecc91884772b86513a900cc3d0aca30628ffc08723f93e362698f8ca3fb0c948fac2a527560a8a8f9c5d121b2479a8f6cbf70abe2fca8f5c36906de2eaa8f3c7bd07ca15dc26f848929f947862739369288147768b79476a3b74b2c57151d9874240a2637cc6f0ac62bfa8ebc7810cb1337e04381870d6a1ef426f83e510521b1415b864519bd47561f185fca3a7164491751d18e76473e0c386b5064a41a43b751cb82760dc4456909d22164fb213cc7bd04f142a69e890a899171f5c3e98c8aa3931ea43d58c26a383524c22a49838bd2260a8dec35915dd251e2e08946a36f434c17851b386aa30624a3c791128d46b638e8974a35703ec17951a7a0f646a28d0c719134146765de8c0f20522db28ccc355231f0d6457951878ba2118e86c81490446080423181faa30703fc93d5181837e0d928bfcbb7188e2d9c60487d3205132463eb87d3192145f60a98002a2ef17c443780e0a2c32ef45b69161181d45d61aa8c0ea2c302848aec13b000545663be84f8a2af04ec8c5493f86e224fa8a9c36b05564b243c089cea29b44cc1ec80e0978f0da41b78bc69e6708b479951438772219a283c1870d6a141c0a282ce97971f5c3e98bca928f1e5c2f689471c0d231e2f980e09077231c28c87ec875f0ebc41d514190be01cc3a1843c83b307649aa5131815e11ca890c05500b2080288fc86b261a0442763cec7115944761df883a90d717dc435511b877217242c49111830e1ad47af91110a152d661b78b58a2330dc4a5151158b1208647af911189c6443627290e6a213162435348278772021c2c888270c7a138c87b50f5854e15ca34bc7170d2d3bc6268855b281a4b243138ef0a1e71c5ca9b50eb862e466a5e4c36f06d22f22663d5e3198e15ac58c4bcd86de0da45e650e784da099401b50e1846206d27afc66b0cde1e5c7af50dba562446c2664c9d8aca156c64e50d5918e1da2866c3b90b2243325c0d1431701434e93d82f2a19b1ad41d881870cce1e5c31f8c20a18b0efc91b8fe6a17756647b1829082cb15ec0b250b7898a12d407050af905200da854ced7009a107284fc7d7259142761b8813b20e541162c891a9208a48ba84cc2a702b93cf61d48f3ca123007c05d50278fae409a844c5912809421e26f8554a10b27fc24c907aa0fb163413dc23104f541ee27085c3120f241c08c85bca0f3552c42d88b0a0df06fca37407d8b2201f41dd8418809f0eec20e804f0a2541a625c84cb01c1419e2db87df0f393306a868cc08783173c2718999120a0f0428949d393a6143281dc4e12075337e1d48036959f0d645674b35a0ce337c2b18b34a0cf15ac2af8b24a0bb15f40c386b51b9a038482bc3e1280941562f88bd29d271704749504587522412821c5950d4d17ae2f585b70d66291c21a843923bd04a60e48128a07f021c0a485912ba540f63a280e0a0771e8ca0e856ea057096470950278fa63212812c12b090d01de2e78076927f134409d893f09f53d7e3f0850a89d313a47af5023846644c2810c2130c2140462549028a01f1cd48c4498389be172481345758aea260a7f4c317265d1a9e11593030d4e1a220ffc5d303fd1bc6194911e889b18ac45088a3123621d449b865914b611343784fd984ba121a7ebc32301c13c4e78982ee9f97245c49894ce9f83173c8654fada26603827cfc70b13412f4e5e987ec91e3172427091a92b6617b481148098b9246a42f688f110113e360df90a09f1717ec07045b18b623dfa70ec3d303020f5e1eb93830892113c70e4f83800203821ecc7bb0bf60f6275aceb503023f2a7bfc869112908a62f982289eeb287c8cd4f6f8bb24492764c4331d91217642e80e09ed703f405e4a97a98211ba00dc01b152d31e600d8c7897b3006c5ec4bd780362f5a5e9c01b17a5308600d8c2085f3006c17c440980361022323c01b0c8d261e00d8986920b006c482426f803609ba3fdc01b0ff53d8e00d944c8d4f006c353451b8036146a167c01b059d071e00d81c68c87006c3214f5f80364eda0dcc01b03713d7600d91829eb7006c81d411f8036047a19ec01b06793d5e00d9068996b006c65a46c780361b1a50ec01b1439287e00d8a1e9e9f006c8224f4d8036565a7a3c01b22410ace00d82b28443006c1104f41803655d279ec01b2a8d130e00d84c28453006c1144f3980364802799c01b27c50f0e00d83c29dcb) (ReplayFast.packedGroup 6 0x13d432993ec80932b3c8e7835518a61fc403e879518821e5460e86b5030e19343e98a21144a256c3ed88e511221f0411182cf09f213eca068049025e0dfc31b863104f50b3e3ca8c1d010e1e142688c2b0b0a45bc356812b028e462c1a3839b04b20b3a5d1cfad0b0a12c482b4b578be2188a567cacf0fe244cc82e4acf8fe229662ca89ef8462278e0438a828fe3473c8cc4385870a1fc2140c5cd1e0e08ac8cd89e326fe0a049358d5103fa04640aa49e3aada4484174c2e924cd1fe652383ff0d111a2e0b795b109ca4f0a248c589245e48cc27088d9234e0ea421f44218aee1a2a1d3c16d006610fa16bc3db14b109ee35f892d0ff1013ea9d879c804b473c0128371009e09ec5d186bb1ca909ee027802506de0dc48e786b504f61aec4f18b5684f7278c5ac404f804a0dbc1b8807d239e013c13d8011261509ee35e837113dd013e1b88b591fd22b3a012c02509221af435d83a700fa446c9f9402589221af435a83a700fa162401285c9009e09eca1a85890f460b5c31c80df084112461aa8cb904f70e9c03e8589004a09ea1d3c491074e1aec8d986bb06b2014435d807d004a1ad4a8d942d0d760e6c769813b0fa61f148c54cb9a39e463a248c49100223c1c5ce80bf197250ac0a9835922aa0d548ed80029973021c03e859509222e7411890e10d5a055a5cec26d050112461d386bd286a0e9c35a80252a321af41aa846509212abe11888328ad32abc65c8569164929be3dc8e92874f473c01286b50f8a41da03ec3a700fa1aec01286b5173a29bc1dc907522fd2e7653783a72abe1f8435a83b90c7219ac3d1818704da099490a8c790f72550a537c3a700fa1af401286b514de0ecc83a943494df1f141d3807d0d7a00944f7835914de0c5c19180bd06aa30ec5db8c0915da028425485911e7d29be35e91cf06aa30ec35a8c0915da12a42c89089010e29bc14482a293c71a4c8ce455b87c63eb21d3c07d0d7a1aec1d3837113c6156c5e486931739278e1d3837100fa1af435d86b50ab62f248ce8b9c8ab70e9c1b7837100fa1af401286b506aa278c0088b4a874f01f435d80250d6a43341d3835518322da49008c4d06b204ec3e98aef0ab6462c0438585073610721d3c355004a1ad41d38a9d2a32444690385650ad62b9254eca9d23a2305254ec5650abe304a1d3c0250d6a44441cd83a716c250a45b595190fa651fc5b143a7a2220e6c8668011004a1ad41ac8a9d2a320e9a54ecae522ae2bc21d3c07d219a1aec35a83a708ca2a72888d0cd004a061c35a949b04b2119488894292266021c20b83e301c1444600891cb074d433603e925300fa1af401286b506aa278e62387d3286a5464248407d80fa43348e789e322214676135897d0ae60c5c4a2929ea223473c888916186aa310662085651839444601291cf0d6a41de1aa911122c20d641cd907715e5458660e8b6d18a6455e09d87d32315444660e8b6d18a630ac09d87d30b4501f603e923ea0eb164483a407d80fa473c4f1407d86aa444403e91cf18a61f4c456891b004a1ad41ac8af30b2241d41cd92a304b209741728317177944468e7903480fb473c81a87c500f943162fb9399247901f68e7922700fa278e1b889e280fb22b41aa88e1183a2db48ab865309fd01461aa8aee804b0144012911b004a473c2e484bb0f4601f4a904ba397461ae45cf40518f8a0142619c715218901468ce802500fa1ad488886bb24a645841aa8051069a0d644138aee80a32f24251835512b62da461e8c0b17723134467926128a2175c21280511865494e35e86bb27e544468ce923f004a43368e783b906aa463c2c890cd0fc2444291fd1cf0a83150435c9034a33b49548e79252a2c31f4c769c3551899009692a81871b9a0092337c3550b250096012807d06aa0e9e60d8baf2a9e2fc2012c7c5004a1aec03e83a706aa11945b48b4b16be2dac5b2836f02a2255c2eb8b5d113a24c476943a7804a1aec35a837102760d541d38465239642748c58a9d04b2134c1cd866f0cd6526c3f0911f186511963eb87d317f90e9e01286bd0d7601f425186b508ca48fa012c07d239e0e9c91380248a7b08c42f685c124b900965ac895b06aa00921c2c4b7070a298a1d3d1cf244e473c1d3807d09461ad48b0825906aa46741cd83590cd614f4579527398921ae462743a780fa473c2519227074d45fe1aa91bca2c3278c1aa9157988230742b291ca986f0dc49904c238b2a4b8229ec63f010e14f254ec95b11ca04ec2ad85830aca308a2adc95b11ca455c09d91cb0736160c12c949b184d009647288cf27a2128c5de8c1d16da303c629916102760284012858308a6477c6158425041e30da248cc1716ce156c84d8c2488cb45fc622839b153a50d21d3c35518922ef49128b6d23b2303a03ec3a700f90ede35e943480fb01f434b846512f901f624886bd0d760edca1a835500fa3112248d1cf076e40d435c854106aa463c03ec1870b22021c89980e10922125403e416b8f7a05aa1dbc3b724ab12fc258818701c10ede3e283b70d7a1aec8e7925506aa436c1ec8c4491630f943de88b0a4ab0edc35e923ea4a71ee486d924f8926561291fc355182e311c5b38c250fa6426e268909c876f473c0c386b5076e426c6638087062e0a94151914d275522c645893e10aaa1614ab243b7a39e489c81a8355244a))) (q (ReplayFast.packedGroup 6 0x106c59782a48c5b18b41784b15928a2c52668ccd119ad415e14282a0873b0aec1ce4ec58d6e2d2259ec68120ad2c2e0708dcd1d89179e58585e6964b436c14b4b198dc20c942da80e08bcf2c945a08b190bce2cf2626cc4d20fe2ee28b1c7bb0e860b42430c7bb050221847d651578faa1f5c63e4c778faa1f5c63b515589a61fda88dd20d05350a5e2098297082944562bb83a907be1062883c3e3082543be5a18cd30ace33fa7bec4351e813d8e25491c4965f1254958454f965e153a6c2c5ef0c452dc61558b7895f32be41098b70833715540cd854a961f206c24a8a6289d3190458784e9006d35f66be8d851ef919de32086769d6b3d8c1bb41959d6a06540c28e489eab3d5480e4435886a03824d6c9ad1cea19e473f50d78dfe1c0404c8da6a18708cc7a350bba18649da7aad315217526b633d89ac9e97482c7fb4f4986ea2a0a710c28505450c0e0018f551e960c0c7a440439cce010c71050cd8e2a2682862cb2719c2084c5c8508b86e60b72844c2ab17b54216872907782121332832c3db1b9a3d3c312505d8fae0db4839413382661adc3148a5698f31f4c82b49a38b8e184a2d8c6dd07724452089c1130f6d111627285b0822711441df85cf0e2a55a4830805518f2044c05b80db01fe111487f41a38766200c4d18127214e068a82cc41f2a91415e13f8ff6a0ab1ea42af8ff693bb27744a8414b88a21edc8a3814302963d5a246c39b0919336e66d8ff6a08b4ffc60b4fdba2f2143cae881b08c3f170430f478389ce1eec3c14f4d8f0213f279fc71310793bc625482c70c22266c3ac91ef05fa081c8b1416ba36a4e6c095816a85eb025c04982f49da717144ae448d8af6137c24642358e26025c049823505e5040e13581029cab3f742a64c9984b22b0a419c5c30635068e25d85cb106618748dc81a30bda39542374c979932157c64b4e9389ae4faa1e0c71508a20efc7f394850781395687784149c5f1f4c315865528b61ff2438c7d30c5621c26a8c3bf1c9d1bee06d86e10df532e600f8172991b1384aa889fe93471724093923310060ecc25d89a109c6376c31289a321ae11ba563c6d70da12b16563855f1589322e0a681451ead317e008826b0e2e0bc484b86dd053930c65d791b5176529d6883906c843b29d410e8b18979b2d2c06e8a6297971c7c1634b81a0d21dc25bfc6d929292dde267848c8de31c443784b4b8f764152533c56514cd0fa61b783e883f31e5c0fc43c3875e0f0a567c6c929412b0e36b921c9517264482249258f762492425c03310950ebe31e83ae918b138c462469f8fae1a7a4e7c7d3139d1ed62b287b48cfb03b433e49f98fa64ba21cbd57113f107e61cb81f894ff16047a64a25970215942af8b7e92c7174c051435786ae0dcc1b5896286af0d5c5d58a2186da2d2a1abca2106da0d5c56a4a2186ae2afa4dac6cb2935258e5ae835715851fc638c80af14fd09ee2e2827a8f8341ec21f815921090e2e1c5805b80b60f1a299c5330fd91e163de83e509be15dca954637a0e21cec9168e2f0edd164e04380a2850317ec7d6427b8f720f9427390c484431f5c3e98bcb1aba2ddc0508c5e80930f943de84df091245e2012c2810d6a164c043802504d60c5c15240258b260a040128223010e01248e781870d6a2f3435d8bc91e0e2e74110827b02820acc89990591f0622542fc837e8b2718dc2c982810092473c35a8bcd04d615cc18b908a8c6f1aec2c9828100921ad45e492ab058215ca2c9c281002201241b7836906b22b520ffc1ff19190ade2be93e0850301248e7835505020da45ff428186aa012435e836917f109e605185d304f507fe35c8c8682d70e6c0ff407d84464b3a024c279056e0a0413c86b500921aec0b58355004a164c60c8c3d1916021c45688e100fa47246138ef124961f8409580a280fb09e402486bb06aa164c043802502d6061c2c2807d18161c5415981412ba501f61aa80490d76164c61e828118321ad464588ad11c2480413c8187146e084403e459386aa119414083550d6a061c0b5802504f2088454e80111e0e01242c988ad2216021c5ce80111e0e1ad413d812b231641cc1cd878520ca526a2c9ca9d182a300c0a882230bae0dfa140c27902d61e54012427980921aec1aa91bd004a09e40b586b522360a022c1c7d30b2509e602486bb06aa46f41aa82790fa646ea13cc04906aa09e40b58f0728aa444416781510bae28dc108801106ff1ee43f683770e8a0c8c7c142cf86b22b8a13cc35500921aec8de816b030e0ee435a949b04f200920b5c2cf02d60ade2ca86a7004905ae1aa80490d7a0b3c0438c470fa61aec62291cf18760dfc31b9225004a22b4470816b184a1ea42688583281a04ac31387b90446028c0d587df136905ae0438c470fa61ad42c2816b07ca546460482b71d1a05441cd85d72816552c61846378c6e0b3a1bfc2cf06aa012435e85650abe305c1bf8c248ca717248f34637a07e00921bfd0d90049028e11180a2859f0edc0244279aabe1f8431c87a1173a09944cc8c79028a0cdc3dc879c8443021c2c2951904f20f94a50849505060adc11086ad1dc909ee1119477226602ea03ec0870b0a45bc0958a8b07360ddc20c8963083901268e787f1159e0d5462987d300923124315807d207e312460e923712b625443ed88e5123a22443e08fdb281a) (q (ReplayFast.packedGroup 6 0x1f543eb8bf4874f523434d91b4853f0e6c5bf42898d5a2e3a13fc37106d22d72128c2390f81036606c871713e215cc00883171629036651080d913aa4c6436e829f04a20a245ac916122ea0d544f783551fee30745b6813b04fd0a261d3855701b2094436e89d506aa444454e8087054a0a245679057004200b401885e3171e0dd48b7428985420a2459743a7986e4c644ea86dd053e03641288355169e27bc33783a7010e0a941838abf238a12a45b249ef8fa635745dd80a116d50e9e98c87bf02a60e9c2cc902f06863e421d3c3a72489251e1188595010e2d4c541429f8dba02fc5ce829e89d7415c010815684a32754128855709d603643df8355070913ae3dd85f1103600045e987330fc213ac15943858aae27bc2ae4251986e1b744ea80d92632094498e85c1128e0e143358ed704420b5c7a54b53800229fa5a7cb5f1806303409d8c78957f3fdc49e87770f4a4b3484e8c148cdf19bc7fb893d12ae0d543bb87a5121a252447a8b4f258201ac55f4b4f989a2fda128c66f06aa3fdc128877718062afe84e8b5e8cdf1f543b9877d0fa632f47548b9684a33fdc4a8866f0eea1ddc3d28251126e42e421285d727a5036606c8a218db21c3c8f28325284e463a06cc0d912c3155c92a427d86e20dbc55f40d984fa45d413e89d5263203643e391350f56314c5b68c4f177a2ffc15e86cb136a02841558ed71e45036613e8b5913aa03644af8cf7127909f698c827d12c21f1c78787a90f5630146058a0106b20f647d68ae292c327544af896116f62d3c3e9948292c3257c4ea837101b2328449e427d84fa036627085c30dba0ee406c81591c9d09f699989d5263225843e387730eee1e943d58a21127a4b3413e8c3f16ca41bc5fb4961a666275498c896512ce25843ff8913172a1ee40358bc517262d4c1b78e24978b0dc47904b9592ce244c4b287ff2666275498c933b172a1b741dc866b0f2201ac5e24b9592ca1ffc4b08e25172a4cb299dc9650ffe257c99989d526324f9c1aa92bc9e4325844af94a31c4a3c82999c6dd077216247af4b95972a1c7c5cb52ff845a4bfa996c2c71c4a2e4a993c12120d9013e27587bb009d45668ac893ca643107c38e80c0a6331ad49ea8024a62f17042dc530f993602845ed530b8576217a4e2cce519e6341c4e28ca697b33d5c5ec530998c2109463e52c78e1e1b5c96353058e7e217a97fc6af25ad4bc61c793d10c494bae596842516194ba62bd91789cab39542a552e5994e33cc2128d069f973f2c983464b849a192a970cc8118da156463952d78e8603828f0c7bb1fca17dc8f0434f8f620d3a966c90d129201aa174c05505d14b167358c7b0bf94b0660e806b180547566248c3b00d630227c6c7b923ee52648ea86a89b2b1c1c96048b1884649122aac1bf16590e9e1ec83e50f76139c2fb8e6b11620e9c2aa4d818e3e10942548d94944336041b58a20989b3e345b24bcb927a257c4a480251796159416c91350ef231325e5cc0318362f2c60c4f8d987e301c60a8f8d185d4af65fe8bf717de2f2c5fd52458f76139c2fb81110e8e249424d9244a56f0a9c958c41f00e510663dc8418a2cb1c344f294c31cd51066386873f13ca10643f14c6fa63a37348b24c13915a3fdc47087770f521eac27d8c1295f72bec63752ad97b62f7c2ac8be2a2cb1f3c810c2331da131ee39f864118f5068e2c481a298f70f8c24c84dd1e312e360128c47183630fc5338c0c958b2b142b58b8c98d74ab46524c6598f6307a62cd165199d2be662c8c6b18ca2be43084c7ba56230b262dcf3908dd2dce1d09172869f0d3c8814afb8ad6157c57d4afd95fa316c5b9902118f52e362b18b8ca0d31cdc799d0691fd935466a88c2d0f5a31426a8c7af0f62339a0e0c1c11e660382089cd510225449e5ef80a1193d33168938cc4a56733a4680855919a92f761dc823695b72b6c2b5855f15b12b6e56d856317b94ac62ac8c42a55f1f5c3fb52ad8ab2327a5e1c7d50fae2f0a955cb9b171615645c845a989c2140220cc5a90fd904162098419091e0412953c5d90ad9337635a886700492cce66e856316654a7e66483a11949195e2e98656a53b2254a4752958faa1f5c57e528989ce41b28f7c73723dd4a162ec8cfc979b172c2c08bcd13b62d2a93ec4d30ad949dea6c88aca4cf54cc29d525d87fa2f8a92ac3b90dba3d7a929cf8b033548fe6728ccf249633f28ced19d1a0d48e66738cd30ab233fa91bd2a50e052ca67c58b28a3c345248f04a7589d629d2913cbdb193602845c5429fa77a3dac8bd80bf053e008414252258fae1f4c649506197d653345f34f379c9e10148d4406fa0c2014c03780b708da036c79b521d8fca2f5437e4a3d947a038289dcdd52276418a63ac5811695318eaa28bf68feb312435d8c4483ff1f543eb877318ee318c0ff8c5b0fea31d290ad139054107fe9e381fea41b170c2bb895ca40f162447846ab8f721cfc36a86aaa3df1b8458e4e9d8bda3a728e8c7b90d551cd639a91cf8c8252628e5c711097a0ecc91c4f1f87423c7c995424f87be093a516c0a114591aae320928121621aaa2b4c5692a5d4726ab281faa377287c14f4401880218928d9d2b10549467664482ab17cd463e142829ca11333548448c6c87331e4c3c883989d871adc7614105820a1332835c95123164b2448e906a965f) (ReplayFast.packedGroup 6 0x218e2af856b166120262a087d706aa44445778ac1241a2f4c574912f079515061aa8ae0813b036404e86b5004a1af43b48540813b02749c9825d06aa1ac640487d717dd027659a84190abe159457e809d008600045a58bab14660d5448e89370ffe2ef45d78bb917621ac416387a30f7648341cd92430e3a2eec3f6886300352d2e12e835516961f5c19787db21a24374448862907360d1c9008c2702564ba25a5cbf318c62fec5ae84df0c52028436290d1017e352259ac0430443502412e8355187a08845fb4afd8832010c57cd4670ad651f412e83550a8f2b8457782218fae32ba04ec325013a10642ab8b350ad61b84854876902cf08844ab87db06aa227443c889115a62b04570816715e110665a5854716960c5c0218c6915f21064899837704220ad43a283d923ee175c2fc91650a860cd220cc419059f0d54167441996962be463c87b918d21b5420c92cd233110663dc893d0faa1f5c3b98d1b0f8e25944b387ff122601ac57e841919212be65a580b918be257c57c893d0fae0d6457b4c5fa26a45fa57ccc6914ce2d2c62f80b90086246449e87d50ef61f5c3b986550f8e0e6c4b3891315f22bf4723870d04a131a65a58c69062e010c172946698f34c5479f4c699696010ca3380b9862e021c24280210171317e5a583171172317658a887c969703645a586b5004a1af43b48c531cd625a424e8c4d05ca4662629c6bd0a812d2e5a58c53257e09749c986cf257e09743dc8bab0fae24f41aa92cd1779314e95f825d18a61f5c5d5c3551755314e1aa8ff70f4e2ee2627d2d716a317e421c85308d9f0c9436789c30c6d2d2e02180d9257e0d543e44b3d864a1b3c31b4b358086519a4a5c6e10ed1151e01286b50a8d19de2ab8b3509be4c4c3c281210ced02e618b894b226602e24c1c25d28952026868862918150bae01283b705d616ce38385b28bcf097495f45b38d9e403a2d6ca370c221dcc8294547862e1c348f842898b0a0a2229fc13b16791006192809d8dc20272175c7bf06aa0d646cc42a1810e484a0abc4d70d3d042e19282eb0fd65642036c29d054a251403640438086061c35a8c4101b2055c1db907d0b5a124c04382a102160a920abc043188203640ab83b7876e4662144c08722de0a2455443db8462163404381cd15050d5e7f489468087010c121831720460ddc1ed82b59e563c4a121c00105ad08be2ab8b4b0465074612e80a11e19010e62080d900863fa4a1a919920460744117849106aa0d645608af115c62bbc57483710e3e16ca117c35913d20d54560858315c62bbc1b88b7283a30c5c3868b5121a62514242404381b208bc3d185c90086155c0e882310b5a021c0d98a830a8e14fc2ba8401242a415a0e8c557286a0d5c404835906aa2b4c5778ae904ba18a43ea90d0808708bc2e4858925e2090c0ba8231010e2a0c35685751306074420080431fe63d0c15a901a84870d5c0e6880924160d6494a8ff6845f08bc2ab8157046600046e69023048508ce3df83550ab908be62080d902ae50d40a9835904fa08cc2be822f2416179c9dc8ff7068635aa119d43506b209f40a98c53189e08cc121920b0bce4ee47fb83431acd090e2f8881b1a863e0c24f8242989f1f3c31185f1189d314e25b84c91f0508be0ab8c4101b20d6413e857d0816482c7fb87d518a6185430c822f06aa2ba2629c7cf2529313e94a8f4a82af08c4043859502ad2e3e04083230549090ea628f09009f013c0b6422f84664c7428f822f25ae40b2117d31d0fda1e247a787e308721c6a0abd0e10d5a06cc0ab8b8f003a08bc54185451b9a1052117c231010e06cc121822f096e4a32626c323124e0382620cc411386430c8384c41864a0baa017c02f1ef9267e2e18c8c8bc700842f147358c823b2a366c6cd0e6907e624d81f8875b138c1d648638932267a106c7d510c5006e00d92e880c7018c1064c379242385a421c37110852f4e35c8cb283b31b240ec469f86da1a7a5e5c0f525e52e1e18f8b868a0f053428348278dba209a226c25d08990c2e029830a978b2dec74a45e3805a178a0eec13b03b925661458958975b1b848ff42d18f760b425cec7932a7d1f3695c87ec8ed324243e687370e0e0ca47ae8768972f1ffc63f8c87058e317241bc3a1106d2e5698185cd0bd603825bac37106d22dd25c9c7a317252cce599855f0ad62c8a5c9c70d248121ce439933c96f7025404c85ba96b316049d84b5389be15ec6104b4f969e257c3e3877329152d3e46f9158965f1f5c3e98c6896171344acf4acd82a61f4c5668d66959f088c1bb482b8f2e322c4154abf82ae06d2547c325258d1f068d391a9245e0e243e04a21a1221d624dfc22b0b9a41424b0d54317a109461288e4e8ef30dbc1b88a8e8eb308ac4df4401880a100206cc0d908c70c5c62f40d981b24c6455f89d506aa1d64561896123d60d64231846512a2256c7fb87ff12261e943bc8a2100d630345f7907f175928866298bbd20fe2ffa231c5d108c62baa3accabf13aa0d548f5846500024c6451089510ffe2b3c2ab8c41153a444436e8087054a0a84183832324121d641f084a328092b3e55f89d506aa47ac2328a2112b6244c4a887ff26323fdc3d287790f4e2b3c96087b5073626d46278bcb25792b3e61f8bb520fe2fda55fc0d913df4c0c8118b0a8d371e8438495368cdf)))) (q (q (ReplayFast.packedGroup 6 0x2abc043870b03a20c5c062913301c2098c71092c518f639ea028c35500a1031618b832b10c101de38592d72a0d01460d1804300a201dc0f187a30b9e432c13d80c50abe0d341178c2884f7010c3e1855704fe09ec33788ad22160d348f6832f1416200c962812b099e121c3fb825d177109ee21991a683c7010c0d1807700a205d413f8a9d18c61f5c1978951115a247488581e3226609ec38c81d10a7222f213dd163189a0cac07041e38c9a078c2b28baf04ba4ddc926839b1379078e5b28c150f92205203bc05104fe010c03b87a30b9e432c0f1866f257e3fdc4a887750f52247412e8655091a2ec20f1c0770086078c02840c58c9a30fc5fb8b650f9203145da407780ee19bc028827f257e3fdc3bb834320e62814a43914d182507060ee8a1880ef010c028807708ca09fc7fb87a9038209ec60989df185509ee02185c50b0a25720e0c7a500a2270c0e0422fa7fa2ec203bc27f0e16108c21989e524163d2c3eb877d131a20045f840518346010ca2a80510ad627f48884051834609fc021805100ee19bc7fb834d13b501de021805104fe01dc2328ff7241a276a028c27f00a219bc260405184fe010c11784651fee1e9c4ed835904f60142117c15304fe010c3df84230b32276c7fb87d71ace25dc5ae41a380860f6c2c18aaf0b96068c1ac8989045d160e2c1866f04fe010c3e28aaf039a3fdc4edc7a906b22b9a3e2c5830cde09fc0218aaf09833fdc3bb835913d2427456043db80860f6c7cf85cb13b62abc11743db87b62e4c2c1866f04fe010c0e686ab1e950f6e2c1866f04fe010c557804313b60f6c260919927720d0c609458380861f14500858304fe010c2f6931d10de3b447a5885d2489280674e804293fb157c1a68ae6917b306c2b28c3e902b04ec1a347c58aae202491987c4901317142f48f248f8b2abc119406d8faa01b2358c62927d519de39f86411f19167639b8b1c8a8f1cfc8e844fda1fa211425f9442872b12ec2e583b31bfa162410c8ced0c4a0e548dc846e83731c642e284331d121e2c17081b9216e44c2260d16322ed0f6e26083db06ea36521edc59d0e6e17cc37880e0851324f495d825d17850746043831703a1010e32680428443211c0f340d389e6256c1838847102a0dda021c04301a61af411040d381a6010c1448355003609646038b5f1402303c1b882cf277215942af8087180630141ed86d50ced0f6e00d825916be0dc4358428986aa010c00d825916be0dc487c8c0d0b662eb41674221a2ea1ae401283550b66302a069c04306ae0b3a062cdc1260d010e06980430d7a0d543e280250d6a006c12c83db076e49cc3208221051230ac39f88bd1f1a091c0628a8b127e30721edc02505d616cc5d64289810e1ad48e790ab19be125427e42218462296466f82888087034c1ac835506e2006c12c83db04420c5c32d90f9257e155c021913324f6151c533855f10121f5c86890dd115a1f6c314839b2216229c4de84872ab204ac1538ac90a2520265f98bfd13fa21822a3cbf7187e1f5c12287db054e229caac40438036096495f835906aa519c8cc880915c212a43eb804284430f6c1b885470036096495f90f906aa000404382210daa28ec5c68c3f0cee157ca774a3b8f721cfc75e91cf20762a72110c259257e155c1108a670abe28ec3eb90d121ba22b4314839b22163064613902522f128ee5f98bf10f76137c3d186c50add151e00d8259257e43e41ac835528ce2bc457c855f0e7e19048fd8ae687b70d641aa8371003609641ed8fe913120b5c2a343db928e006c12c8c4106b20d541b8919915a64ee42ab8ae106e21f5c19785e121ba4344885839b074218a41a3812b07b5278e3678bac818b0cbc06249bd95ca30645548a9c87b732c457283db1831196e3708f5489fb0a2411684cc87b72aa452c40d381a6009435e86b909f9034e00d825901a60d541ac8ac107b62d9413f90f916d626f412c92bf0abe21845b140d3803609641aa8359137a2d844f18ac1074229fc32d8b6301a6247a4f1cb6114ce2d92414c2310b1a278a069c8e501a513f61aa84fc8cef1e8c26f911510521ef412686c5006d13f65b485b316d9106620f82a70e0510062c08b56856b0e8427e41d185ca446a05cc71d25dd01b63148e9280874bd48e2871d060e47dc2eb912f2249006e06c806d16ea010c2ab801b03a21062021c01b08320364036804301720c5c899837704220ad406e874507b210048fb922b0bae417c52240b980361ee420c80d900da010c3678001080219dc51d80b888031ee435a8025171e146c75e40b99292243433b87ab23a9006e06c806d00362d5405c943480372b143e280d900da010c20c80b9158a100452285650abe000400d87d718ee319c9068c708037157c1aa893d12b641146048bb7188a2d9c6248c251292233c25487bb1baa51444b78c47083e0e6c00d4ac581b201b49088ac50cee1fd61aa87f48cef3fdc3eb8676958b100420c467786aa2fe220cc06d01b250d20b3c4251e7502761aa8a9c80db01b41aa827e80db02740b386d5062e01b20b3c09d0832155c0b381d1810e0b941ba8a8307b231320b3c043083202743678167004a1af433b8cc682cf106404e80430daa155c85494670ad6157c0b38a8d15b62b140e88b0482cf3af40b3409d8086106404e831701722026a33856b1012) (q (ReplayFast.packedGroup 6 0x9a403f83bb029a017a167cf3d143909fe17889ed053507c605a85d324c61aac0fe41c98f461c2c2708433206e56d487181c91b4e0b843f28da283db32dc66241698b8e4da45e24163897e44aa017c0430c9a00bc0b1949705d5058e01780430c9a0edc03e864d008600bc1db8025030e314c111913302d20382059c0b50e1627c42e984b12ad901de385886503da058a017c043005e43ac021807704fe07c42e887a3005e0c5ca33864d270e1f8c1bb873123321c34108946d059e15ac2af835513122b9c05980e0859f1f4c1ac8355059e2b84195c369146d09fe017804303ff0c5c7098eed0492025c1bb84b1058101de021807d005f00bc4f78042805f010c01780010e622c62017c02f233201dc0f894670086193443287310e3607fc108827f0ad6157c1aa898915ce0a6696b82898f763e2c3f6427f805e519c03b835906aa0b3c569836f0b5907fe021802f0e6201dc0f885d128ce35d41bb858301c20c1c1958169241607fc43187c683ff25943ff8a03059d07c6a338359059e299c4f4402f8086410c017419b8f2617aa017c043044641c401740ad915a50ec868402f808601dc8c3804304460ddc00080770c9a44cc62680ad0aae0274043916f07c200bc3dd8f8b03361f7c927879b07161052056c04304460ddc03b8c4d22660004056916302d207c421c851b0bf22e720b4c3770c8205a20f8c64d03fe07c47a540ad8086088c1bb800100ee19348998c4d015a0b441ec849b1e82150c66d81f186aa47aa056c0430446021c0568279197206aa056c043015a171c8998001025605040a38642815b010c1118377189a44cc32680770e361f8c823878d0f16164c21885f91b5254fa03bc04300ee129413f804300ee532439880011f3e193407080b3068202b2059c7a30f8502b6021807729921cc400080e1015a3e7ca3681f1207a02cc1cd86ef0f56276a059d1f7093a1ee492781c705322054059879713320a0c78c41f1808651b431587d32332174c90587c70dde42b44af839b073a107c62d81f1051214421ced06322fd0a26267833b12a502b6021807729921cc47cf800110ca174c1bb80e10b060c1c401846b100207bc6de8289065602b41a0c35910c64302195c7bb09be2ca2144c73101c20ddc3fd816986fe1fa43f5849d07461aa2056d46d2332482c3e3895f12ca1ffc728871f17920a2203bc32b0086174c05682232a5a089c03b816883db089c03bc70b220201dc0704169808602b4111946d091a174ca9682270682038499c94c70eea07b4905816909810d0602180ad044651b424685d32a5a089c070834107361bbc3d5839d07b2276a1a0c043015a089c2e982232a5a0384a36848d06820f641ce90ad068622f21cec7ab0f4e46f21a0c0ad0086088c11385d32a5a03843df859906821ee4927886e8683123490587c712be0d041f44299a49e071c23740ad808602b40b1c001073902b683880430002058c1cd85d306ee02b4a36848d0b06313439886ef0b3a1eac23589db0eee1f8a056c04306ee174c0568299217a31341edc5f925b50a660218377060e058c2e9846b08ba07f47f281b7013a31342fc87750b6e482c3c987c70fda257c4b2871d113e1ffc1aa8a191ca22ffa056c04306ee058c2e983db015a11ac3f19101208e42f414c843180020384218809d07c2494a218c12b00020384218903d0fd6127c0cd895c88631fb4168849d12ba4fdc1478f1887b7174c9d181fd028222520b1c04302c6174c3858475073b1c2c2e9929106ee440485e83db08c21f140188141073a10c465a44618e16440488280771e21058e8388162853345bc2c94163808600042e98f3902c6411c236912b1b5e03820b1c04306ee1f7414c81630166051c2ce8c4c85331f7402180011e720ddc2e981d50f7e19349d181fb015a1184070866f0c3e160c1198599053221bc1a0d20b06b2519c1a08343276a27a214ccf911ec23d447c0829505324d7c1028f691c66012c92f41638086000479c83770ba61efc326812b02c605542468c4d269a046429c94c70b322574437c6d5220d058e095804300023ce40a0886f0b0a25dc0888a8d02c525de2c288951e22249451a486f808619340009133010e2a0c2ab886f0c87190c4aed20b117b0fa451846438daa190c81e8f8c90df0ddc62685d3298e10bc33784c087d3237c1aa83e9186120062e9880103f5205623781f127411f0e3dd8f8b124a1f0c84341c7838e36a2401c5d3274607f40a29571112a17e4217953e900355c49d047c98ba61c6488090bf016a498c0fe81190f8b225417087eb21c51f0e0b681210a711dde7c58925273d1dd62fc874523ed1aae08c956a8cdf07bc2c9861f9fca0f6444a927f14e916762e993a303fa0464ab584c11129160e93791c88a730f6453a44c18bf210bc237953f0f26493a1edc3db015a01dc7c143db8ba60f6c9d144b1844e038421884b1002912361aa911088cb101420581e087b707f408c956b108a2252195c04304ff09ec2f685f31f0602b43ac427ba606291c43784b301c108a611593030d12187c114422f8fae0da449e41e392ce244c4b287ff12be23247f08ef0805f021c2c2916f0366051c05d81fd01c2074c1f0886d005e123c02d8414834726fc510889480a31fa409f404380a2009435e81870d6a010c326859d2332068c3558c528347) (ReplayFast.packedGroup 6 0x20144ed822303aa0c5c0678e5b0fd601440e281c3144907167e892931dd5070e4f2806104123db4180825720024a4c77c4051844607f42e987df1cb601c40d58149028e05040ba81d5201a3bfc2b88a550566401402883c6819f009c0ba91e3101e236c4028839105a088c03881b30aae06ac0a389db0bae075418b8323012602ec7eb8f0b088e11e424e80cf201a3f3c7d290090956082408a8339038a148c17340cf862e01c411181ab028e0c8c05d844703ee05d48f1880f11b620144558839105a22cc8d781d5060e033c235838125f62854342842b0a4e148c5598fd30c620e148b8926503860ab422c830488d701c46c78fcd0fc649942358ff9051e105a342c44707024bec21586e50e3e1b9c2568587857a4002067cfa71f463ea4256838125f61c7c215402782ea478c4058853100e204440288ab1166088c03881b30aae06ac0a389db0bae075418b8323042e240410180271f3229547eb8f0b093a2acc2c38f9701764bec50a84470d0a511c469402782ea478c405885303aa085c0678901100e204440288b3044601c40d981ab13b60c8c04a81ef1fae3c2c24e85871f7e3f147718fbb0ae23a9c7db8faf080a0a1c7e18fab0cf2009a2c3c5871dd23b841c08ea724ea3b6c1478ee68b0f00ec052858708963f247de838124ea10147e34a259f4e4a4c76c49e5a02a3c1401d928f2031276e04c84991fad25c662b802f189123ee7eb8a3c883737341f0857d083522fe251901e910f18ac12e836f068e5424443839b16ee1ff243ec31704d6276a431ca2525551ce6125879c8e032dbc5df94011821195645f9111183e159c62144d596ca02845da43d398d6326a125c24b09a90b7e16f876a870b019c0488483232d05e66be817907a50c862e891a92a2635c4272929c85b7435420b42b785fe3d62124c24904e107260e48c570642072462b873905b507261c28c010fae07241cd8c4b08661c2c4f28c5106d238120e4c749070a0adc5b78c4b08661c2c5159539177e097460087d7065e279421181c918a235446168c1f0d6e13448d24385870a2dbc1da84332a72218a1c2c1d512e10ade15b8c4308460e1461684cf09c2307c09d855920ba30021c2c1d518ae0e141cd90e308661c2c4f28c5106e219543f2870100e6312c70288258fae3002380c385073656d437b8c0104821f5c3ce8e050f42312a32ac70b086656d40db8701054e27346004385a1c61c2c515882521fa211407f80e0856f075474e417794560b5a06acc550c560e8406a84cf09a6134461c8c2d041e17a420f8177122e24c43758f150e3a393462841779b960adc62840d598aa0e841c2891b11c205dc95182b51872109406a8345211d0e1662a89350caa30e443e941b0852155c48f88e5070a1c7c5378c5090fb315435b8c51126a19546378c388cab18ac21280d50dd50e1649a9525083e083c1d084f1070a13e20bbc3a1123623846e584f918a2155c53740d587421c7438f8c51103647dc61685d702ee1d2c06a44718c56428423888f911f6246c46686550e9652e222dc713063e0bcc45c8fed0e02116c8c142918c560e8499593c50d6a09641489599117221f4251871d054e026ca6790cf08ad299e12c8a6695171c7c7614a318f4228c21b5c25d065e18ac1b581b72ae20d94a1088a0897712ec90d4a6798962dfc4da8c5728f2314251dcadf05562c0a4b9c3e50f7a122245fd11115e90c3623d844912e5009e3a58027100a203445f892d061a1b0c3728024884f023c21346158c2a072c98b4a318e2a428a510c31704d6384a3dbc7b701b12876af68ade940b12849114a038062007c1384a018ba20c6a4f6c26713da08624fecdcd1b0927c66ef8b4893d30ee441586668cdb0dd44f442678e2e18fc133866c93db1e5c1e2899893d346ac8db4255849a09524efc26b137d276e70980d8937f1a4406c49bd854e51e24c9cd0725ca3c524c6c7d51edd015605b801f00aa0f0a4bbccc301c112f68bd8f6b277a0a9205ecadf161a054c4bd80bd1a822b4214fc95b11ca0f9c2b3936b04b20a7a1c6c70f0dae12f41da8ac7252e52dc43383e1071925763ea85d902a1218e38a863b046e10cc91b438fa2f60e3c43149238f8e25943ff913a8ecb134c3ea940b24c215b41cd8764918b052c06c48bd9bca471244fd2f50ea61dec3b98922875b0eb4507910d1fcd21be1cd92a090c740c40da4815974e04ec66a480399a604ec5d24801836e28623fdc12b14151f161b894368f87156449f477797b604ec5ad44c187660784a9c84a309811bbe1b894488d671f5c5b9418f831e39740c08fa0831f05f40c78e3a8d571c7c7e546a9837e2862337c70d0cde121c12c82f705e2026c15381e920065562337c887111e2274423955903d20a9c04d82448c8749a4065461f847223122f5d33d0885179e8968ba6886f1c1c3708b8087bb10dc1d483dc8b5b1f5c3e98b008b3b538c15a459386d20dc45bc458386de0da45e7456b8276121a29cc25d21a1130620f946289631344a0385a2891b1f5c636447589a21eb49694461a0d61dec3be8f930cb1095612a862c82af17640ab445d993a325a218c25d01590fa602c8270876f0dbc2f343a3855611341b2439da1ae1c0c24d80e08717025c04982f28683127c20a42eba03a08b45c342698b96560435980e08163025c4c9405f8162))) (q (q (ReplayFast.packedGroup 6 0x1f5c5568941266a35420c9c4d3074211c40db81bf174a173411581fd03f6026c095845529260ad20a3cd051a16051c686819319ea037c8d08ca9084a0da431587d718a238948478957148628cc38e88f5054e233418b81c519fe206c67384d729a9071679790951f6a0e6c673809b159251920c9c0df1a0a051c8d08ca91a1a342c27085c30326107c9038ca906d218ac62883310fae037c67f895b148622b446782a728423ed412c809b25f1064e2e184e106d234343eb85bd0b6e21ac2eb85ed19ce33fc0a885570ac20e5c5a141479a1634140a380df062633d465484250e2621945d281bf1432037c62888a3126e0d4c7d98b43054e0baa0a3d1a101bf037c07acc5106a62eb45a140df838a03d45d2814719fe2fa41b98c511a1a074c65480a109520cb41a98b4301be3414a9381f5068e04ac0c98fb9010e16441cd8fda83eb2fa407a8ba506e622440c987da81bf31441a98b43038a2ab41dc87a3104e1b74043859109be037c7af9115049a30820e9c1c50f4603d45d28c5103a634140fa87d50fa633d47448d0a83eb0cb4a938be906e622b48858353068e1fec5a141d3838a31445568353168616441d641c599a603d45d2814717d20dcc40181c519ce48e40c985a2838b03d44018c51065a2e945f48373038a34140e98d0b0fa607d4456910b068e096434841f583a6342c3e981c51a0a03d45f48ba5195202844018c51065a334c1b988ad0fb60d4c8858849168616141a385df071e096410886dd010e000c35684ea83a7071468287a101ea200c6698ba517d21c2431d81d319523acc050800317a2046c08e906c83a703d45d2814719fe108c67a8019191d071607a880318a20cb45d28be906e6549c0e18347195222440e28d0b0fb61f542118cf4838b2fa407a8ba506e61a3a0e1c44719a6200c9df8347241e223c32c88e51e99051e0a38c5106a629645a14147828e33d40d981c31952323c5f480f5174a028455681bf0eb617246698835107e23d4a4688611a15070e0d985cb0eb506ce0678c50828f314429e80ce820f093c8ef40f581ea314482180ce81eb2fa4628832d01ea342c83f8c8e81eb041c5f4836f01ea32a462881471a0a1e8438483531686525c6868cff155a21849ac8ce72472257467a41938fae323a0a3c10719a62fa41b780f518a2549c9df846121de48e41118147111a224448e8e16828f0dbc19694fb068d041e07a8c51230e033a07ac0f5155a01da07acbe91a16553c64740e78bb2256c19a88fd04225402069c0a101a5039612c83170c35033e1a98b42818f2dbc09d8c1e81870964108884911220d1c19684630e0101c630e87e10bc9005e74e85ed0e32172c3c685b904d2130c05789eb0f9e041c179400789161a1c9249347002e001cae483d4804f009c52a8ef4808f03b4943402793b6088c013804714aa021c0638e651cc6398423d83810fd639a40388e67052a0a3c72e8a071cbd01c63a592750cf2230c45d802f00a324b43614047864629547858223010e033c038804710a2465450a851515064bec42980e501ea120c1c0806714aa031c048802702ea0c5c02880c3082e0e6c0738821040a392c93a8e4881cf19c48ca8087207e162c0738f3524ea0c0439440e7862e145402882231506155c3d6867113b634fc75b8e4b135a19cc2918287212e0a147378e8b04a61c14012908906764b4a061c55710a2465497d885711b6213c4608897109a03d4241806701220a3c20280c3040a24540738e971cfe2e1429a834b084e2a541ad40e790a2465497d885711b63cd43928b851ce5030e7258f351c79011e07280f500e2033c2418381010e009c111817503aa0c5c061914b0c0e081410180e70b0a01440d58ad71c9607bc70a844b008e465479a92751c7a0a3c72440479026235c0238e3f095a10140c940e794aa021c4ed822306462a0c0d98e591e82074a072c071019e0e040338a55010e031c01380e509423ac40e1885101ce1614a028295051e39b45038e7881cf05d40ea808704460c5c02881ab1c8a081410b80e7028e07bc70f41c3a32a3cd493a8e79051e3aba0a3c205028e021c7588a55018e276c111817503aa0c5c72b81c31c3e396c0738217109a3db412b83011d0d070e69a8317064607dc05d94ff2522105c15e828f1d0e49c473c40e594aa3f5a067ca55010e031c0138e9b010e29540388027044605d40ea8317064603d41408f0b1f06014424e85f903563a7c7208ea30282081444a82171ca6214442688311eda49941808e7521623a0a038c02713b601c452a80871d32031e24e8fd680e301c41918a551f1501c618b808700a2009c4ed817503aa0c8c52a80871d4a390c07a8205042e21440388f0b1d5901c64958f351cee0a3c0e18eaa804f009c0388317064629547c5805182e607d400f8278804f01c44ed8223062e0c8c0d58147004e031c07680e501e24034780809301763f5c223849d0942402c80c838100a222d4460842b0dca1b9c2c340519c4e49d47fe828f202d009e1118071036606ac4ed817503aa0c8c8f18805100e20344598811125a009c028809503de3f5c78589e5093a033c8068eff201215c480284052026070e33c874b0d8600bc35f40cf819e00ec94980a520160c441c0900724ea101480b40cf9dfa0e0475392751dee0a3c7814051804e05d48f188071022) (ReplayFast.packedGroup 6 0x2bc43e9893d05b21e943d392cd15de3c1c57140438f7e00bc576800f15d62b942b2807f13121cb4146804310ba1662146c70f064a1dc40128cdd0b66100c8fa407f80fe2bb49b7802f15e901fe03f810ba6de2bd203fc37106de2b0443e8ad280872bd470482d90f6a1e9c1cd942515dd003e007804300fe1f4457a407f8086003c4f7807f0fa22b4203fc7d10216010c0078b0d13de01fc0cac7190b9626cc86595d9002e2c0c0e7897b02a62cb40df8d5e80ff003c0218195167e042c586915b16920cb44f78a1d051a073459382b1165a1f5426b8ed500fe033a158ce9d07290a36021800f22b62d241b889ef12f60d1c4468891123a032c06783710a8e16b43ed4195801e010c0858a311619042e0858463001e1f440218b3f02163d545a4817d16360e844d9837105ae2c0c06787d71c0905f64d98123a04617243d187e301c217cc25b88d08217010c007810b0fa22b7a085c4470086003c4f780a1097a1f44061812302162d22091c9ef0142010c22384bd0fa2030c007812304b24ccc50e4123801e010c19689ef0142030c4d98373024616c43298b3f164e1ec40be81951aba43720cac17706e61d4461b887905b905f606185890b920e6c6588219245e047409584cf165a485c1a387d51e1a2244327878682ef02841b984571196233448d943f0cb1048e4f780a10086030c007832d13660dcc06787af024604ac1a3888d123a032c2d88b3e82471d2406189b30b62140459f81b3099e35748d2404393de010c007943506aa2624091801b15c609ac9de92cb0b622b040a9915d15c9048e4f78043146250d2061c97b22f9003e1ac8353001e15fc515857d01863f5c1ba89fc8187003c2bf8a2b02ee048c4f7828706e204c48118377053a0384515857d096e0f842f78977052e376c2a685c10b960e6c60f816d18723b7cabb80c311cd048e2be9023051a0ddc07083e10bde1534091938c82ef408c20d80e0801f0d4c007407f8a8e0e52007c3590fa205dc1ac835313de1f4414380cf1aa230b4098807f0aba054c60f813911ba003c6b5817d030b0cbc600417d89a224fc3fe82590c6218a462a93d51895003e3e880cf1aa20d4c4f7828700fe15740a98c2d183e134409c88dd11d2239c424800f0ce605e6acf8c00801f0dc40988c2d1aa2033c297815b030205f40f4809b030a570c158800f07e20fdc0bc819485630fcc1fd83ed07ae06562378c10830b026c7c38f891c5a10342038f851ef6113c60893811af6315c35b8c4a80ff17244f787d1050e0d4c0988a2b019e16242d8810b0d16312c4b886b7032a021403f8185023a100c463861c830b3d4c0c28f90850f0d4c1ac8b6e84f71fb40d18793172909a6a1a950b1895085e39f87b9042d095e1dc8cdc84a7128c20f90fe849f05b40908a7483df014c08c81ef029d085e31c8709260a3b349528668833b4734149870f232652dc1c982da82d72abc660402d89a605aa00ec02d012e007404c82710e1a1c0a011c035004609c2077c0ef056200fc93c4123833a48d40b881231e4d07b60f692b2841f25345194209841230541a9858b162108266648355182901c62f880708407127c24a841283eb0da464a41f3a092424c343908083a7412c33f9082838b292c98541c39f3a47a418641b9810e06420d9c1b31ac62cfa0d9c6b91d8906b67ce844906fa4d84403411d82a6053c08e850a81d71f840f990ba814b03ac40c80a4832735a43f14147845602d438c85cb155e12ec0f881ac824b0cbc12e93070556245c44e8360820f1c643e490cb25b2089c3c592d705c103d6709916b1dd9037e1d790e70785033e64780f5174a0db43eb87db114e037c06790f52ab103d606f8c5106a601f45a140e58dae27a2067c1b3019e01f406f40cf974a039406f8c511fd2033a072c0f519a6039467a81bf038233fa07ac0e519ea06fc1b680df01ea1f5c5c98cff01be31444ad88fd238e0d4c67380c51685039606f80f50e1a03947238cd281cb341406f80f5155a03940dc8ca9063e0da42788c51066202ac39b81c308b6096462e40e581be03d43868aad01ca171c82385051d7d03965d284f11006037c62880e506a62d0c7f48ce709a213c491c905c81cb34141b480f518a20cc406f87bb0846139c08885f71952070c07282b90dee4f3c83385bf024a0cda07acd051a16051c6698107083e07140e987a51aa203d4273819281eb3414685814719a603d43158107083e0da40e281d31aa21f5c06f8c51155a33d42128ca90e3207d4a9c839b25da0d4c35a8ba3168507d667a8cd3174a200c0e781bf03ea2f3485181531abd07d600c8cfe838b134c0e28cf483a70da43158c5106621f5c85941c5899e134467387bb032721ac7f285f70fbe25e42df4107820e03d46864107828e334c6828d0b0c56314419887d703ee041c67a84d3128235441b481c5211e1c7416841079a16051c6828cd3020e33fc0fb81930c56314419887d703ea25040e98d5083ef1f5c82741f5828e334c2688ce71a0a041c67f819303a74ce40e2cc51155a0d4c7d68b42832734143eb8ca9277e0da479741079a16064c67a85c103a607142688ce7041e17a42be915116b21874ab28809020d074e2e08d0b114224d4a92871d0bda20043e641939a16134c0c98ca90b96071447c85a70b4206fc2eb827b174907163158c510662)) (q (ReplayFast.packedGroup 6 0x1a42c78ad10b122cdc5a4855704062d1c3e98253161a0dc40a842538f4605142e190ca8407051403485910b1e16245688b370aae1c3458187d706da498425189f1076643ea0a2c0690b22163c59680690b1e16445688589166e15dc593811989ae176434f8b0280eb01a42c785890b222b4459b8b490aee2c9c2ab8075165a1f5426b85d906e2054458687d50ada094c9304075877201a42c7859115a2393c0958075121a244c444837101ca096411b8b470fa6256a072c347065a2bd203ac3b91c9e170c27080690b1e16242c88ad1166e2d242ab80e5283a0b740a783710bae04644cd85bd161a107c78380cf00ea2d1c3e989dc81cb0ee472785c309c201a42c78591169226d411b80cf168e2c0c483841f1e2a24dc51940698b2201a407291988217451c06c40e58aee164406986d7158651641dc819d081a47f2035c70f01c901a62c4858f0b22042c2c880691452034a034c5770b22155c0348145164201ac5828f0701a501ae03587ab15cd05162c8857700d22c8c01285570f4e3c3c38f906312be259420f89190ffe375416384a3160a05142e783b3227a2c7c56c81e384ba4c1a034c5910aae00943d4806903c6080c1828b0906020edc8668b3a860b16442ab80250f8e25943ff895f0fa63fdc117875306e2128c1848af70b22155c2e783b306090c261b78ad4860b1c640f089231595080e2ab859100d2078c3d48025060a080c7fb43058f460dbc180871f160e3f045e443018f462c247e08adc84071f4c58490cd005e0d5457641e3804a1ea43e3895f045e2c044b287ff058e257c38f9119133a078a035c0250f8e259c48989650ffe1ee403540698b22034c2c886c906aa01a20a2c3b90aee16442ab8b051646173c38a8f0712462c8207dc49d253102ee92784cc80a7155cab7855705be014c05d83010f464db4190814d05d60ee418d85fd093a459a05dc55705be1e8c9b68865064205340a2926b017603ec1bb41458aae1e8c9b6800110ca1c24190814d028a0ee4167850b006a1e4c22187ed1efe07f411380e10dba080a180c7a326da21943848321029a0bac3f991c307720c6c917850b29621e4c22281fd20ee185cac242eb91e21a748e1875880a70ee42ab82df0a2648bc2858239023a1e5c01083c500b2014c06c823708860afc40e82e7968e0ac416b8a3b1e350b7e6198a0f0e2a515c1df865d0a264cdc08e42dd89c216e4727941d206507be42284e11c9e07bcada42db82764c3a16ccba7173210945be42d7a5d62d1a168c59515050ace9848c9285632c34ae78ad085431c1c16f885e853f0974625429d9d2221da146c283054109ce36a80ce83930f943de87850aee46320c6c631064d060e021800f26de0d4c085d467166d010e007804300d20d649b78c4281bf072461c406980d24dbc0698a2b01be0c9431b936f00d2034c06f8325145647f42da808501c1037e034936f01a6315c034936f01a6312c5158043001e042c3dc8c010fae0da4197822f0fb624344488183068e096412e8bbf062e4b3c1528211010a3fac81e87ed1c26175c55080de830706240c681310c160a1c2eb873102ff40f48fb410b80d24dbc0698c4b019e042c065891d14663002085c04326de01a40698c4b019e042c06f84a90d6e003c12c825d067e2efc18b92cf054a0a7445e821118023fac13987d703aa05fc0c1889e82171adc3148043001e042c5df8317259e468460f8c0123ea04d47f5902b0a91042e12e82cb06de315493b81c90faa30e2069c02f286901a69b7804301a6037c034835908c628ac085870f0566007c8e1835908c629b41b7828d050e084c09880a101863264421428d8e1e0d64515882501ca0a7c8a7410b80860d642318a6d06de034c06f8069001e315c085882505620b441468a3685a30dbc1ac88250fb6229c448818918020af624382cd2ab10ac6021835908c629b41b78c5701a6037c0078069021620944a889370fb62244251864d1f7205fc1cd818910ce315460082ab14ce121a0bfca371f72158432a839b27b230b2085c36f050e4f441098131014242140bf406981a6010c9b7872f021601a2146c5610caa2804616406981be0d642318a6d18ae0dbc60087d7065e1f6c44888a700d20c241bb8211146e1d8caac818d24b6121a034c4a906b23004117890d1de63a3c04280688217010c9b7872f01a6037c183831706460d645368c5706de3004034c4a906b228ac3eb822f12b61f6c8e2894911ca22443ab871d051230b42b093df12ba3ec451b8c1f18720a1c0c483b9245e393c034850681bf0d6460840d381a6173ca2b871500860ed436888670cce09643c887cb02160a1a069d4570e2a010c4d783b50da2219c33382590f221f2c14380df0d26034c085c359229e31541b887d307cd034e1098715076a199c4338f07075e35e4619834d023201bc2ab89ff0bae034c62a87d30ddd034e905802520bd01fe88e83bf08a220aa021c043051a2b9c9b78af5005e2bb41a683b91066226c03f8ae301b24f6443394710256096456080d302150a369b78af5001e2bac1468af1004a1f4c03f9054851b4dbc57a802f15da450c021410b84d62b4a021c10b00fe2b940078aeb0aca00bc57687a100862bcc1469319004a3374135870907360ed4a058ae926b22b040a991db1dae4572146c02f15da15945a7839b10ce) (ReplayFast.packedGroup 6 0x3f743ce4361810e161420a434f8c5214e219fc05906190ce619c86e306610cee0348e1a86734dbc198c54116050c462319434861b04742894309941e0362182c5cd0c250c0e1dc89ec8603138c1ee42e78b8a0f6a16ed20b1aa10b6601885e285ab1f4c8a942a18faa0d3a14fc733256909ee3d08bd884e31e4490e425382d2437a128c0850df501262bb804883b307644da4221a3fa02047a3420385424f520ddc6312601067618b857304d61b6a0cdc8df11ee00b20c4c6b503050606545895082c31f5c0204145914e496208cc15d0832058207fd08f25ea112497640e7a2c61eec3208e6b26521cd499185f71e8a10f43ee89108083039c640858b0081039e1aa8bf680c704d452b404195fe0d4c5fb401fa24e2e4200bd31d003e3d3c3e784c9003e005c7c1403b80760104798401f802e17b42e080db003e1f3c24784b3092a09ec28f401f8eea036c00b85ed0b8208c4115851f091e071c30e87930f1218543f183750bfe007c2088182803f00c4242801f006209c433091f4802f17b498e85c10bfe0b0c30980e7028a13bc00b885b0b6e03fc24787750872126c24b88d927b6072c0ac87cf1c0e155c018801f0462205c1ba904705820a1424882ef04b2060c20880d312f6030c01481191c6a388c7158e291d02018c71841198606060458d8d15167e53dc5a340ff8b8217b4073814509de16dc98e8017023239c43c48e070a363d3c37c831d0f9e03fc12241458bda4c745238f750b82066c92740178b82005c86541198b8217b407384ef0b6e10fc01981ca81cf17b42e095b30b761f343c684ed214e126c738843e80ff121c60040758dba01fa035c58f00d23f8c2c780690b1251a42c780752342039c3ea806b0aee155c08c8335127a17644868ceb0c22327a08cd1a100d215dc2c787a30b261744738836918e60acc0dd407580ea155c2c7857700d2039c08c8353185904663ea95af0bb2243c19a88ed06de440c5df40e784224b3c0348075042608442c782870ba21f542c780690aee155c2c1893d11d6039c03485770b1e164412c814501c6440c08c40e78faa22b48858353185a300481280e6828b0ee436e866b1aea20aa03ac58f00d21624a34406b8b1e01a42c4819d0e82160c8ab820300ea2a4c5f1806b19fa0974456910b03122f0203ac58f033a455c3a08583127a255c47588f500ea051403485d92206425420f9231028a135c2c791570e82160c2e885770f46270c59e87f3019e48843d689c5030a1fda101c19d028a163c2c491570e82160c2bb820319c22a4c64084d700d60cbc67e8b3d019e1eb43fb42038aae0cd42ec8074833b163c0348fe30b1e15dc2c48069033a1cac2ab81ef06e2129498a906917362e4416c81ba83df1f5449e890d040604c41e581ee84072e6cad78b9083df31ccad78c80833b163c3e2858900d215dc2ab9157138624f44ab88ad11d6243447a8b3d019e080c0ce8a0d1aa23f8c03a81ef09ae320419787f719f906766748d0119f217640ce42038b1e455c03485890c623f8c03a81ef09ae535462140758aee163c03a8c2c83df440c8e38b6f037e30020cec5e71a0105162c78fe300d10466a768ce481c70a7c5df407586a601a603a81450b22163c03480e315a216242bb8b27166e0c4c08c8b2c828b16442c7806901c601d42bb8b270b122cdc0a28b3f143a06745a38203076648c40f7841f165a425447c89f31236033c9fa9202840701d4034858f0b2206745a38145143a2cfc56f80e315a20dc458682b104061dec31480cf213226aa101c7690d6a102c16a83071b2906762c8858f00d2051450e8b3f01c62b441b885890aee2c9c59b87d30c56080c437819c840716442c78069028a287459f8adf01c62b441b88075239648c404d841f147624ea0cec6e515a20dc415881771c9e04ac11c80e5133e223c0db822082ef1b9459682d709ae4a9a0a2c5910b1e01a407180750aee1c3c36b95a7158651641dc8a0d0762480c31f93bd033a0afc8ef825105cd038e03a87410b2201a42c78075136601ac59f8577164e162456f85d1166e1e8c9108b03168e16b407181451659038e315832f06de17442ab80e70a0650c203ac5570b1216442c78069166e2d240718075161a266c486822f160501d603a80690b22163c4d983b302ee2cfc4158715288905de2c8858f0aee162403a83b30ba201a459b8b270aae19340bb8b2d0faa130456f8a1d06de1f6c44880e50256039a0bbc5d10f4607bc5a390cb028b2c0c1b4832f0c5613843268adf147628741b594210b7a24d4a7340e380d216442c78589166e175c2bb8b270bb22cb458183690fae27fc0db92dc80eb01a42c8858f169216243d18ad100ea2cfc0a285c301c6175c434841f02ee080c7388b4684070dc4847871d0e3e47dc067417795a20dc44348b3f15be28740bb8dc7086604ac5a380e50fa6442c2f0417795be2b441b88869083e170c2708b49166e2c344f88eb928a205dc466839b12a20b744c140e3828a170c27080690b22163c5a48075167e16245688b370aee2c9c4d9855704062b7c1b98253168e0c0458689f105623ae44cd81511ab23554486890f0ee61df42fc840b081a0ffc46488ed0a5203846ae8d1f1a9e514424180e30d6e2d12180c3b309fa371a129cadf06e62cdc3e985e124c2442c4f88dc70256287407242038b22))))) (q (q (q (ReplayFast.packedGroup 6 0x3e3c47f88a7019100a6055806301ae0234045802910ca275c1b880f903ca20fc44e80ea81f3018c05580d7150e00dc4d8802910ca1e8c0468091011e03e42d390950b4a133c53b86030af61eec01581cf11e63f7a07cc0ab00c6035c47f88a701d7032451f40d7a18e162c06b80eb006e163c4c740eb812202347c788ff114e23e447092fd0192262a06bc58b006e265206ac9cd147d02ae046808b00c6035451f80c9114a211c05589d7106a00a47238a68815728fc06488a3126e233443a808b011e171c06b8aa314b63f544fa8ab5020e02ac5278fe11575035e3d0802926b1035601490c70f3e4d6406a89bb06a6165c4bf40d581aa170c82040d581aa431c098813b0b2e263a06ac371011a022c0f3883f113a03242c580371315018e54890c714220d4c2cb8996806f0d4c01b405f8b8a432a01bc03706b205d4021805f04e500de01b805f82ea1b8c021403782ea010c36e80368093005c0d1403786b2312c0ba80430d6a1b8462b805f050e04c41b8806301c605d402186b506b2312c3708c57009251a402f828702620dc40318259042619c418b80370056054c60f8655026630448c29097053610447f58f6080c702b43bf8642806f05d418b8359009251a402f828704260dc40988043185a15840f792cf006e300461c90e5183e3cdc83d866f234208e421f405f86b205d402186e118ae0124a348c4b145619c435a8825069e0f0418b806301aa073402f8c2d059e15841318e13285e4b3c60082110655035618b8c4b0c5228ac0ba8c1f0caa04d452b8c111c2602cc776825918aa0a9c355406386b251a40ba80430dc2315c31486b50aae1194a1784a901aa15dc0318c1e81ab05d4021840b082228ac2cc8171031601ac39892cf035202c66de80e0809305d41ac804300920a1c353822b233643ac208857d02e20a54071818e80930d640ba80430dc2315c0248c1f1456048a024c371026205d41ac8c4b0c52010c35a8c01065e152412c80e3259e0c5c108866f18aa035438f8c11064e0a9c8c2403786b2312c3148671185a0b74268813902f22372015c4df0f460d342bb80b100920eec01b91f30f7a1e148f381c907ca00c401587e1024213a41ec8a1f23f20bcc4a286d501f100de0a781cd0236448c01780cf0c5201241dd83a9073602c42bb834d09be1e8c3dd816d01d61f8412a8285006e035c8b1829922ae164c0428235005e164c8ab80cf073646ec35a917281af046c0179123016215dc0b69473069a03ac0e680cf0c5201241dd839b0062164c06b823584b24a82075c1cd00920eec1dc80b10f4653f473880ea829f073402483bb016200ac96f814f29f9073608d9123005e033c314834d0f46174488481cd0e8239c411a818715262af45288a891b022ada11ac57709be02c4a8987bb09120f8475f41cd8aee02c40b6411b80920ee4058912304d103ae0a7811b14e90126a328317243e073402c93d9016243c4095804909be15d42bb922f069a1e8c863869704724d1408b80d306ee0f0c108830b01d60e0c11a8ad114ea0ce41b8866e846b3874a1741cd862e51943f093d9069a02c402482f1162a0bda058c0b128ca1f8418b838b069a15dc90f91d3039a08d40a184df0d8a43640e892cf130e43b41ef83990aa108d6a58855314690736058834d23a600d411a86cd175900d601a81cc846b02c4a3292df16a602c490f946525be191c18083df0aea15dc1a68b250162519490f81430fc2137c36290d9069a1e8c17a862d0c8e0ae45a9833729f20f7ca59909706c2021c14d83191eb907363868649039902c611a80b125be4b3c1168298846b02c43868984839b0ae41ed40d78fc20b0431640b187520ee426f834d0f461eec0e680b1049a0f7401580d701ba08d42668761066e192a1eec0b1010e0ea41ee40b1a1b20d342bb875f039a0ee400d83f707c20fbc86494730b263eb40c380b1046a294455e8a93060e3d8a1fbc7bb09be15dc2a585fb0aa21b1486c834d0f4647e44db862d0fc253f487683f1943e0dda1eec26309be1b1485743db8dfe26a438143d78bee41e4ad243c795ea06441ec8557151a2cb436a83e512d251cc1e3833106d21f6c45380e1263e1cc40df95a287ab155c8638655078e06440b682990e620d4c4bd95a316362cdc596801906610ca606b8329086d0f1e4d98a6b0ace2a4a0b6c4e70bee1e0c08893cd2aca0f7c1f09079247a42340b6843f0dea1f7c99343c58d6e05ec97a83a109190f0e7f58376869f0dbc1a743c181a629b21dbc46713a640cc28643af8faa3a4a1d6d32b0f020ad219fd541026204d45b0423384462a0a0b3c16714b208ca0b3c09d04660cfc2af8166867f08cc2ab833f06120ee41aa8a0904ca1b74413826d133218e487b433f805e54420b3c35502cd08ce01283ad04661f4c1d7836915f508ce119855701a60c242e486a7001e198c19f8cb085d708a417543af86aa519c1ac905515cd0eb6599802f075a08cc1d78563134a16c21d7ca730b610eb6671856316750e5e30f806e872b334466595de836706cc5a08b3904f71af40674129825209ea1c9c6b70c010e3e02e856e84af00bc067416782ce162c62141678b2200bc61d87952b420ee412b88c5185e0f0436e8a29010e09ac25e9075180e30fc74684d502cd0e165db802f177d013e2f88f090a9a350c02743738496) (q (ReplayFast.packedGroup 6 0x25ec568808f000a0b0c05080bd018603f476b93d1277a02fc01082bf0a6e11247b38f79058a3dca00ac005002a0ce4197808a802b023c00280151442268c16b4015819a02d42e9808f083e1a840f88211073600542518039166e02ac0028b47167e18ac3e9833906d24bb494183c70365033601c80ab16922cfc161808f163600145a38b0d13e20b5c1d085c7019a0cc4047841f00722c6c59b8005168e1f4c1b489cd115a06dc47092d129a22c9a066c62b03aa1f4c373833906d20ab411792a11f72252412f80e90ead02ae59f808f00722c6c59b80050e260c7c055891f1242233c4728891019a0a9c77695b705e62c3416b825901360e84a68935908ae0ce425180a9090d033659f80ab123e239448b8931113a023c20f8b1b00722cdc0028b47299e1c740668b0d05ae53442e38b2725a2034419c40cd9fda0c7c77686f1096a3caa055c31f011e107c58d8005168e0a4458685d3016a384c06686a0811f02ac06b8b49011e0a9c0028b4701d62cfc04889d081d700144d9826f00620b0206bc08f054e02ac06b893714660cc206bc005168e3ecca3c8b3f0022033a047c0ab163600e40028b470fa6023c12c88b901ae2cfc18b918505de2c344f8809b0122068206bc5730155023e055857301562cfc18b8091000a2d1c58d87d30fb64dd44488b0d01ca3bb44bd408b968e41fc56f405b8d22287201cc0050116023c01c801705ae016c56f82b102fa25ec0a980bd0186036c05f80fd088200847bb8f65057e0b147b8405b800a023c00b8b2d161a00e45688b471366016c2e48303167e18acaec8713169200ac0348b2720ca033c38f8a4d0661016e06a8017165a2c6c269803912f6023c58685ff000a2d1c31581891e3d00e601c805b134602ae56f8005168e553c19c405b80722a3c5a4808f161a022c0028b47165a0b5c02d8b1b0156035c4da80ce81af134c11585cd1e2a29ec49a89390bae238447e86890aae0e9a055cb2d00b62c6c2698005011e00e45478b490b9a2c345a389b307361fe42eb920514f623e406788e12736155c832405b80720ee401c87a1011e001410c822b0b9a1e4c3cd85eb00b611141af405b89ca08ac2e682eb0a0622540fd4039811e02ac01c814d00d20baa01cc0ab02562cfc11585cd011e2c340028b4716360e8401c809b03fa06dc00b8b2d2aee445ca4640398156023c7ff805b167e2c3458d83a1025608ac0ea85ff000a035c42594b52b8a055477d8e19007219f206bcb0d000a2cb416b91c12aed02ae0028b47167e08ac2e6808f161a55e40fd809b036e02ac0758b1b002e2cb416b80d681d7173411581fb036e55e404d808f0056041c59385a9000a2d1c5868b2d05ae135c22a8fef2141035e1d091b1291902ae2e6822b03f606dc0028b47167e023c5868adf07460cc2047c5ff000a2d1c047814715be0dbc05580d7167d02aea2b808f95a206540028b4714622cfc0478ad106e217fc56f8a1d01f1022e075808b025602ac08e80b52af10476055808f011502ae04580eb000a02ac48b889d067243ac568897b143212442aa408b81d6096404580ab12422244072837121d62b42045c0eb000a2d1c12c87d301162b441b8811b91160392045c5cb0456022c93140ab81562cfc0028b4704b24a8c1cd80eb161a4f1458d85c9020e01a402c8229023903ae56f80ab167e00140758b46820f0e6c67640f981ca223448e818903c503ae1b785ff01af0ce40c48124815702ac3d085ff01ae19840c140d78fc654dc2e4897a81571e8412c80ab221603941b7837115be43cc56840ab84d60cc456f8935000a2d1c5478b490bfe0d7406786cb0305001619c80d704b202ac002897b090e442c0fb400581ae09640558ad106720da43eb8005167e252c5a489b301d62c3407c910b01ca04ac231826d04ca2b7c1588999020e2cdc992815d119e0a9c9588fb4820f003c3318f2881f307dc19c40eb81d6224419c83690fae1f6a075c0ab0c3e001459f83bf01ae096419c836913660394095910d2741035e0028b3f17ba035c0028b3f0c7629240558005167e0ac475980c281af001406ac463167d02ae0028b3f0156515c58640ab81aa174405540d5800a2cfc3848ffa816712a411b93d507361ad4797932125e902ae2e38b2d12962d240028b3f0d362cdc19c836913660f54398895d015500161988af501662b44048894b169219343eb80d71cd6175c0028b0d01aa2b7c50e82b101d606fc5968017166e27c40a88fb90aae386c1ea40eba63e228c4528875108e422c0f28307225d001606b873f1cd6175c0598ad10e6a3b2400282a7165a107caac81bf1fe1035e067894b0fae02cc5a480d50c9a2874065891b15be178456840d581662b443868317259e084406b802b01aa2c9a06bc0b315a202444bd866e81ab57647238b3702ae2cb2059c339065e0244326894b169226cc0598a1d00ee2c3406a80cf0366190c359812b163601a419040d59366190473587b90e6203260708a0509321372059c9b30e1a02cc7358f9b1d7d02ce386886516360ce4048864d129626cc06781b30d6602cc58640ab85322c9a048c3690661023e095897b011b01a4093408ba342054c05a956c805300a4046808f06aa27344fd40638faa5052014c029013e023404780d4805302ac03180d7147e024404680ab00c6035c543802914d2) (ReplayFast.packedGroup 6 0xf5c49283f305fe1d1a0a9c1530f761e84333879d049612ba0a9c7bb0f42197439c854e81a31934188814f01a2054c0aa8091277a05f400140d181a205c40bc40d1829e0554048816d01a205c6326831082db005c3df816d032103469de8171042e03441d2821d0f4e1aec7fb8d5702fb0d5401b91da82e32b340b84179806e09f20bbc037008502463d0809082e300947fb87ab067d05563d0809101b1053e0a7814d0611053e2e187a1029a48bc33287e2829b00dc0344147990e320c78a8c8480e34b9c3dd858500e23eb209cc02f000a1f547fb86b5004a19dc3fa40bd935a02f209ac7ad161504ce0e9867b0cf240e2098d1b721a60b02068c6d701a1048e3d1824d071e0fa428740e794d6039c42e832901ce0dbc1618c6d2112048c36780ce824733541978a6b10ba18c4193871d116d039e246836f12ae22740738cd518da0cbc76040e7983e048c535916319ae12341b782c313aa333c12e927706a6033c00a80e7216223ea092c7bd15520f9436a86452b35048e66b8037002a020612c8c6d06de1f5c3ed8891090e04ac197907f19aa0b0c5358121019e49dc667863b04da09943d082bb10be4b5c97f87e701020dcc0d54121842e39ac39f864100464a94940870517aa022e899808a823b1c74193411b94d61c3c41e80cf04d62f6c1b78975183e1c7439b8c6d21120cb40c68cd481ab4b3c4be85730d26207c06a41078f422582014c029115d04060148bca81fb00a48b440f9805214aa075c029232103a601487ee81cb1d9c0d5801481af3384104893f173503561338237058101c627383e10bea152a035cf2b0cd9001606180d5000a33ec8638597006e2caa002c94b0dc2030c06a80d701ca1b7c3898711151233e46798be106de097407484c700e2001403585092b2217cc78e876f0e763d1c080853a800b328c65f9419106e16745cc8135044a0012074c71317c209741b78711194633e4074871317c233e43f080eb29fa03e4a3240eb8fc233e43898be100d603f412e836f0c5651cc075873d09721fb424e886f082503f63c9850b0a1a03e661c839b02560cb4a8440eb80d61c4c5f0825d06de33e431594730fc217f407587ed0f2621bc28540eba45a2a241288f4681d34dd465f40e58186035436f83250ed62a243b884cb1e8d0356a2e80d501af1c3c36b949f0e5a3e0c38786d7293e1cb498a80e080e3131c2be807081a31cdc10140c3818603444ef80d5805e543a068c0c3226e31f401cd13701a20da489b80d528e600e438c91a1197e1f6c4488037062e001456781d1173209642b54039a26e33bc1b480d519f251cc5448ca309521f6c1178a33114e252449b803701ca4b3c18b80050e2e0844116808719e65564892862b0bae00e437387530d6a05fc8fa40d58e1a31f48ab836901aa035c3ed88a701cb0da401b92cf062e00145679559054e19b206bccef065e0da43868f9f197e00dc18b8005018a2b3c0e88cd9173209643e140d598fa03461b480371fd20012061d137018603444df80cd06aa30d45fa954f1765034636e8be118fa03449ea954f19f1034663e832f17c2033483f8cf8819b099436e87090c76167c91b87270389030e061950f19e5030e0178be118720dbc1968037000a251c12e836f18fa455c3ed9277114e033c3b186d50cee33e205fc0bf059a0b4c6e440bf9b3e0b246d040bd9cfa3a843438eb68087010c1aa8014816b339467990b5108102ae3d9858281231714923408f804a02360b38ff681171dd4070405b806e0052029c01719f900e678a86eb05f2033a00ac091000b00e459b808b169200145a3805b161a1f4c00a808d09c2170c4f889b3011e107c43485bd0bae17e40348151224a0edc029821110ca0fc438d408f80722cdc02d8b0d000a2d1c3e9808b16920054046833b1e5d023601c8b3701162d2402d8b0d000a2d1c00a87d3165a0b5c048895112ae3cbc46688f507363ed484a8b2700564f64158408b81162cfc00a8005168e02ac0468a1d011e01a48d4922f02560e6ca7080e4811f02ac0028b4700722cdc02d82d702ee023c593408d815600145a38039166e016c00a8313011902ae00a836f06e22b7c3a08ad0811f00544d9802b10ba023c56f808b167e00145a3805b002a026c15885d1044e0ce41b581fc811f022c002801500562b7c5a38b3f14763b3a046c02b02ee2c9a045c463002a022c31395a68117016c0028b470fa62b7c1b78951126e1c3c00a8e4705ae46b4375405b802a173c02d808b002a173c3d190cb15be0dbc0028b470fa62cfc0478339065e04940d991f3011a01a45938af502561ec4443408f802a173c3d190cb143a2b7c1b78005168e1f4c56885e122160394095808c8117129400a405b80d20b7a00ac005168e023c045801515a20dc44bd87d30fb62244072825900b5023e00a8ad106e225ec0028b470fa602ac0458719002a2b441b8897b00722c6c59b8005168e1f4c4d98463167e22b4470924b164e0c5c3f882f1054e27e438e82888117022c56f80d5000a2d1c58687d3002a2b441b888ad11c2246c05a808f0fc2022c56f897b16360eb435a831723e102d60028b47002a2b441b8897b0fa602ae12c811a811f001404782d7168e0054568837112f6107c01c8b1b0fa602ac8c5886b032102ae0458adf161a2c6c1d08613167d022e586801502a6))) (q (ReplayFast.packedGroup 6 0x44a049c0930199013e0278022819b009404740938e2a042c0a585cf0f6e0efc1cb4083801e3834011404f801e010e38a923a801f023401187a1003a036400787090c7648dc2d78873049a0aec8a0400f8046010c00e80d9011a1e8404980db01f6068c9278083001e08c4027861901ea1f8a007c401227e003a049c0010046010c54780d9011a1e8400e8f4f0126298c04185cd2a6e1d6489086610cca01348e18417072220ea049c2430085020e3bc81050219010e01180cd008603641368265012602343d0801d00022664041879d02220cdc1dc87e12a861442041c0d90f7e18f431c865d0cbe020c5a98176822303340218a230045033600e80cd0045010e01186dd0086009406c826d04ca024c046808f0222021c2c2812106ea08b415180bb21560a12090c6ad157d04463df817681270004088802301b209b4046801d04462b3c174829301261f840908f5702824772090cacf052a0a4c111826504da1e84333813f1dca05c4aa1858504f1044601187bf0dba05da086c02502ce150c7fb40f58cc2003a046c023011a007407a80cd819a036207ac023011a02e638487912475010e01b80230e1e1efc00086d902aa010a046c7bb02ce00943d2801d0a861f1c4af8355011747ac49e40838a86059c01287791e9500d631883ae804700bc041808b178e0074678802500461e943dd808c8047008c01a801d0046020c045802f178e33c401280d320e20ddc0359035060e02e43f6409383fa4c6c100408b8046022c041800100ed022e041802301160004069873100d6024696b87ec8117034c3dc87bb012600bc011801d044641c48c38cc1178e31dc3fa8f4a8107008c96780358446034a011c08b003a00bc5ba80d3012600d40008083003604849088bad0272155c07a8a450abe54443dd80228107007404580930222034c5d68f9f0106024c069802f16ea0242041c08b006a0004069858505320d34041822d097e0c8c0da86ad08be043201ac02f0126022c01a89032342034c5ba80c5012305ac0484035803a022c049870d022200bc0698b75000a1f5401a80c5259e021c18b866d1c420a9c35a951120aa1f6c0a2804082234864962409386ae034a045c0d301161eec088802f003a2dd40499211004a00143ea8585028e048c7fb4147805e4844012801d000a1f5401580f51fed022e017801d011504460498111175a034a088c093003a00bc0458b0f14c617c42be80dd298a350c53f824e8127007401786cf0126022c2f883e50afa15344db857d0be23734810862281170094915808a812700bc3dc80930aae059c088812381ea0d3426f8123003504460b3802f005603d61aa904481270094017801d16ea00143ea80911fee0f6406987ab142e3eb2048c01d005e48ac09c408b98ee2dd4046402389be048a00ec01d0002005c4c88093012e008c0458317048a00bc07a401d803a17e4048406b804e2b3a011c01d0bf2022c0698c4d159d0076011801d0e6201ac39080e080d710e45ce8504803b022c011801d0a0a01ac0008fd70812034a035c023003a39ec04585050e1a034c967913300d50076011879321c6006c3c8808b0fce0074542821b029d00763dd80231cd61f9c29895c308761e44045879321c6006c00e8b5101c21efc08880170de6391c68b90db2266166414b4111803a1cdc4548f332549008e017808b002e008c0db89ff01ea1c8408840f5804a2dd41aa8b67208a14fc60b40238046022c0179027004a03d43c987890f4a1eec3dc81670f8e257c0a38b751fed051e49985c72a7e4e1c20f822f028d03d601180f5005e022c3f681530b8e05b43908ebe82db1c748138025002e1dd424d886d0e7a48440b387c71e9625941b48b9682a72dd40a940f58b8a432c5bd878d05ce16e4070831d104603d44f54023811600bc5e38001004604440db8153a04e1f6c453835514322fe2088c5c70b721f342dd84ed093610fc88280e0804700bc0458bc7204e009400b81530036008c50181cb02da04442df416d811600bc8138025087e1dd424d92b502ce3d2a0a9c5c50002147c2178091812203820a7ca030395044627084e7198203469158ff6812344cc069808b81a2277c000808b13be024406c80d10dba021c132811119ba009432f866502a5044604880d904da277c000826517ae03440a78111010e1b740b687e10e1244cc710808f004e094c21a85b682db024406c826501a2053c08880870dba277c3d09359011e18ec0a9d237050a10e462682a2822304442c280d082231e840a981110f0617dc83c816d01b24c34125928882db515c76941538dba054a047c167011e1f5c3e98b2f12d61a020a9c017029e02740b6931919ba197c012818702a605bc068416d82a603440b6863b0d5e4f540b7c9df02de1bfc03992ff087605c687380870d5905be78b82ba82db277c3d0815326b2382404741558d8e08848c4415381a21c2401281670e2a03643308e090e2e04a4047c779011d04a61118acf05262a0a047c08f020b1ea43d594ef17e6553c5d840d182aa1e8406893590cca053c3df85c70cc2005ca2b870923c21664425816f251654b47ac826d04ca2f5c19b8129002e04143f4953e820b452408240d182aa053c3d080170f7e03442cc85f709ce05b449787e102a505b631c816d071a22c20b6c6390c7604443dd911f261a) (q (ReplayFast.packedGroup 6 0xb601487b30f7650643dc80cf003e1e440168c1f188630e460885d9006a13e446e88df11ea243484a92051336107c62a80cb18ad00d61cd83a11896167c8c98c5514f6315a016c0050f4a1ecc3dc80cf0f765064014802d006a1f54196805500464b3c2c187f680ab18a43ea832d0bb2083415983690fed00d601680290f66007c3c88035197e333c64d87d50bb21b747fa8bdb06de054466b811b255100d6002802d065a00a43d987bb28321ee4067801f0f4a1e443ea85d9221e005401a8ca7153e015405c86350c66033439b88a90e0e1bf484b841f2b863a1409e812f010e1b8407489a701790336684815106d23222065c6e1121102e665385d90faa0cb4a6a92d324ae083202ad2e500ce083201ac7b3005a0cb401487bb2832007c01a87b30f72033c3c886dd1fea160c02a870f138232ac4ae8d0e80ab1ecc3c886dd1fea160c1549444806b1ecc01685d90faa0cb401487bb28321ee4067801f0f4a1c2436e859f284e0e6c1d5828525a6272c13886830ce64132016c0290f661eeca0c87b9019e007c3d28791041233bc652802d0c5218c467e8d010f6633bc104801f1372167c5f1839b1ac900b63ea832d25a60e6c1d08cfd2326167c6818d010e3e20ba014c7b30f7650643dc80cf003e0154a3980b900ce03240148209188633f46778035005a0cb446e8be327be13ec12e80150256035c04389628193506465d8c2d27d62374a0984fb002a04ac09d808712c62e42014c7b30f72033c02a80b900ce00a40c287b30f72033c02a80b900ce00a460f8c390bb251cc3dd9419003e1e944a9887b0ffa4b4c10688eb11ca0e6c20f852924960f2406383990cae160c4ab40678c5218c468340298f660154a3987bb2832539447788e529aa24d448788f9065a02e43dc80cf003e1e9400285d9054242548e385290a5a005420f81150792019c1e7815b01924e0401480cb0e32160c8594029888e1ecc3dc80cf003e1e9406683950051033604387a52ace4b4a065d4e511ca535449a832d088e1ad4370840b080a00a46c5924b14e204ec0588ba08193021c22387b30f72033c00f87a501921ad437080290c1e4b4a014ccd7199e3354a3c8ed510e208ec12f80288193416ca0240b98f22010a01acce1188633bc01a8d0080ab1e44385923b00aa1c2c3d987bb28321ee4067801f0f4a1e4405c91ef1a062af462b8ceb1a1233ec19686290faa1764a7292d3041a23941cd841f24961bf4538816325ad02e602a87b323de335a02ac70b0f661eeca0c87b9019e1e443a48055041232ec60f8cbf065a1f5405c8ccf072a18a41a78ed505422f6c12c81d1002902e6385923a80ab1ecc3dd94190f72033c00f87a500aa30b466c87d5011e3394a2b909d1721023e19686290d6e1fdc9f591a511ba0d1427d40558e161ecc3dd94190f72033c00f87a50f12023c02a80b919e633f45f387d50bb20dbc84e8765174101563c487a50f66007c3dc80cf0f76506404780550d2633f202ac0050e16007c3c8923b0f661ee406787bb00aa56bc04ec211259d0156486890b11be066c53e8054811f18a4047800507361f5404e802d0bb242740588b6f2a72078420f88be816318a419694e51daa1fdc4728345249500b63ea8c4329aa539447c88e509f600b4589409d8faa1adc84e834f085a2d6a049c7910f260b843f290e2811f382c9b3408d8dba3fd2042c0df18a90206616909b16dd007e3d987bb011a02049568191010e007c62c8c65065a1ee40678085169a155c3d2831704664b3c8998863042247d497085930fae023c09d86430cde096413f829b090a1c646b68958811f18a45a6820914ca32ec93b90b31c0a096c12f84db0a2e1364550802881031eec3d98085169a023400f8c590f72033c12e80cb123a28cc970401f8f661eec0c88557010e1b7404987b30f761e4404687b9019e023c36e872700da06440438557025209b443181210422008c0f692e1003e18c41048ce117c604d441f85de803f1e443dd87b3010a023404786dd0e4e06441368557010e04a4090821110c609645a6801f01022f6a00fc559003e04ec42140938f763d24152408f8f661eec0c8871704d60742046c7bb013902163d987bb0322020e3dc8bac80db11741e9402380461b4c011806d045a01be007805a80db1ee439f8a1b1cd619040644023801e008c01b806d00de08b40628001053101be371801480db008c37180230dba003c01b8015044608b4067802300da020c4ec806e8107003c01b8015044608b40418a4100dd020e01b800f002a088c11685930106003c1118593045a08441ba866f0002313c7c140838d6a1f5c3ed88ad114e246c00783430276286492681b7154a02c4667406fa5ae2d44070406d801e00dc00a82230b261ad41089157000a01b43ed88ad12ae229c48d80550d5232241a1924c80db164c3ed8957109201544b68c01191201b4639405597422e440368b6e809f0974644402386ea4dbc0bb808723e9007609981f2801f008c4ef8023001e013c000806f01060234047801d01b60ed478386dd010a1d1c20e8533082d00760478023001e013c000801d0106515c04682890e2a1e841da923b0dba1e6402a8a96811f013c000808f051212547c1408f897e003a037c2b7098a2172027c0830046003ca2b801d009e18f401287150126197c04785cf00de) (ReplayFast.packedGroup 6 0x9e6df80352692380a00dc0ed007e05d403c880b10a61e8c191831700c61f7c3d0879f0fba18bc04580270932023c529801b019e082c2c1808d00ce097467284b1199d022e7078dc51d4e37ca009c47900c61e7c16e83070fd6126c058803f011636e46c480131b7d02c63ee87df08da1e7c6928d351a5e34e46998605089202ae0078ca4811700fc03c880b10a6022c6c78def0c5e37ca045c03f00f2201445588b30116364c6c68d971b2208fc0e185d903d5022e01f80630f3e0b7418387a101da004c6f48dff168a081c075800f01c5004e07680791016214c40288b30e3a18bc68c8deb1bf208fc5a2837b0026070c22481ad0eaa4dc426889490162022a051c0870105025e36a80468127330462c40478f3e011c0bb408f8f161f74346408d8bf251ca042c493093a5012040c7a10f3e4a14672404786460c5c04387df0fba3f5c0408047004e3bd424e849914a6105c5c1808c808f018c3cf8087064629647eb8081062e05d43ef87890fba1e3400783750fda03ec0678a83023e1d0c24d84170aae16dc002808d00622e0c042817314a6365c6bb81d5040a011c69c408d8f42566c82b408587361e7c91287a100ce1e8c0188b8302e603240d585d902562f8ca9e8cfd2a123402040c3e3207a4fda031c0630106249c36a8080810700dc3d0879f01a60052031c00f124e018c14a828f010616143c4878d11f60f84140854a81071e7c02d40638f3e05dc192806301030c8c2c2808713920382031c7df0f421e2c3cf87a30fba025c04c80dd030e4b543818d1b1ba237ec3a38e110dce2a9c55b8a6114722a0454c87a7065e0da48aa40439a62127c69e40359b7e380c3438dee805b18ac07f4029802215cc4de80ce803f007c0079137174e2054014800f1a024894016833319d100b60078c931a0201c400c8cf88053003c89b805a803f007c01b8b16803f003c2c58cd4803b00743d9800f003e3fa402d401f8f66003c00e8037128e005200ec00f0f661e44014801d012600b4040801f006a1ecc3dd879100c6010c67240638f661ee4067832d0f12134403189c0806b010c683401f810200d40168029003a024c3d987b9019e007c3dd87a50106340467484d1244a02c2041c7d30f661ee406787bb0f4a1e2404782cb09a2017c5ef4081806a00a400e80930f661ee406787910f1233540218ccf0596017c5ed4035803a1ecc01a938119ad00d6014801d0f1200d4031c05f015500d60148793003a1714ac0809305ce1ecc01a829d1a1d00d6016801d0f661ee406787bb065a2704268938119d500b6014801d0b361ecc60f80850f661ee406786310fa61eec61684d10f4a48a4600401d8f66007c3c8801d183e310c608802d18961b747fa80ab0f6600b462587bb185a1e4401a839b0dba167c3358c5504b209b43e983e70b46020400a812b010e09e201ac7bb0f6630b42688825259100b63dd87b3185a1ee4067862929a2237409a8c00803b1ecc3dc80cf003e1eec00e820919c232940168d03006a0e4c67e40358f2202343d9801d0f76338410484d1065a00a43dc80cf003e1e2405580351a021c249ac8e3901ad00d619689c0805b1ecc00e8a9306a600540168cfd0e1e1b640aa402d8f6600743dd8ce104120cb43dc80cf003e18a494f816108e900763d98353002a020c016832d00521ecc3dc80cf003e1eec3d2801d006a134403187d906d207d40588c8880c71344196835300c6005404380a31a12325431483a10fae11d2051c353002a13443ae8c890fae168c84e812b1742171c0514063994e4abc630404b9a122ea4a8e893e806b1ecc6678c9b0f66007c3dc80cf2bae335c254862914ca1e9401a8c6d078a1f5c39287230fee28dc0a890d122e63d8c26d84d90bba012c12d80f301f900d61b48c6c803b1ecc3dc80cf0f2200d466b801d19aa18c438f86dd1fea02ac84489ce803b167c1cd87b90f661eec00f80351936335c25489d504ca0a1412c86dd0f2226e45ed802901561c240678793077a018c1f683ff003a1f940b48b8b244e3acc6aa811880c70ef44ea8265050a1b7403183eb080602e46e18e090cfe37c205cca3704222a0c0bb40638dba018c0bb40358f2200d404680aa806b007c016803526ce238c46684d100521ecc3c480b90e12008c9ac92cf213e318464a8bcf017a2de205cc02d006a1ecc05c40bd895225ba05cd22529ad018e043940524ce570c2df953f24da279c0d84035805a134419687b30f72033c3c8839b020602ac01a89c10b3e32aa01ac0290f220e6c08180ab005a007c2cf87b306a60054268832d0f72033c3dd87911382343c36e80870cd6096449f8ba7109648940b985a326e628da016c32d00521ecc3dc80cf003e1eec3c88cbb193e00b41cd83a119ca1a5c01a86dd17be160c3be84f50cd6536c12c8edc805b1eec3d98c9f0f72033c3c8802d19d2018c675871f095205ec6728c730fa60da416a92f513c22f7a031c7b30f7201563708bad02ed00b63dd87b3005a252c675402d8f761ecc64f8793005a13e427f877d172231cc1b4815120b23cba016c7bb0f66327c3dc80cf11c624744668dcb1286339420f87e7018100a63d987b9019e007c3dd87a5283200a40168cbb185a33643ea832d006a13e496988e50c5218c46728ce91372018c5ef4035993e0e6c1d08ce50b3e1a5c67485831381)))) (q (q (ReplayFast.packedGroup 6 0x4ac019801b1a6a00246948065001a0bec69281011a7200d469784491a661e7c3ef87a30b0a165429081fb14e200bc00540358012001c1518033003634d40048d2900ca003417d8d25020234e43ef879f0f4600d469883f91a6e06bc3128545169900d6019801b1a6a00246948065001a0bec0808d3901ee0fd446b8f350fd634f2019c0211a5e00340048d2905f6019400d8d350e9e34f40198d33089200d4692815f0fd634e201ac0351a42020c00d8d35004234bc0198d3308921f743ef846d001a1d3c69e80070f3e1e8c05493a522664cbc28a80e10fd601b40218d391a6e14940cf8d22806b020c00d8021001a34d43a78d3d000e4e94899837701c206941a04033801a006c69a874f1a7a020c899849b01320382010c01b1a6a00343ef87dd006600843a88d3b080a00d469b803908e50086006802100ba00cc68e803b003634d43d087a3007a098c01f844708963b7c7ad8d32807f001c3ee8033003634d400680f70042347402e803b001234a417d830f10fe204444288db007a0bcc55c80a711aa11ec8748d3d1a6619c49e7403d8f3e1e845f6802f17c900ee3d082c305920924695403981061b5468e801b1a6a0034003879f0f461f743a78d3d279e0bcc69582c907fa4cbc01f8be2806b0084041801b1a6a1e8c1f78d3108fa101469b80331a3a00340048d2905f6001c3d0879f0fba2e0c76f95ab1eb60b0c1798d3308962ae4899932f06ee1d3c795806d1a7a12848df4033806634ec01a8082806700cc00d8d3500ae34cc23d8021001a002469482fb01ee1e843d1875115720c3c22388811a2e46541c38d310cfe4bea01ac033003634d402b8d3308f6008402e800d001234a417d80070fba011c17180391572111c01a4039801234a4010801b00ba00cc02382e31a5608f43ee8263080a0fbc36a8855001a34d407b8d11000e1e243cf878d0e9e34f400780cf00763bb4057932f01c20abc92887eb1caa164c17380390302020469c403b800e1f7401acacf0cda0dda019c02100ba0b0c02840318012001c1514021801200d2006c00d000e2b3c041400d801a006c0038d2d001236dc4c080370076201441687a3053601649e489e7022e35fc9328d72801b001c6b0879f0f46020c007800d14e2031c018801b000e37743d18021094e4cbc1044031804e1e8c3cf80c714e2006c00380091b6e344c054834905360a8c26882590daa3b5406740278f421e7c3d1929b199d00860038d2d007a006c4c0803b100a01840048db70f3e02a41a582a30a2a35cc36a817324da033c019810f1afe09dc13a8aab01f237841e785191bad00360038ace80171e843d18ccd02762e7a004c01b001200340058021000e009c1524021800e37744c0828b1b5636ec40690971106467c6e7400b804e002484b800b000e1f7417887a10f3e0a9435a801b0fbe1e2c0418485274a0ddc1168acf265e0084018839d27f600fc3e2820b2252418201fc79f0f420d541c2400b800e009c004800d0036260484b879f001e033c1428021007e002a028c083008f001c1bb8acf27f500fe02380070fba0bc401f804b80460dda01fc083000e1d1c06d8acf016d002e003803f1b4236d401b800a807f1f743c586ff000e1e843cf803f1bce0974684871f1a0d00fe162803f1ba5009e123828b0012001c710400d8012001c0068027048e3882013c027001b001c00487a30516349c0418285004200c400640098096002436a8d3a801b0d0c5678a2680131b54003801b130200341618079009638040338e110d4a37d420b8671006e478c40288071166204497d89551bf60de4004805700a2356a033c2fd0e9e0c3c44091af007700dc8f1400d850601e4025801b0fbe1e843cf87a30fba022c00686990d4a380470884810e9e00fc6d9959b01120fa401d8ded1ab611dc0c98929089e029401782da807f00fc3cf874f05fa1e849b2825d12510036003801b011626041418079009619c43d086d51c0237d49fb841708fa1c741cd959b1e5a36cc01f8d83100a201c459885925f637ec02b80671ba200340778f9504c1022e03c804b00361e843cf8d3b1a6a1a541458d3d1a4e1d3c494807b805e547203cc04b000e1b546f1404b830e012c2ad808280cf1be49d9404b80361ad4003804b1a5a377420b8dd708fa03c43388037214a478c1bc80090702201c6ec881100ae3534028c0070f421e8c14182a52b36345c1618447014d012e35a86710036001c3d087a300962604028874d0ea2380c3528def082e0a0c152959b006e0b0c03d8805100e22cc40892fb1bee0e2402b8d17129e354a028c04b0ce21e843cf8037125201ec01780511019012e3cf801b1a6a1d4433887a100ce012c0178928809734dc00d8d3501ee1d443cf86c318ae24ac440879f065a1e8c66b80070f42020c2c28acf062a33ac161804a80cf1ad400d87df0f3e1e8c2ab949d0ad229745a640638d6e09ea023c007017e35346a382c51a9500d6003829a804f001c152401b8f12493c00393a506ee042407040139d6a001e4938047051e0dd40418175008e1ad4031809701461b8414a82d115063f5c2ab840507f2102c0098dab1a4e36746c38da51426001c4058db510a61fac3178db08027018c3cf82dd062e05d4009801b1a5234bc69881df1a79006e0ba803f00f220148b68027003636246c780071b35) (q (ReplayFast.packedGroup 6 0xc6018828480ab1b7c367805482330cbc3b14117865e0cb404b4115823a1fb2089c5f70009044632d8104821f251c01a410d86a60052028c25d2b59003e00780508217003c4e34017801e005a019c00f0065013e007804e81cf003c0734109801e4972014c00f0051039600780e4802b003c00a4107801e07d2067c00f019d041600785828207003c3bb4101801e1f1207fc00f0b2503f60078a7081f3003c97040f7801e489207ac00f211103ce00790c481e3003c4bd40ef801e069a076c00f2a2903ae0078a5081d3003c51540e3801e276206fc00f152503760078a7881b7003c53540d9801e2af206bc00f1975034e0078cea81a3003c61640cd801e31ca065c00f19c103260078c9a818f003c60840c3801e327a060c00f195902fe0078b7c817b003c5cd40b9801e2ea205bc00f16b502d60078c1e8163003c5ed40af801e2fb2056c00f17c502a600789f6814f003c68140a5801e310a051c00f18c1026e0078bce8133003c64a4097801e3002049c00f18d902460078c56811f003c5bc408d801e2f7a045c00f172102260078b6e80e3003c5c54049801e299200fc00f1926003c024801f174e0dc43eb832f006e0054044807102ca15ec3e087db000a229c0df836280e3003c024881519aa016c0448037002a34045d3801900e20012044c00f19d201245d3805b1a0202240ab8004811302240078ce9065e012402d8d01003e2e9c66a881503da492c49f88e504b203549928bea8113003c01b80152b42007a003c007087d016e007835700b5007e00f83570069020e07091330069007e0078049174e0dc400f8ab718aa0cb41a98015226603849128c9305da01fe0db81bf1b7a001203acacf00d6006e183801b0fd901260078c9306d2489401b80150446525c967806b1a1e2fac1bf80cf0092515c00b806784ba49da024c00f009200dc00a94971a1e088c1bb830700d64b3c6808c931956461c254801d045e1fb44a4801a8093019c04194570e620122033c30501050196270800480c3021c11195d30356161465c827880b3103c00240538b6e0012028c777211204ec5b88814802f014467e8017155e00d2028c01700a2022c0128060802f0144033803500a62e84552886122664b5c00b405380a200d4552807880a3014467e8fe90069014664487d700b2022c2ff805300fe01445d0803500ca256c66788e5027601c491f4053991200140298ba1037e0cbc3eb805905d9014e002808b1a1232243eb8059154a07fc65384a912b628cc3ed88cf11ca23f449b88a70042341c4c992e5019e42542298ce5013600ac1ec8ccf00ea4bf4a4685d7167e06dc37680e1045a396c15395348043008c967401780b2322465380210fae312c0458d09199e00743f685d7043e001400b808900a50086625808b00ca33f441480208117278c01a40898126054203fc5c7011201fc0458cfd010200d4a64806081171c4401740898bfe014a041d043006901fe03f808180fa00d203fcaa500ce00d403cd18700d644cc00e809080eb49f466740679912341caa78be680cb342465387d703aa0db40328067083e21a48d385d70aae0542033c7d706da256c46784a928a23cbc5f3839b245e155c04e928280cb34243eb8ca706da256c47e87db109212a400280b5037e2104032902900cd01961cd80650142019e0158be680cb07940f382130256507c8bc406180c22e846448be7154a01dcaa78d0680c32f9c1b78ccf0bfe075409d8c890fae00649928a3312ae00144728937113a48fc21185f71162341c8ce86ec80bf00643b6800480bb134c1b3405986d2003c6444057802e0012003c00710e50146003805e808f001c7384043800e47e201fc007219500f6003842c8077001ca9b4039800e41b2018c007227100be00387e2804b5184012814d00610096017802501a500c638a802500720ecc2e7850b024e0c343cb9336805f016c012c039006200141d985cf069a1644505850b0256133c4d087150e321c2c3bc80250ef21f544ab87db115a2274448802f007600f41a3832d00fd00f6071825d0ca253545ef403b815a10c401d80e30f622f7a01dc8ad1236255c056843101c62fac1968e2e805f341c5d08c8923022f9a012c0050faa00bc0b3802501a100e603a83b328be00d6069805a80672e240204031829a48ca013c5c5000900861a9801480371c743ab401382760d1c12c86dd010e26d416c905680170e848eb82b48013041c00140078146002400580070fba4e9400991a2801700240038a9a80130084003801b0016002414d82a30d6a1b540418259000e26040ba91e3101622640078007274a4cbc567913302ea1e843cf87a30f1a033c1ad832d00622e840138371068e223c472923f0b0a0cf4430829e80630cb400393a50f161e243c7878d0c52493448b80310c8602a41d780c301c217e40e3906680631e7c2c94021800e002414d82a304b21ad436a879f000e1e843d18083125225c40178acf04ae0cb45d48a7106e250f41a3400b80121e843cf8d290066002c69080830042065c0184021800e0dda005c0830042002c01980091a521e843cf819f0063348c1a58970804300cc0108d2f0f3e1e8c69b84f7001b003c66b400b825600cc0108d2f001a002469482fb00ca006c69a8d25020234e401a84491a6600c436a800b082a53cc0d7400b8042) (ReplayFast.packedGroup 6 0x52005c32f0fae07548ec90290bbe005c1cd801301e5000e001802b0016022c00d83690fae255c44e80dd01a20d4c00a913301c201fc50c40038006002e2e8806f0292088c0fd95711561000e005800309ae001c2ec801b06d201bc3eb8055045e22b434f856d121a442c05c80bf016e10944cd8aa1003e155c1088087145206d400b812b1fb1002e00184d7000e176400d83690fae015434f80b9017e0274550400380de049c001804700ca049c2c881470a160ea40ac80ee80070194093801b06d201bc0ba87d700aa22b488580030152052c24382590b221a8c2859255051a0e6c0b1400380360da43eb800312ae2274456910b00de05d40a582bc8007006c1b4806f02ea001c02a8003001602fa001ca33119a01940938eb902ea000c05c800b82961f5c3ed884902ea07a4108805280070194093817502963ed4001841f0286072c09a400780aa001c06380a6800f01a40808069000e184c00d832f0066007c3eb80ab0016033c38f86310022082401680cb00861094269815d0149010e00e8111008615ca016c6130e3e18c40088209065e1f5c26887ad128224d40144011805638dc09380cb149a02f2005c0690022001e01680690036005c08080a5062e02ac1b4832f000e0d4c00a8acf05ca09640054007806601a408080df005a02040938065000e04bc041402d8066007c034801b002e040405583690fae033c031871f00590206034808100d2040405e801b037e01a408080a506d20f32034c069006e251c00a4069806e00540008069015a54f4019801f00363b04451893706ba033c3dc9133207a038407d8eee80d300cc00f80170036041408780ab015a0aac22681188067031c01b80150036037c01192cf00f202b41b4953d015600cc00b825d00a6002e104810b0015014e043802b00d22a0a019c217006600ac4134033815a02ac05e80a102160022017c6e9002d002600e863b0e123acc004401b806e005400d83570081006e01b80150036025c04d81050146015404c802f00a61c74019809f011e04b4035801d0fd9027e4ad88cf28a228b42798425054e047c027403380aa026404b81050036028c017895b119e00dc00a80330135014e0178097020a028c02a809912a21ffc4ad88cf095200dc00a801b01361d5c019c307159e023ca2884250096007a00dc0a3012e041402a8099005e015c020895109521ffc0198037002a04b40358acf003a006a019c02f012e041402a80570132026c02080a3282a233c0479451083e40441cd891329b6442c01b8117002a046c00b80b30026024c09380650282014a017c7d5012e4b0c3e9801f006604a401780790e1200d2019c0550132028c3ea8057008212a404b809b0fa6007c01993d11d664ef40278dac8067025c047809f0fa6007c01180550132028c3ea8057008212a49618d551a8a00cc00a808722660154011829901762a0c034801c82370e6c1d080930b22046a04bc1010042028c00f8097029b01f4037409780aa026402084a90fa603fc4a8814d0f724b0c04b8353002a4b3c8a69133042203340708161131a04ba0a6c7ff126e033c6ea80630052005a0a5c12b00d2051a092c027007d040618b932f029903be09a94a7000903a612e800b87420d1c907888f11ca002a02cc7d50fa6044c02c801e810b1a4400b4067802e167c4ea839b04b23aea028c0c9027602fa015c055018e15dc02887bd07ca00ac1dc81d88057052c2bb84df00a225cc8f993130332108401580250daa1d840928085236501462bb80510772280418d86dd24aa1f8409382d904b20ec42bc802b0202052c0959403068e05dc19680e9120901462bb84df02ca142c09387d50f7615e40158105002e033c0a5812b004a254445680670ffe442c0b3806324ee014407782c70e3a1fb42bc828100dd059e082801700f64b8c048416582960e6c2bc812b0056058e00b80cf02c601ec6e5891d04ba28cc04d4163819e005c314865912422244243809b06de04720a5c579005615dc26f889b22f2544c8af80170736049c3ea81010296033c31492a11c0a01ea0a5c57722be049c8bc839b0af2226c00b84df2a2600ac01283e50daa058c3b084a30295058e2bc889b006901de06c803700ee01e400a4161a07a1fb20afc631019d05763188a5f1e29056e93b80ce8167254405988cd04b2514495b815c82af02f42eb811310c618220aac08f0276024a0a9c71d207a4b5c06781bb003d04b601b812c829f04ac030412da30e0052033c0a700ce02b2078c4d301da039c05840e589a6444ca4840c786ae0532028d5ad018201441b78643065a031a044c0890d52025a04fc09b0142028a01dc03b025a04ac04f8c2301e1013608880528077053c344857d025655e42e6822b029e1884875803b08d201340fd926d013e03920a7c06b029b027c037412d825604b498885c90b1a1b04998412d825a01ba0a5c969003e18ac3ea81012542254402888cd2971051e03281270a19051601381330271050609380650bae266c2ab85ab0a1656e409a40078f721fb40298745000d04fe0888113000904f62cd85d4800b16e400241398b76001209ac5bd000904ce2198004825f17e400241298b8e0012093c5c30009044627380048053067401441078222041a091c055053d04867068016823f217c00f411d822e0d1a08dd22f0009))) (q (q (ReplayFast.packedGroup 6 0x22441a382590006001402b8125015a0974042400580de0004002800700120a02003c0010fae0da400285d70006001c09285ff01da1a7c431809d0669001e00183690fae00344ad88e512ae22744a8891d0022009c003801300060cbc83f800f0266007a009c0010162040c925808c802300142eb87d700020da40068957113a23d44a8891d01e2168434f841f016e003e197955920fe0a9c00f932900e600bc0674005803a000c3eb800106d2255c44e832f0fda286400a8017003200140df80b720fe004a002c7d700020da40068957113a28640db95590bfe009c0a28139000a007c00780f503f2133caa7801120e500663498002802b1f5c1b48957113a55641538015062e000c4118719003a0034178838b02c209640ad40158fae00041b48957113a28640db8003002a007c7358145019e03c43588088802b1f5c000836912ae227400e8a19036e55643f6871d0006254449b86e52a9e549400780f5016e107c00c801480030034001801d00de515c0ff8017000200840359133159e1fb40b083070e3a018c10740218006515c0ff809b009e00f407b810500de1f6c4488117281e0182006c055020e008405c809900b6029c001800d004604940df81c080470264197802101fa007405c805b014e000c00680af0046007c155802b2496034c01681bf03ba0d92016c027022604fc08881150482189c01c402b8046007c04c80af065e237444e8ec08047000c04c802101fa04843eb807b1d8d008604c80030ba6008400b801d007e02bc01e832f00de007c31582ab00d60452010d4570005006e54580ce802b009c09c40139c1a007a008c1090e4d002e02c8002801301bc07f80090006025407180df01b64b0c09d805e8013000c02a80570b96160440d87d518ea0f4438e818725ee0362003c801027d000e00385ff0006002428a80210322000c00385ff00361f5c005801106d224f448680090a2a004c25480210aae00542eb860d042206e454140158042000c008801500e2001c005801b0fae17fc0048369002612a41978957113a22b4449910b12a21ffc4668515003a1fb405a871d0f621d5c97a9559079a0c1c35a81bd004604dc0eb81db15423ed47dc85170a3a0df4a6a83510cea11fa011c48704b206e415240218006004400a80710092001c005801b0fae17fc0048369002612a44ab889d115a442c4a887ff003a054451b85d70bba176c10a87ed016a1c743ab9559079a075c8a28486802b001c005801b0fae17fc001800900220da400984a9065e24f448688ad11c200742ac84d1259253444ae92cd213a0e6c00b81570d6a1fb4433871d003e00c483f80b680271454064806d00a2168a008c0070012145400185ff00361f5c0a6810500de004c064806d0021004e037801b0fae001c001800b029a04144a887ff003a12a403a401189a2053c839400b8022002c00f801b00aa0cbc01b801500fa02bc15580128023002c00f800900aa000c00684d100360cbc00385ff0a2a2d343eb80b901fa24fc925825911ba239444e809129ca18ac00b80d51d8202ba005c00900aa000c00684d1000e17fc28a8b4d00361f5c005909d0171002e003800300aa17fc0048515169a006c083802d008e04a400687d70182176402e400980aa002400580d901a6004402a800b01a603640048003003a006c01b92cf002a0c5c108822d1f5a0a0403e81311b5e02e407e87e1008a0f2c09f400b8012000c00e80070bfe006c3eb80550016035c06180dd006e0da45198015123a24dc010801f00524b3c8998087002e084407080bb085228dc07d839e80430084004400b8056011c01192df001500ae00d80030056005c0218a33003e00cc06d80350fc202d454580cf229a0432019c01f000e12a400d8a33119a00dc1d08015297200ca01ac01b0056010c5198937006a44cc7d6828100fa0a2424d8153008a04e2021c01b0fae0da44ab889d01d600dc18b8015018a44cc7d6828100fa0a2424d80bf02621aa43f0804c8057010c0758037002a00ac00d8a33126e00a2021c7170c26001c001801b0fae17fc1b48957113a23d4018871d256a175c0899559027a0a9ca9a885f0512007c90280da8063001c254801b146624dc11789490eae0c1c0258029003d0046011800ba2c60fc2004c00b003604143eb8011001228cc4ab8937113a00c400f804306ba0aac0678d6f02261bb2021c031000e00440ea801b000602c4081803700320054019c11102261614091403180361f5c0038003020a22b4885801103aa00748b18033016202a408180370032121c00a81110226096447d8e6b006100ce00d87d7000622b4885832f01ce04ec243825d00cd002600881d500360cbc082800300aa030407e80af001a0284019801f001203a400b403380aa00440578003001a036400d832f020a0074155803701220054019914d019d00ce3eb87af0c6204542eb8113037e0392016c05500ed004e00d810500060074111806b06fe057c08a4011803600b400880eb017e004cad6402d8036015406c80b9015e004e01b801500f2553c00f4011802202dc0718037002a004c015c861003d004eaa7801a8023001c254801b045e252401b801500d62b3c51792b48017006c0828003003a001c2ff87d700aa035c06180d3011a12a44ad94db045e211c88589490016022c068835300ea) (ReplayFast.packedGroup 2 0x55404988ad11c2492c06692c3000601bc8a687190035001e02d80050002023c049800700121dfc00580cd01f224fa004c0050002023c0aa836f0bc2442c08e4007800a013c12c8691000500160028007000200ec0854007800601bc0038aaf06d200043eb8957113a001435480bc800f0cbc1b487d70fb6)) (q (ReplayFast.packedGroup 1 0x1c002809b00b6024c961800102aa03fc001806f024a21843ea84d301f241ca004c00d000203fc02d800501ee254449b80070136007c01480170082) (ReplayFast.packedGroup 0 0x11370002009400140018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43798 : (runProg 6 (evenMask 217) (s43798,get4 s43798 0) p43798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h54 h64 h84 h90 h94 h95 h96 h100 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s43798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,Z7429,(R u1 Z3 1)⟩,⟨(R Z704 u94 94),(R Z4328 u91 91),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1856 100),(R (R Z5429 u91 91) u93 93),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2459,Z6682,Z2459,Z2459⟩⟩,⟨⟨(R u84 Z184 84),Z3547,Z7825,(R u84 Z184 84)⟩,⟨Z943,Z4636,Z943,Z943⟩,⟨(R u7 Z1987 7),(R Z5570 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2625,Z6818,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z365 71),Z3750,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R Z4822 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,Z5848,Z2164,Z2164⟩,⟨(R Z2769 u125 125),Z6941,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u28 Z554 28),Z3976,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u1 Z1672 1),Z5014,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2275,Z6270,Z2275,Z2275⟩,⟨(R u57 Z2945 57),Z7148,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3386,Z7510,(R u65 Z22 65)⟩,⟨Z795,(R Z4357 u91 91),Z795,Z795⟩,⟨Z1873,(R Z5473 u91 91),Z1873,Z1873⟩,⟨(R Z2504 u128 128),Z6729,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z267,Z3593,Z267,Z267⟩,⟨(R (R u84 Z1020 84) u92 92),Z4686,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u71 Z2023 71),Z5728,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2656,Z6867,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z427 65),Z3783,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,Z4871,Z1224,Z1224⟩,⟨Z2200,Z5958,Z2200,Z2200⟩,⟨Z2829,Z6979,Z2829,Z2829⟩⟩,⟨⟨Z581,Z4033,Z581,Z581⟩,⟨Z1729,Z5045,Z1729,Z1729⟩,⟨(R Z2316 u46 46),Z6358,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7188,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,Z7619,(R u1 Z39 1)⟩,⟨(R u1 Z827 1),(R Z4416 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1921,(R Z5491 u91 91),Z1921,Z1921⟩,⟨(R u121 Z2544 121),Z6757,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3663,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1075 u87 87) u93 93),(R Z4736 u91 91),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z2070,Z5768,Z2070,Z2070⟩,⟨(R (R Z2690 u20 20) u36 36),Z6888,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z467,Z3823,Z467,Z467⟩,⟨(R u28 (R u26 Z1300 26) 28),Z4895,(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨Z2230,Z6030,Z2230,Z2230⟩,⟨Z2863,Z7031,Z2863,Z2863⟩⟩,⟨⟨Z611,Z4084,Z611,Z611⟩,⟨Z1756,(R Z5225 u93 93),Z1756,Z1756⟩,⟨(R u126 Z2377 126),Z6434,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u28 Z3080 28),Z7279,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3501,Z7675,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),Z4576,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1960,(R Z5540 u93 93),Z1960,Z1960⟩,⟨Z2599,Z6786,Z2599,Z2599⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z3710,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1106,(R (R Z4799 u91 91) u93 93),Z1106,Z1106⟩,⟨(R u121 Z2115 121),Z5800,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6910,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨Z503,Z3860,Z503,Z503⟩,⟨(R Z1469 u31 31),(R Z4956 u91 91),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2249,Z6126,Z2249,Z2249⟩,⟨Z2914,Z7078,Z2914,Z2914⟩⟩,⟨⟨(R Z674 u46 46),Z4214,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u100 Z1796 100),Z5290,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2422 u63 63),Z6522,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨(R u126 Z3207 126),Z7347,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3353,Z7468,(R u1 Z7 1)⟩,⟨(R u7 Z716 7),(R Z4336 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1860 100),(R Z5458 u91 91),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6695,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z194,Z3564,Z7835,Z194⟩,⟨(R u84 Z999 84),Z4644,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1995 7),(R Z5575 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2633,Z6827,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z369 71),Z3757,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1198,Z4855,Z1198,Z1198⟩,⟨Z2180,Z5860,Z2180,Z2180⟩,⟨(R u126 Z2803 126),Z6953,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u28 Z558 28),(R Z3992 u91 91),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1692 65),Z5018,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u100 Z2279 100),Z6298,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u121 Z2949 121),Z7156,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,Z7541,(R u65 Z27 65)⟩,⟨Z799,(R Z4362 u91 91),Z799,Z799⟩,⟨Z1893,(R Z5477 u91 91),Z1893,Z1893⟩,⟨(R u57 Z2509 57),Z6735,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z284,Z3613,Z284,Z284⟩,⟨Z1028,Z4700,Z1028,Z1028⟩,⟨Z2044,Z5745,Z2044,Z2044⟩,⟨Z2660,Z6871,Z2660,Z2660⟩⟩,⟨⟨Z436,Z3793,Z436,Z436⟩,⟨(R u96 Z1228 96),Z4876,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2210,Z5978,Z2210,Z2210⟩,⟨Z2838,Z6987,Z2838,Z2838⟩⟩,⟨⟨Z590,Z4038,Z590,Z590⟩,⟨(R u100 Z1740 100),Z5054,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2323,Z6379,Z2323,Z2323⟩,⟨(R u57 Z3021 57),Z7201,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,Z7625,(R u1 Z44 1)⟩,⟨(R u65 Z843 65),Z4539,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,(R Z5496 u91 91),Z1925,Z1925⟩,⟨(R u121 Z2551 121),Z6762,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3672,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,Z4745,Z1079,Z1079⟩,⟨(R u100 Z2074 100),Z5772,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u100 Z2695 100),Z6894,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z479,Z3827,Z479,Z479⟩,⟨(R u28 Z1343 28),Z4901,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2235,Z6047,Z2235,Z2235⟩,⟨Z2878,Z7040,Z2878,Z2878⟩⟩,⟨⟨Z632,Z4099,Z632,Z632⟩,⟨Z1765,(R Z5230 u93 93),Z1765,Z1765⟩,⟨(R u126 Z2386 126),Z6450,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3118 u128 128),Z7286,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3517,Z7706,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),Z4583,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1966,(R Z5547 u93 93),Z1966,Z1966⟩,⟨Z2608,Z6792,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z337 7),Z3716,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,(R Z4805 u91 91),Z1114,Z1114⟩,⟨(R u121 Z2123 121),Z5812,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2738,Z6916,Z2738,Z2738⟩⟩,⟨⟨Z519,Z3866,Z519,Z519⟩,⟨(R u62 (R u26 Z1507 26) 62),(R Z4961 u91 91),(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩,⟨Z2258,Z6162,Z2258,Z2258⟩,⟨(R Z2925 u128 128),Z7091,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z678 u46 46),Z4223,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1817,Z5305,Z1817,Z1817⟩,⟨Z2428,Z6610,Z2428,Z2428⟩,⟨(R u127 (R u95 Z3256 95) 127),Z7383,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3373,Z7476,(R u1 Z14 1)⟩,⟨Z758,(R Z4343 u91 91),Z758,Z758⟩,⟨(R u100 Z1864 100),(R Z5462 u91 91),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6710,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3570,Z7845,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1006 84),Z4667,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2010 71),(R Z5581 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2642,Z6856,Z2642,Z2642⟩⟩,⟨⟨(R u1 Z389 1),Z3761,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1206 u32 32),Z4861,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2187,Z5875,Z2187,Z2187⟩,⟨(R u126 Z2812 126),Z6964,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z564,Z4012,Z564,Z564⟩,⟨(R u65 Z1700 65),Z5027,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u100 Z2283 100),Z6326,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u121 Z2955 121),Z7168,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3425,Z7572,(R u65 Z31 65)⟩,⟨(R u96 Z803 96),(R Z4395 u93 93),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1900,(R Z5482 u91 91),Z1900,Z1900⟩,⟨(R u57 Z2518 57),Z6743,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z290,Z3633,Z290,Z290⟩,⟨Z1046,Z4712,Z1046,Z1046⟩,⟨(R u100 Z2057 100),Z5754,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2664,Z6877,Z2664,Z2664⟩⟩,⟨⟨(R u26 Z452 26),Z3801,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u57 Z1248 57),Z4884,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,Z6002,Z2217,Z2217⟩,⟨(R Z2850 u63 63),Z7014,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z596 u92 92),Z4043,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1746,(R Z5213 u91 91),Z1746,Z1746⟩,⟨Z2334,Z6390,Z2334,Z2334⟩,⟨(R u57 Z3034 57),Z7226,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3471,Z7635,(R u65 Z64 65)⟩,⟨(R u65 Z851 65),Z4548,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5501 u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2564,Z6767,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z315 7),Z3679,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1087,Z4749,Z1087,Z1087⟩,⟨(R u57 Z2086 57),Z5780,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u100 Z2700 100),Z6898,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z488,Z3833,Z488,Z488⟩,⟨(R Z1367 u31 31),Z4927,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2239,Z6079,Z2239,Z2239⟩,⟨Z2897,Z7049,Z2897,Z2897⟩⟩,⟨⟨(R Z650 u93 93),Z4111,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1782,Z5266,Z1782,Z1782⟩,⟨(R u126 Z2393 126),Z6486,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7302,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3527,Z7719,Z141⟩,⟨(R Z915 u90 90),Z4607,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1973,(R Z5553 u93 93),Z1973,Z1973⟩,⟨Z2613,Z6806,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),Z3727,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),(R Z4809 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2136,Z5824,Z2136,Z2136⟩,⟨(R Z2744 u54 54),Z6926,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3875,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u62 (R u26 Z1519 26) 62),(R Z4969 u93 93),(R u62 (R u26 Z1519 26) 62),(R u62 (R u26 Z1519 26) 62)⟩,⟨(R Z2267 u36 36),Z6183,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R Z2930 u128 128),Z7112,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z689,Z4243,Z689,Z689⟩,⟨(R u100 Z1848 100),(R (R Z5421 u91 91) u93 93),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2433 127),Z6639,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3318,Z7387,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,Z7482,(R u1 Z18 1)⟩,⟨Z780,(R Z4350 u91 91),Z780,Z780⟩,⟨(R u100 Z1868 100),(R Z5468 u91 91),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2493,Z6723,Z2493,Z2493⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3585,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1015 84),Z4680,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2018 71),Z5710,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2649,Z6863,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z418 65),Z3776,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),Z4865,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2193,Z5943,Z2193,Z2193⟩,⟨(R u126 Z2818 126),Z6975,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z574,Z4026,Z574,Z574⟩,⟨Z1706,Z5034,Z1706,Z1706⟩,⟨Z2291,Z6342,Z2291,Z2291⟩,⟨(R u121 Z2962 121),Z7182,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨Z35,Z3441,Z7613,Z35⟩,⟨(R u1 Z814 1),(R Z4408 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1911,(R Z5486 u91 91),Z1911,Z1911⟩,⟨(R u121 Z2535 121),Z6749,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z295,Z3647,Z295,Z295⟩,⟨Z1056,Z4722,Z1056,Z1056⟩,⟨(R u100 Z2062 100),Z5758,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2668,Z6884,Z2668,Z2668⟩⟩,⟨⟨Z458,Z3808,Z458,Z458⟩,⟨(R u28 (R u26 Z1289 26) 28),Z4889,(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,⟨Z2224,Z6018,Z2224,Z2224⟩,⟨Z2854,Z7024,Z2854,Z2854⟩⟩,⟨⟨Z600,(R Z4062 u91 91),Z600,Z600⟩,⟨(R u100 Z1752 100),(R Z5217 u91 91),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2344 u125 125),Z6422,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7267,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,Z7662,(R u65 Z69 65)⟩,⟨Z864,Z4562,Z864,Z864⟩,⟨Z1951,(R Z5532 u93 93),Z1951,Z1951⟩,⟨(R (R Z2585 u54 54) u58 58),Z6775,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z3694,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1100 u54 54),Z4775,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u57 Z2097 57),Z5794,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u84 Z2705 84),Z6902,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R Z492 u90 90),Z3840,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u28 (R u26 Z1410 26) 28),Z4934,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2243,Z6091,Z2243,Z2243⟩,⟨(R (R Z2904 u54 54) u64 64),Z7056,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z654,Z4116,Z654,Z654⟩,⟨(R Z1790 u36 36),Z5272,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2402,Z6510,Z2402,Z2402⟩,⟨(R u62 Z3183 62),Z7326,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3534,Z7723,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z938 u20 20),Z4616,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1977,(R Z5562 u93 93),Z1977,Z1977⟩,⟨Z2619,Z6813,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z361 71),Z3737,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R Z4816 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5833,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2761,Z6934,Z2761,Z2761⟩⟩,⟨⟨(R u28 Z549 28),Z3879,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1659,(R Z4977 u93 93),Z1659,Z1659⟩,⟨Z2271,Z6226,Z2271,Z2271⟩,⟨(R u57 Z2941 57),Z7123,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4314 u91 91) u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1852 100),(R (R Z5425 u91 91) u93 93),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u127 Z2441 127),Z6662,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3325,Z7416,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3339,Z7438,(R u1 Z4 1)⟩,⟨(R u7 Z707 7),(R Z4330 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1857 100),(R Z5454 u91 91),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2461,Z6686,Z2461,Z2461⟩⟩,⟨⟨(R u100 Z185 100),Z3550,Z7826,(R u100 Z185 100)⟩,⟨(R u84 Z947 84),Z4639,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1990 7),(R Z5572 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2629,Z6822,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z366 71),Z3753,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R Z4824 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,Z5850,Z2166,Z2166⟩,⟨(R Z2770 u125 125),Z6944,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z555,Z3983,Z555,Z555⟩,⟨(R u1 Z1675 1),Z5015,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u100 Z2276 100),Z6271,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u57 Z2946 57),Z7152,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3388,Z7516,(R u65 Z23 65)⟩,⟨(R u96 Z796 96),(R Z4358 u91 91),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1876,(R Z5474 u91 91),Z1876,Z1876⟩,⟨(R Z2505 u128 128),Z6731,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z268,Z3594,Z268,Z268⟩,⟨(R (R u84 Z1021 84) u92 92),Z4687,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2030,Z5730,Z2030,Z2030⟩,⟨Z2657,Z6868,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z428 65),Z3784,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z4872,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2204,Z5962,Z2204,Z2204⟩,⟨Z2831,Z6980,Z2831,Z2831⟩⟩,⟨⟨Z583,Z4035,Z583,Z583⟩,⟨(R Z1734 u36 36),Z5048,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2318 u46 46),Z6370,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7195,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3454,Z7620,(R u1 Z40 1)⟩,⟨(R u1 Z828 1),Z4515,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1922,(R Z5492 u91 91),Z1922,Z1922⟩,⟨(R u121 Z2547 121),Z6758,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3665,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R Z4737 u93 93),Z1076,Z1076⟩,⟨Z2071,Z5769,Z2071,Z2071⟩,⟨(R (R Z2691 u20 20) u36 36),Z6889,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z470,Z3824,Z470,Z470⟩,⟨(R u28 (R u26 Z1302 26) 28),Z4896,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2232,Z6031,Z2232,Z2232⟩,⟨(R u127 Z2865 127),Z7032,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z620,Z4086,Z620,Z620⟩,⟨Z1757,(R Z5227 u93 93),Z1757,Z1757⟩,⟨(R u126 Z2380 126),Z6435,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u28 Z3081 28),Z7281,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3503,Z7676,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z891 84),Z4579,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1962,(R Z5543 u93 93),Z1962,Z1962⟩,⟨Z2602,Z6787,Z2602,Z2602⟩⟩,⟨⟨Z334,Z3712,Z334,Z334⟩,⟨Z1108,(R Z4802 u91 91),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z5803,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6911,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z514,Z3861,Z514,Z514⟩,⟨(R Z1470 u31 31),(R Z4957 u91 91),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2252,Z6138,Z2252,Z2252⟩,⟨Z2916,Z7087,Z2916,Z2916⟩⟩,⟨⟨(R Z675 u46 46),Z4215,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u100 Z1797 100),Z5296,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2423,Z6526,Z2423,Z2423⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7371,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3355,Z7469,(R u1 Z10 1)⟩,⟨(R u7 Z720 7),(R Z4338 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1861 100),(R Z5459 u91 91),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6698,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3566,Z7836,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),Z4651,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1996 7),(R Z5577 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2635,Z6828,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z370 71),Z3758,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4856,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2183,Z5864,Z2183,Z2183⟩,⟨(R u126 Z2806 126),Z6956,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u28 Z560 28),(R Z3995 u93 93),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1694 65),Z5019,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2280,Z6302,Z2280,Z2280⟩,⟨(R u121 Z2951 121),Z7158,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3415,Z7552,(R u65 Z28 65)⟩,⟨(R u96 Z800 96),(R Z4364 u91 91),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1894,(R Z5478 u91 91),Z1894,Z1894⟩,⟨(R u57 Z2512 57),Z6737,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z287,Z3620,Z287,Z287⟩,⟨Z1032,Z4702,Z1032,Z1032⟩,⟨(R Z2052 u36 36),Z5748,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2661,Z6872,Z2661,Z2661⟩⟩,⟨⟨Z440,Z3795,Z440,Z440⟩,⟨Z1235,Z4880,Z1235,Z1235⟩,⟨Z2211,Z5982,Z2211,Z2211⟩,⟨(R Z2846 u63 63),Z6990,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R Z593 u92 92),Z4039,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1741 100),(R (R Z5208 u91 91) u93 93),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2325,Z6382,Z2325,Z2325⟩,⟨(R u57 Z3022 57),Z7209,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,Z7626,(R u1 Z45 1)⟩,⟨(R u65 Z845 65),Z4543,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,(R Z5497 u91 91),Z1928,Z1928⟩,⟨Z2556,Z6763,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z309 7),Z3674,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1081,Z4746,Z1081,Z1081⟩,⟨(R u100 Z2075 100),Z5774,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u84 Z2696 84),Z6895,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z481,Z3828,Z481,Z481⟩,⟨(R u28 Z1349 28),(R Z4922 u91 91),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2236,Z6054,Z2236,Z2236⟩,⟨Z2884,Z7046,Z2884,Z2884⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4100,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1776,(R Z5231 u93 93),Z1776,Z1776⟩,⟨(R u126 Z2388 126),Z6470,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7288,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3519,Z7707,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),Z4584,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1969,(R Z5548 u93 93),Z1969,Z1969⟩,⟨Z2610,Z6800,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z338 7),Z3718,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1118,(R Z4806 u91 91),Z1118,Z1118⟩,⟨(R u121 Z2125 121),Z5814,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2740 u54 54),Z6917,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z523,Z3868,Z523,Z523⟩,⟨(R u62 Z1509 62),(R Z4962 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2261,Z6163,Z2261,Z2261⟩,⟨(R Z2926 u128 128),Z7100,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z679,Z4227,Z679,Z679⟩,⟨(R u100 Z1845 100),Z5308,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2429,Z6618,Z2429,Z2429⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7384,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,Z7477,(R u1 Z15 1)⟩,⟨Z771,(R Z4344 u91 91),Z771,Z771⟩,⟨(R u100 Z1865 100),(R Z5464 u91 91),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2485,Z6713,Z2485,Z2485⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3575,Z7848,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1008 84),Z4668,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2012 71),(R Z5582 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2645,Z6857,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z392 1),Z3762,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1207 u20 20) u32 32),Z4862,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2188,Z5911,Z2188,Z2188⟩,⟨(R u126 Z2813 126),Z6965,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u28 Z565 28),Z4014,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1701 65),Z5029,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u100 Z2285 100),Z6330,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u121 Z2956 121),Z7173,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,Z7582,(R u65 Z32 65)⟩,⟨(R u96 Z804 96),(R Z4399 u93 93),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1905,(R Z5483 u91 91),Z1905,Z1905⟩,⟨(R u57 Z2521 57),Z6744,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z291,Z3642,Z291,Z291⟩,⟨Z1047,Z4714,Z1047,Z1047⟩,⟨Z2058,Z5755,Z2058,Z2058⟩,⟨Z2665,Z6878,Z2665,Z2665⟩⟩,⟨⟨Z453,Z3803,Z453,Z453⟩,⟨(R u57 Z1253 57),Z4885,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2220,Z6006,Z2220,Z2220⟩,⟨(R Z2851 u63 63),Z7016,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z597 u92 92),Z4044,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u100 Z1749 100),(R Z5214 u91 91),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2336,Z6394,Z2336,Z2336⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7232,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3472,Z7637,(R u65 Z66 65)⟩,⟨(R u65 Z853 65),Z4554,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5503 u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2576,Z6772,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z316 7),Z3689,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,(R Z4769 u91 91),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z5781,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u84 Z2701 84),Z6899,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R Z489 u90 90),Z3835,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u28 (R u26 Z1397 26) 28),Z4930,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2240,Z6082,Z2240,Z2240⟩,⟨(R (R Z2899 u54 54) u64 64),Z7051,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4112,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1787 u36 36),Z5268,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 Z2394 126),Z6490,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7306,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3530,Z7720,(R Z162 u20 20)⟩,⟨Z917,Z4608,Z917,Z917⟩,⟨Z1974,(R Z5557 u93 93),Z1974,Z1974⟩,⟨Z2616,Z6810,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z342 7),Z3729,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),(R Z4810 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2138,Z5826,Z2138,Z2138⟩,⟨Z2755,Z6927,Z2755,Z2755⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3876,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u62 Z1520 62),(R Z4971 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2268 u36 36),Z6190,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u57 Z2938 57),Z7113,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z691,Z4246,Z691,Z691⟩,⟨(R u100 Z1849 100),(R (R Z5422 u91 91) u93 93),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u127 Z2435 127),Z6642,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3319,Z7393,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,Z7484,(R u65 Z19 65)⟩,⟨(R Z781 u32 32),(R Z4352 u91 91),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u100 Z1869 100),(R Z5469 u91 91),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2495,Z6724,Z2495,Z2495⟩⟩,⟨⟨Z247,Z3586,Z247,Z247⟩,⟨(R (R u84 Z1017 84) u92 92),Z4683,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2019 71),Z5715,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2651,Z6864,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z421 65),Z3778,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),Z4866,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2194,Z5947,Z2194,Z2194⟩,⟨Z2821,Z6976,Z2821,Z2821⟩⟩,⟨⟨Z576,Z4027,Z576,Z576⟩,⟨Z1712,Z5040,Z1712,Z1712⟩,⟨Z2295,Z6346,Z2295,Z2295⟩,⟨(R u121 Z2963 121),Z7184,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3443,Z7614,(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R Z4411 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,(R Z5488 u91 91),Z1914,Z1914⟩,⟨(R u121 Z2538 121),Z6750,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z296,Z3649,Z296,Z296⟩,⟨(R (R Z1070 u87 87) u93 93),Z4723,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u100 Z2067 100),Z5759,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2671,Z6885,Z2671,Z2671⟩⟩,⟨⟨(R u26 Z459 26),Z3809,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u28 (R u26 Z1290 26) 28),Z4890,(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2225,Z6022,Z2225,Z2225⟩,⟨(R u127 Z2856 127),Z7025,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z602,(R Z4063 u91 91),Z602,Z602⟩,⟨(R u100 Z1753 100),(R Z5218 u91 91),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2345 u125 125),Z6426,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7272,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,Z7667,(R u65 Z70 65)⟩,⟨(R u26 Z873 26),Z4563,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1954,(R Z5534 u93 93),Z1954,Z1954⟩,⟨(R (R Z2586 u54 54) u58 58),Z6777,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3696,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1101 u54 54),Z4777,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u57 Z2099 57),Z5796,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u84 Z2707 84),Z6904,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z493,Z3841,Z493,Z493⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z4935,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2245,Z6094,Z2245,Z2245⟩,⟨Z2907,Z7062,Z2907,Z2907⟩⟩,⟨⟨Z657,(R Z4196 u91 91),Z657,Z657⟩,⟨Z1791,Z5275,Z1791,Z1791⟩,⟨Z2406,Z6511,Z2406,Z2406⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),Z7336,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3538,Z7805,(R (R Z166 u20 20) u36 36)⟩,⟨(R Z940 u20 20),Z4623,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5563 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2620,Z6815,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z362 71),Z3738,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R Z4817 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5835,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2764,Z6938,Z2764,Z2764⟩⟩,⟨⟨Z551,Z3881,Z551,Z551⟩,⟨(R u1 Z1663 1),Z5008,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2272,Z6231,Z2272,Z2272⟩,⟨(R u57 Z2942 57),Z7145,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4315 u91 91) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1853 100),(R (R Z5426 u91 91) u93 93),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u127 Z2444 127),Z6666,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3326,Z7417,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,Z7462,(R u1 Z5 1)⟩,⟨(R u7 Z710 7),(R Z4332 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1858 100),(R Z5455 u91 91),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2463,Z6690,Z2463,Z2463⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3551,Z7833,(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R Z969 u87 87) u91 91),Z4642,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u7 Z1992 7),(R Z5573 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2630,Z6823,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z367 71),Z3754,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1151 u31 31),Z4850,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2171,Z5855,Z2171,Z2171⟩,⟨(R Z2771 u125 125),Z6945,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u28 Z556 28),Z3984,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1680,Z5016,Z1680,Z1680⟩,⟨(R u100 Z2277 100),Z6286,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u57 Z2947 57),Z7153,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3390,Z7520,(R u65 Z25 65)⟩,⟨Z797,(R Z4359 u91 91),Z797,Z797⟩,⟨Z1879,(R Z5475 u91 91),Z1879,Z1879⟩,⟨(R Z2506 u128 128),Z6732,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z269,Z3595,Z269,Z269⟩,⟨(R (R u84 Z1022 84) u92 92),Z4688,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2033,Z5736,Z2033,Z2033⟩,⟨Z2658,Z6869,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z430 65),Z3787,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z4873,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2207,Z5970,Z2207,Z2207⟩,⟨Z2832,Z6981,Z2832,Z2832⟩⟩,⟨⟨Z585,Z4036,Z585,Z585⟩,⟨(R Z1735 u36 36),Z5049,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2319 u46 46),Z6374,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3018,Z7196,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3455,Z7621,(R u1 Z41 1)⟩,⟨(R u1 Z830 1),Z4519,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1923,(R Z5494 u91 91),Z1923,Z1923⟩,⟨(R u121 Z2548 121),Z6759,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3670,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,Z4742,Z1077,Z1077⟩,⟨Z2072,Z5770,Z2072,Z2072⟩,⟨(R (R Z2692 u20 20) u36 36),Z6890,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨Z473,Z3825,Z473,Z473⟩,⟨(R u26 Z1305 26),Z4898,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2233,Z6043,Z2233,Z2233⟩,⟨(R u127 Z2868 127),Z7037,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z621,Z4092,Z621,Z621⟩,⟨Z1758,(R Z5228 u93 93),Z1758,Z1758⟩,⟨(R u126 Z2382 126),Z6438,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u28 Z3091 28),Z7282,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3505,Z7677,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z894 84),Z4581,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1963,(R Z5544 u93 93),Z1963,Z1963⟩,⟨Z2605,Z6788,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z335 7),Z3713,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1109,(R Z4803 u91 91),Z1109,Z1109⟩,⟨(R u121 Z2119 121),Z5805,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2719,Z6912,Z2719,Z2719⟩⟩,⟨⟨Z515,Z3862,Z515,Z515⟩,⟨(R Z1471 u31 31),(R Z4959 u91 91),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2254,Z6146,Z2254,Z2254⟩,⟨Z2917,Z7089,Z2917,Z2917⟩⟩,⟨⟨(R Z676 u46 46),Z4216,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u100 Z1799 100),Z5300,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2426 u63 63),Z6527,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨(R u127 Z3254 127),Z7377,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,Z7474,(R u1 Z12 1)⟩,⟨(R u7 Z723 7),(R Z4340 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1862 100),(R Z5460 u91 91),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6702,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3568,Z7837,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1002 84),Z4659,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),(R Z5578 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2637,Z6833,Z2637,Z2637⟩⟩,⟨⟨Z386,Z3759,Z386,Z386⟩,⟨(R (R Z1204 u20 20) u32 32),Z4857,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2185,Z5866,Z2185,Z2185⟩,⟨(R u126 Z2807 126),Z6957,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u28 Z562 28),Z4007,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1695 65),Z5022,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2281,Z6318,Z2281,Z2281⟩,⟨(R u121 Z2952 121),Z7159,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3422,Z7553,(R u65 Z29 65)⟩,⟨(R u96 Z801 96),(R Z4379 u93 93),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1897,(R Z5479 u91 91),Z1897,Z1897⟩,⟨(R u57 Z2515 57),Z6741,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z288,Z3627,Z288,Z288⟩,⟨Z1038,Z4704,Z1038,Z1038⟩,⟨(R Z2053 u36 36),Z5750,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2662,Z6873,Z2662,Z2662⟩⟩,⟨⟨Z447,Z3799,Z447,Z447⟩,⟨(R u57 (R u26 Z1239 26) 57),Z4881,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2212,Z5986,Z2212,Z2212⟩,⟨Z2848,Z7010,Z2848,Z2848⟩⟩,⟨⟨Z594,Z4041,Z594,Z594⟩,⟨Z1743,(R Z5211 u91 91),Z1743,Z1743⟩,⟨Z2330,Z6383,Z2330,Z2330⟩,⟨(R u57 Z3032 57),Z7220,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3469,Z7630,(R u65 Z62 65)⟩,⟨(R u65 Z847 65),Z4546,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R Z5499 u91 91),Z1931,Z1931⟩,⟨Z2560,Z6764,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z310 7),Z3675,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1082,Z4747,Z1082,Z1082⟩,⟨Z2080,Z5776,Z2080,Z2080⟩,⟨(R u100 Z2698 100),Z6896,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z484,Z3829,Z484,Z484⟩,⟨(R u28 Z1350 28),(R Z4923 u93 93),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2237,Z6058,Z2237,Z2237⟩,⟨Z2885,Z7047,Z2885,Z2885⟩⟩,⟨⟨(R Z647 u79 79),Z4107,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1777,(R Z5232 u93 93),Z1777,Z1777⟩,⟨(R u126 Z2390 126),Z6471,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7300,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3521,Z7712,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),Z4594,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1971,(R Z5549 u93 93),Z1971,Z1971⟩,⟨Z2611,Z6801,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z339 7),Z3719,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1121,(R Z4807 u91 91),Z1121,Z1121⟩,⟨(R u121 Z2126 121),Z5818,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2741 u54 54),Z6919,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3873,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u62 Z1510 62),(R Z4963 u91 91),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2264 u36 36),Z6178,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R Z2928 u128 128),Z7101,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z680,Z4231,Z680,Z680⟩,⟨(R u100 Z1846 100),Z5310,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u127 Z2430 127),Z6622,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7385,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,Z7478,(R u1 Z16 1)⟩,⟨Z773,(R Z4346 u91 91),Z773,Z773⟩,⟨(R u100 Z1866 100),(R Z5466 u91 91),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2487,Z6714,Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3579,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1009 84),Z4676,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2013 71),(R Z5584 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2646,Z6858,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z398 1),Z3763,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1208 u20 20) u32 32),Z4863,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2189,Z5923,Z2189,Z2189⟩,⟨(R u126 Z2815 126),Z6971,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u28 Z566 28),Z4019,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1703 65),Z5031,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u100 Z2286 100),Z6334,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u121 Z2957 121),Z7176,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3428,Z7606,(R u65 Z33 65)⟩,⟨(R Z806 u79 79),(R Z4403 u93 93),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1908,(R Z5484 u91 91),Z1908,Z1908⟩,⟨(R u57 Z2522 57),Z6745,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z293,Z3644,Z293,Z293⟩,⟨Z1048,Z4715,Z1048,Z1048⟩,⟨Z2059,Z5756,Z2059,Z2059⟩,⟨Z2666,Z6879,Z2666,Z2666⟩⟩,⟨⟨(R u26 Z456 26),Z3805,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u57 Z1254 57),Z4886,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2222,Z6010,Z2222,Z2222⟩,⟨Z2852,Z7022,Z2852,Z2852⟩⟩,⟨⟨(R Z598 u92 92),Z4055,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u100 Z1750 100),(R Z5215 u91 91),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2339,Z6398,Z2339,Z2339⟩,⟨(R u121 Z3046 121),Z7242,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3473,Z7641,(R u65 Z67 65)⟩,⟨(R u65 Z854 65),Z4556,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5504 u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6773,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3690,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1090,(R Z4770 u93 93),Z1090,Z1090⟩,⟨(R u57 Z2091 57),Z5784,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6900,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R Z490 u90 90),Z3837,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z4931,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2241,Z6083,Z2241,Z2241⟩,⟨(R (R Z2900 u54 54) u64 64),Z7052,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z652,Z4114,Z652,Z652⟩,⟨(R Z1788 u36 36),Z5270,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2396,Z6502,Z2396,Z2396⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7314,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3531,Z7721,(R Z163 u36 36)⟩,⟨Z932,Z4614,Z932,Z932⟩,⟨Z1975,(R Z5559 u93 93),Z1975,Z1975⟩,⟨Z2617,Z6811,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z343 7),Z3733,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),(R Z4811 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2145,Z5830,Z2145,Z2145⟩,⟨Z2757,Z6928,Z2757,Z2757⟩⟩,⟨⟨Z546,Z3877,Z546,Z546⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z4973 u93 93),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2269,Z6210,Z2269,Z2269⟩,⟨(R u57 Z2939 57),Z7120,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z693,Z4247,Z693,Z693⟩,⟨(R u100 Z1850 100),(R (R Z5423 u91 91) u93 93),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2438,Z6646,Z2438,Z2438⟩,⟨Z3322,Z7394,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,Z7495,(R u65 Z20 65)⟩,⟨(R Z783 u32 32),(R Z4354 u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1870 100),(R Z5470 u91 91),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R Z2501 u128 128),Z6725,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z261,Z3589,Z261,Z261⟩,⟨(R (R u84 Z1018 84) u92 92),Z4684,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u71 Z2021 71),Z5718,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2652,Z6865,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z422 65),Z3780,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1222 96),Z4869,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2196,Z5954,Z2196,Z2196⟩,⟨Z2825,Z6977,Z2825,Z2825⟩⟩,⟨⟨Z577,Z4029,Z577,Z577⟩,⟨Z1717,Z5042,Z1717,Z1717⟩,⟨Z2310,Z6350,Z2310,Z2310⟩,⟨(R (R u121 Z2964 121) u125 125),Z7186,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3446,Z7617,(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R Z4414 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,(R Z5489 u91 91),Z1919,Z1919⟩,⟨(R u121 Z2541 121),Z6751,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z297,Z3651,Z297,Z297⟩,⟨(R (R Z1073 u87 87) u93 93),Z4724,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R u100 Z2068 100),Z5764,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2677,Z6886,Z2677,Z2677⟩⟩,⟨⟨(R u26 Z460 26),Z3818,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u28 (R u26 Z1291 26) 28),Z4891,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2226,Z6026,Z2226,Z2226⟩,⟨(R u127 Z2859 127),Z7026,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z605,(R Z4064 u91 91),Z605,Z605⟩,⟨(R u100 Z1754 100),(R Z5219 u91 91),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2346 u125 125),Z6427,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u121 Z3058 121),Z7273,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,Z7673,(R u65 Z71 65)⟩,⟨(R u26 Z882 26),Z4567,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1956,(R Z5536 u93 93),Z1956,Z1956⟩,⟨Z2590,Z6779,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z326 71),Z3707,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1102 u54 54),Z4780,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2100 57),Z5798,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6905,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z499,Z3854,Z499,Z499⟩,⟨Z1455,(R (R Z4952 u91 91) u93 93),Z1455,Z1455⟩,⟨Z2246,Z6095,Z2246,Z2246⟩,⟨Z2910,Z7064,Z2910,Z2910⟩⟩,⟨⟨Z660,(R Z4199 u93 93),Z660,Z660⟩,⟨(R u100 Z1792 100),Z5278,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2408,Z6514,Z2408,Z2408⟩,⟨(R u126 Z3204 126),Z7337,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3545,Z7818,(R u100 Z182 100)⟩,⟨(R Z941 u20 20),Z4627,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1984 7),(R Z5564 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2622,Z6816,Z2622,Z2622⟩⟩,⟨⟨(R u71 Z363 71),Z3739,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R Z4818 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5841,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z2766 u125 125),Z6939,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u28 Z552 28),(R Z3914 u91 91),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u1 Z1666 1),Z5010,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u100 Z2273 100),Z6238,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u57 Z2943 57),Z7146,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4316 u91 91) u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1854 100),(R (R Z5427 u91 91) u93 93),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2449 u79 79),Z6674,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3327,Z7418,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,Z7463,(R u1 Z6 1)⟩,⟨(R u7 Z714 7),(R Z4334 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1859 100),(R Z5457 u91 91),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2472,Z6694,Z2472,Z2472⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3563,Z7834,(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z997 84),Z4643,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1993 7),(R Z5574 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2632,Z6824,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z368 71),Z3756,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z4854,Z1182,Z1182⟩,⟨Z2177,Z5858,Z2177,Z2177⟩,⟨(R u126 Z2800 126),Z6947,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z557,(R Z3990 u91 91),Z557,Z557⟩,⟨(R u65 Z1689 65),Z5017,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2278,Z6294,Z2278,Z2278⟩,⟨(R (R u57 Z2948 57) u58 58),Z7154,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3412,Z7540,(R u65 Z26 65)⟩,⟨(R u96 Z798 96),(R Z4360 u91 91),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1888,(R Z5476 u91 91),Z1888,Z1888⟩,⟨Z2507,Z6733,Z2507,Z2507⟩⟩,⟨⟨Z270,Z3596,Z270,Z270⟩,⟨Z1023,Z4696,Z1023,Z1023⟩,⟨Z2038,Z5741,Z2038,Z2038⟩,⟨Z2659,Z6870,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z431 65),Z3789,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1227 84),Z4874,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2209,Z5974,Z2209,Z2209⟩,⟨Z2837,Z6986,Z2837,Z2837⟩⟩,⟨⟨Z587,Z4037,Z587,Z587⟩,⟨(R u100 Z1739 100),Z5052,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2320 u46 46),Z6378,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 Z3020 57),Z7197,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3456,Z7622,(R u1 Z42 1)⟩,⟨(R u65 Z840 65),Z4531,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z5495 u91 91),Z1924,Z1924⟩,⟨(R u121 Z2550 121),Z6760,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3671,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1078,Z4744,Z1078,Z1078⟩,⟨(R u100 Z2073 100),Z5771,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2693,Z6893,Z2693,Z2693⟩⟩,⟨⟨Z477,Z3826,Z477,Z477⟩,⟨(R (R u26 Z1313 26) u58 58),Z4899,(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨Z2234,Z6046,Z2234,Z2234⟩,⟨(R Z2874 u87 87),Z7038,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z625,Z4096,Z625,Z625⟩,⟨Z1763,(R Z5229 u93 93),Z1763,Z1763⟩,⟨(R u126 Z2384 126),Z6439,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7285,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3506,Z7682,(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z4582,Z897,Z897⟩,⟨Z1965,(R Z5545 u93 93),Z1965,Z1965⟩,⟨Z2607,Z6791,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z336 7),Z3715,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1112,(R Z4804 u91 91),Z1112,Z1112⟩,⟨(R u121 Z2121 121),Z5809,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2735,Z6915,Z2735,Z2735⟩⟩,⟨⟨Z517,Z3863,Z517,Z517⟩,⟨Z1472,(R Z4960 u91 91),Z1472,Z1472⟩,⟨Z2255,Z6155,Z2255,Z2255⟩,⟨Z2920,Z7090,Z2920,Z2920⟩⟩,⟨⟨(R Z677 u46 46),Z4219,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1805,Z5301,Z1805,Z1805⟩,⟨(R Z2427 u63 63),Z6530,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7379,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3359,Z7475,(R u1 Z13 1)⟩,⟨(R Z728 u31 31),(R Z4342 u91 91),(R Z728 u31 31),(R Z728 u31 31)⟩,⟨(R u100 Z1863 100),(R Z5461 u91 91),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2479 u64 64),Z6706,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3569,Z7838,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1003 84),Z4666,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2007 71),(R Z5579 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2639,Z6834,Z2639,Z2639⟩⟩,⟨⟨Z387,Z3760,Z387,Z387⟩,⟨(R Z1205 u20 20),Z4859,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2186,Z5869,Z2186,Z2186⟩,⟨(R u126 Z2809 126),Z6959,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u28 Z563 28),Z4011,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1698 65),Z5024,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u100 Z2282 100),Z6322,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u121 Z2953 121),Z7161,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3424,Z7562,(R u65 Z30 65)⟩,⟨Z802,(R Z4391 u93 93),Z802,Z802⟩,⟨Z1899,(R Z5481 u91 91),Z1899,Z1899⟩,⟨(R u57 Z2516 57),Z6742,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z289,Z3632,Z289,Z289⟩,⟨Z1044,Z4711,Z1044,Z1044⟩,⟨(R Z2055 u36 36),Z5753,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2663,Z6876,Z2663,Z2663⟩⟩,⟨⟨(R u26 Z450 26),Z3800,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4883,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2213,Z5998,Z2213,Z2213⟩,⟨(R Z2849 u63 63),Z7011,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z595 u92 92),Z4042,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1744,(R Z5212 u91 91),Z1744,Z1744⟩,⟨Z2332,Z6386,Z2332,Z2332⟩,⟨(R u57 Z3033 57),Z7221,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3470,Z7631,(R u65 Z63 65)⟩,⟨(R u65 Z849 65),Z4547,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,(R Z5500 u91 91),Z1937,Z1937⟩,⟨Z2563,Z6766,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z314 7),Z3677,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1084,Z4748,Z1084,Z1084⟩,⟨Z2083,Z5777,Z2083,Z2083⟩,⟨(R u84 Z2699 84),Z6897,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R Z487 u90 90),Z3830,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u28 Z1351 28),Z4926,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2238,Z6071,Z2238,Z2238⟩,⟨Z2888,Z7048,Z2888,Z2888⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4108,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1779,(R Z5233 u93 93),Z1779,Z1779⟩,⟨(R u126 Z2391 126),Z6474,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R Z3121 u92 92),Z7301,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3524,Z7718,(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,Z4604,Z909,Z909⟩,⟨Z1972,(R Z5552 u93 93),Z1972,Z1972⟩,⟨Z2612,Z6805,Z2612,Z2612⟩⟩,⟨⟨(R u7 Z340 7),Z3722,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),(R Z4808 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),Z5821,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2743 u54 54),Z6920,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R Z541 u79 79),Z3874,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u62 (R u26 Z1518 26) 62),(R Z4964 u91 91),(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩,⟨(R Z2266 u36 36),Z6182,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R Z2929 u128 128),Z7110,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z683,Z4239,Z683,Z683⟩,⟨(R u100 Z1847 100),(R (R Z5420 u91 91) u93 93),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2432,Z6634,Z2432,Z2432⟩,⟨Z3317,Z7386,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3378,Z7481,(R u1 Z17 1)⟩,⟨(R Z779 u32 32),(R Z4348 u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1867 100),(R Z5467 u91 91),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2489,Z6719,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3583,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1012 84),Z4679,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2016 71),Z5708,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2647,Z6862,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z415 65),Z3775,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z4864,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2190,Z5935,Z2190,Z2190⟩,⟨(R u126 Z2816 126),Z6974,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z573,Z4023,Z573,Z573⟩,⟨(R u65 Z1704 65),Z5032,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u100 Z2288 100),Z6338,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u121 Z2961 121),Z7181,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,Z7607,(R u65 Z34 65)⟩,⟨Z811,(R Z4407 u93 93),Z811,Z811⟩,⟨Z1909,(R Z5485 u91 91),Z1909,Z1909⟩,⟨(R u57 Z2525 57),Z6748,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z294,Z3645,Z294,Z294⟩,⟨Z1049,Z4716,Z1049,Z1049⟩,⟨(R u100 Z2061 100),Z5757,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2667,Z6883,Z2667,Z2667⟩⟩,⟨⟨(R u26 Z457 26),Z3806,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),Z4887,(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2223,Z6014,Z2223,Z2223⟩,⟨(R u127 Z2853 127),Z7023,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,⟨(R u100 Z1751 100),(R Z5216 u91 91),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2342 u125 125),Z6406,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u121 Z3047 121),Z7266,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3475,Z7661,(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z4559,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5506 u91 91),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6774,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z3691,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1098 u54 54),Z4774,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u57 Z2095 57),Z5786,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u100 Z2704 100),Z6901,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R Z491 u90 90),Z3839,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u28 Z1404 28),Z4932,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2242,Z6087,Z2242,Z2242⟩,⟨(R (R Z2902 u54 54) u64 64),Z7053,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z653,Z4115,Z653,Z653⟩,⟨(R Z1789 u36 36),Z5271,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2401,Z6506,Z2401,Z2401⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7317,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3533,Z7722,(R (R Z164 u20 20) u36 36)⟩,⟨Z935,Z4615,Z935,Z935⟩,⟨Z1976,(R Z5560 u93 93),Z1976,Z1976⟩,⟨Z2618,Z6812,Z2618,Z2618⟩⟩,⟨⟨(R u7 Z344 7),Z3735,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),(R Z4815 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2151,Z5832,Z2151,Z2151⟩,⟨Z2758,Z6933,Z2758,Z2758⟩⟩,⟨⟨Z547,Z3878,Z547,Z547⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R Z4975 u93 93),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨(R u100 Z2270 100),Z6222,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u57 Z2940 57),Z7122,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z696,Z4248,Z696,Z696⟩,⟨(R u100 Z1851 100),(R (R Z5424 u91 91) u93 93),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z2439 127),Z6654,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3323,Z7405,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,Z7506,(R u65 Z21 65)⟩,⟨(R Z784 u32 32),(R Z4356 u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1871,(R Z5471 u91 91),Z1871,Z1871⟩,⟨(R Z2503 u128 128),Z6726,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z264,Z3591,Z264,Z264⟩,⟨(R u84 Z1019 84),Z4685,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2022 71),Z5723,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2655,Z6866,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z424 65),Z3782,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1223 96),Z4870,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2198,Z5955,Z2198,Z2198⟩,⟨Z2826,Z6978,Z2826,Z2826⟩⟩,⟨⟨Z579,Z4032,Z579,Z579⟩,⟨Z1720,Z5044,Z1720,Z1720⟩,⟨Z2313,Z6354,Z2313,Z2313⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7187,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3451,Z7618,(R u1 Z38 1)⟩,⟨(R u1 Z825 1),(R Z4415 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1920,(R Z5490 u91 91),Z1920,Z1920⟩,⟨(R u121 Z2542 121),Z6756,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z298,Z3661,Z298,Z298⟩,⟨(R Z1074 u93 93),Z4734,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u100 Z2069 100),Z5766,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6887,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z462,Z3821,Z462,Z462⟩,⟨(R u28 (R u26 Z1299 26) 28),Z4892,(R u28 (R u26 Z1299 26) 28),(R u28 (R u26 Z1299 26) 28)⟩,⟨Z2228,Z6027,Z2228,Z2228⟩,⟨(R u127 Z2862 127),Z7027,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z609,Z4083,Z609,Z609⟩,⟨Z1755,(R Z5220 u91 91),Z1755,Z1755⟩,⟨(R Z2347 u125 125),Z6430,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3071,Z7278,Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z87,Z3500,Z7674,Z87⟩,⟨(R u26 Z884 26),Z4575,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1957,(R Z5538 u93 93),Z1957,Z1957⟩,⟨Z2596,Z6780,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z329 71),Z3708,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1103,Z4782,Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z5799,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u100 Z2709 100),Z6909,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z500,Z3859,Z500,Z500⟩,⟨Z1464,(R Z4955 u91 91),Z1464,Z1464⟩,⟨Z2248,Z6106,Z2248,Z2248⟩,⟨Z2911,Z7076,Z2911,Z2911⟩⟩,⟨⟨Z663,Z4211,Z663,Z663⟩,⟨(R u100 Z1793 100),Z5283,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2412,Z6518,Z2412,Z2412⟩,⟨(R u126 Z3205 126),Z7339,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3546,Z7819,(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z942 u20 20),Z4635,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1986 7),(R Z5566 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2623,Z6817,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z364 71),Z3741,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R Z4819 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5845,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z2767 u125 125),Z6940,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z553,Z3975,Z553,Z553⟩,⟨(R u1 Z1669 1),Z5012,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2274,Z6250,Z2274,Z2274⟩,⟨(R u57 Z2944 57),Z7147,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4326 u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1855 100),(R (R Z5428 u91 91) u93 93),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2454,Z6678,Z2454,Z2454⟩,⟨Z3335,Z7428,Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43798 ok43798)
