import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s36199 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277089) (lf 1044917583901868054) (lf 90117)) (node (lf 1008911880453079196) (lf 1035945571099918422) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592289) (lf 8855392017465150701620) (lf 4362592289) (lf 4362592289)) (node (lf 140202833862815) (lf 1103492968507588616) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 92368641532036) (lf 3391845) (lf 7674638258362913259556) (lf 92368641532036)) (node (lf 8486322024707295297670) (lf 864776895194464284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 7896161326730020814902) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643239) (lf 6493992579054663139336) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14026940557) (lf 819747500218302504) (lf 7674737355146901635140) (lf 14026940557)) (node (lf 792728653582860428) (lf 9371765736944066543656) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 8486457142587358347328) (lf 16040714443) (lf 16040714443)) (node (lf 130857723248810) (lf 7305577262904345001996) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 270345) (lf 1035927979182309430) (lf 270345) (lf 270345)) (node (lf 12550824099) (lf 864785691287486508) (lf 12550824099) (lf 12550824099)) (node (lf 999917878962176198) (lf 1144050653250650184) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1859795) (lf 7231844334202947633172) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1204359) (lf 3457325) (lf 6125039693076896153626) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1035953267681312868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 8486511179185817124916) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 7674476113383164837896) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 7453367402570055188518) (lf 81000834017446539126980612)) (node (lf 7046766629) (lf 8412634117704157593628) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874249) (lf 1116992771199811638) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 7305676339897124077576) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013723795) (lf 1026913083346157608) (lf 8560289163674697580624) (lf 12013723795)) (node (lf 11879702699) (lf 92365017120808) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298454544) (lf 8486511185782886891584) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856897103) (lf 6125012663782550487052) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 837755303000948874) (lf 954868679756480523) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 100617327796375) (lf 7084369478396991160372) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332425) (lf 8486511192379956658252) (lf 53332287332425) (lf 53332287332425)) (node (lf 2039929) (lf 7674728321559367811092) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 8191264180520473935898) (lf 2483134469)) (node (lf 95119098552453) (lf 756690505345335324) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840311491) (lf 8412553067204515938358) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 6051207670890045292552) (lf 15504007331) (lf 15504007331))) (node (node (lf 647199) (lf 3187075) (lf 1044928579018145834) (lf 647199)) (node (lf 792726454291169416) (lf 9150593952646429409308) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388921869) (lf 8412580091001303466042) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129453998121) (lf 936823494652968968) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117110136348821) (lf 98965106786356) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783085) (lf 8265105207707556298792) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 1080976068271767624) (lf 14295916739) (lf 14295916739)) (node (lf 16040911023) (lf 7453232280287582666764) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302559) (lf 117656804573256) (lf 1302559) (lf 1302559)) (node (lf 532533) (lf 7896071253637961613364) (lf 532533) (lf 532533)) (node (lf 136354006221012) (lf 8486511196778003169364) (lf 136354006221012) (lf 136354006221012)) (node (lf 3187075) (lf 7305631311597431685142) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 3195211) (lf 7969885240535582031904) (lf 319495)) (node (lf 56628540153895) (lf 8412526031313100505116) (lf 56628540153895) (lf 56628540153895)) (node (lf 98530627489893313900199942) (lf 918834384642572342) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497435301) (lf 7453178234893030866952) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695919) (lf 837755301926486044) (lf 8191264192615101841456) (lf 1695919)) (node (lf 12550758563) (lf 8486313014205142695976) (lf 12550758563) (lf 12550758563)) (node (lf 5436465227) (lf 105559156654144) (lf 5436465227) (lf 5436465227)) (node (lf 136905372803241) (lf 8560199052099731406856) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 963870386419851398) (lf 864791188308672523) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8855301943827497320616) (lf 6715425585324827770924) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 52232775721031) (lf 123151745499208) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192074417) (lf 5903633724897170210836) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14966579351) (lf 1026932874555457612) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244535) (lf 1116991671688036404) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034775) (lf 1117015860944044122) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 8781397859094644441110) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 7674728322658879438870) (lf 155659)) (node (lf 2617548835) (lf 123154631229530) (lf 2617548835) (lf 2617548835)) (node (lf 12953452704) (lf 8265105214304626065460) (lf 12953452704) (lf 12953452704)) (node (lf 1008928926440472734) (lf 1103509465208782916) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 352267) (lf 3359079) (lf 7674728330355460833316) (lf 352267)) (node (lf 22542605918217) (lf 864776896402423836) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 8486457137089800208438) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526599) (lf 7674584199774221926408) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879587985) (lf 92368037019688) (lf 8560226106682844512324) (lf 11879587985)) (node (lf 1062946280693858444) (lf 7527136365566029725736) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125297862) (lf 963875879414054976) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974509) (lf 8191020978444014092300) (lf 1974509) (lf 1974509))) (node (node (lf 1269787) (lf 1116992772475125814) (lf 1269787) (lf 1269787)) (node (lf 3557072917) (lf 9371810775139363586092) (lf 3557072917) (lf 3557072917)) (node (lf 999917328870719638) (lf 8486457149184428113996) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2040053) (lf 6493992585651732906004) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1335435) (lf 3309873) (lf 7305631313796454940698) (lf 1335435)) (node (lf 55528894308389) (lf 1117018061242564708) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161633475) (lf 8486529193584326639668) (lf 14161633475) (lf 14161633475)) (node (lf 123709958062240) (lf 6051198663690790535176) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 95118293049477) (lf 3457393) (lf 7674755353052736733222) (lf 95118293049477)) (node (lf 57727649128457) (lf 8265096193911231774748) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 9150593966940080570422) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454243881) (lf 8781415865796572561416) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7748434236364146507923) (lf 1080956278874701864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 1116985074618269736) (lf 16040452267) (lf 16040452267)) (node (lf 132505178579089) (lf 8486529200181396406336) (lf 132505178579089) (lf 132505178579089)) (node (lf 110621361578709332299202606) (lf 7305604284502109274124) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 18143888236557) (lf 1026926277485690944) (lf 18143888236557) (lf 18143888236557)) (node (lf 12282282134) (lf 7896026217641687826484) (lf 12282282134) (lf 12282282134)) (node (lf 5973385289) (lf 9150611993433217990732) (lf 5973385289) (lf 5973385289)) (node (lf 16712106216) (lf 8781559987581718446100) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 7453232291282698944544) (lf 9463472261)) (node (lf 125905424130181) (lf 6715389547731715719196) (lf 125905424130181) (lf 125905424130181)) (node (lf 125907840311429) (lf 9371783759039157452854) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 7231799291609604079624) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187975) (lf 3383707) (lf 7674737340853250474026) (lf 1187975)) (node (lf 1044931881915957384) (lf 7084324435803647606824) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306155323595) (lf 1116994970222919738) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807456308923179341512744) (lf 7305793433487435923464) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 954862087519248530) (lf 954862086377865268) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132504104607919) (lf 1116985074618417192) (lf 132504104607919) (lf 132504104607919)) (node (lf 963886882651390098) (lf 116554273030216) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 140203773452463) (lf 8560054939110678544396) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6375612447) (lf 123151745351691) (lf 6375612447) (lf 6375612447)) (node (lf 991285) (lf 8486367063997741006900) (lf 991285) (lf 991285)) (node (lf 52232909840411) (lf 8855464092651374805076) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 8191075027137100775446) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1368199) (lf 3211601) (lf 8191264183819008819232) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 819740898920677404) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768159698950) (lf 1026920777310076982) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074083391570215076) (lf 6125039683181291503624) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731789) (lf 954848891969896476) (lf 1044942872669356094) (lf 2214731789)) (node (lf 26941055131661) (lf 6863008542915004121128) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 1080969471201968192) (lf 5302214727) (lf 5302214727)) (node (lf 1117020816129425576) (lf 8560262102494514708488) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 188437) (lf 100064886849590) (lf 188437) (lf 188437)) (node (lf 8855301943827363070096) (lf 8264952087519248678956) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 103367511432038939215151126) (lf 136347495645256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057660081) (lf 7453160227091591118868) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 53328528777233) (lf 1117004867103031372) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823350956063) (lf 918833286070501428) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690001951) (lf 1117024657037197402) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293455) (lf 8191120063133374562326) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548899) (lf 3309863) (lf 7969885235038023893014) (lf 548899)) (node (lf 11476967587) (lf 136348770959450) (lf 11476967587) (lf 11476967587)) (node (lf 12953452704) (lf 9371909858729212428340) (lf 12953452704) (lf 12953452704)) (node (lf 1144036915261587614) (lf 5903588682303826657288) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 1400971) (lf 3178857) (lf 7453277330577507614758) (lf 1400971)) (node (lf 57727649128487) (lf 954848888547246108) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933703852101) (lf 963870381855916086) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071984270166999238) (lf 7231871349203642138632) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1543675923) (lf 954855489039663144) (lf 7969930297422576746566) (lf 1543675923)) (node (lf 4228259887) (lf 8265006128515753967656) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192783) (lf 9371909865326282195008) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 5903633720499123699724) (lf 16175177957) (lf 16175177957))) (node (node (lf 85232590831888008332066826) (lf 1008908580441292858) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 134152566751380) (lf 7822338316140471222316) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526426882133) (lf 963882476483821644) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523817079) (lf 7453250299084138692628) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597603) (lf 3277113) (lf 8191102050933888303130) (lf 1597603)) (node (lf 88255274414891845003001860) (lf 1117024658043895920) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042021443) (lf 8855473082258443518004) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 7231790284410349322248) (lf 1859683) (lf 1859683))) (node (node (lf 6346382602072256233604) (lf 3359091) (lf 8191291208715307974694) (lf 6346382602072256233604)) (node (lf 128104447402149) (lf 9371900838335818137628) (lf 128104447402149) (lf 128104447402149)) (node (lf 12175202411205714526218) (lf 9371981917422762115126) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66528037642341) (lf 7453277314084833198088) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5704491029) (lf 954857688331354156) (lf 5704491029) (lf 5704491029)) (node (lf 62125695672361) (lf 8265060171711282511912) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080978823360118928) (lf 9371981922920320254016) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16175194319) (lf 720652910354235404) (lf 16175194319) (lf 16175194319))) (node (node (lf 88521223397525) (lf 1080969473014235200) (lf 88521223397525) (lf 88521223397525)) (node (lf 450613) (lf 8486322028001467220020) (lf 450613) (lf 450613)) (node (lf 8120967257) (lf 9150548947436481200212) (lf 8120967257) (lf 8120967257)) (node (lf 2089087) (lf 7231817313704694988822) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 909815090625626144) (lf 10000375941)) (node (lf 125906229436549) (lf 8264916049926136627228) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026932878448541828) (lf 7896071254737473241142) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1603336999258325028) (lf 8191029983444245594120) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1302667) (lf 3506559) (lf 8560199070791429079082) (lf 1302667)) (node (lf 32438613270563) (lf 6715425583125804515368) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912724033677) (lf 9371909862027747311674) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835916005) (lf 8560172030501967134728) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5838725143) (lf 1008905281906409524) (lf 5838725143) (lf 5838725143)) (node (lf 106114751766673) (lf 9150593959243499175976) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 1117009263874179144) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913457) (lf 7969786150348663422988) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 4228112407) (lf 131950455947336) (lf 4228112407) (lf 4228112407)) (node (lf 11511308769138041061416) (lf 918833285130944564) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 745501) (lf 9372062998708729348180) (lf 745501) (lf 745501)) (node (lf 3178761) (lf 7453223278585886048278) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4899282953) (lf 3490133) (lf 7674593222366639472676) (lf 4899282953)) (node (lf 100617059377319) (lf 819740900128636956) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023109831) (lf 1144014369366540342) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616103) (lf 7453205256490795139080) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473609) (lf 1008892087766876188) (lf 1044943972181000254) (lf 3288473609)) (node (lf 97318390292645) (lf 7822239234749645635624) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 7896125303430559924288) (lf 7449731143) (lf 7449731143)) (node (lf 16040960203) (lf 5682263784414951669772) (lf 16040960203) (lf 16040960203))) (node (node (lf 188425) (lf 954863185889493046) (lf 188425) (lf 188425)) (node (lf 3959873587) (lf 819749695013699628) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 1035953265466703944) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919390896) (lf 6125012668180596998164) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 123705863954589) (lf 1026937272601968724) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823216705567) (lf 8855355988668131672116) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451407) (lf 9150612004428334268512) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 7969786155846221561878) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 8191291199919214952470) (lf 1204357)) (node (lf 12013854883) (lf 1035951068658057312) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 1080962874132348980) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 6493884492663606050824) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 24740957888517) (lf 3244399) (lf 936839987327385638) (lf 24740957888517)) (node (lf 3288670245) (lf 7822338307344378200092) (lf 3288670245) (lf 3288670245)) (node (lf 48933166948361) (lf 9371909859828724056118) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071983720075411622) (lf 8560036922513145774088) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403094675) (lf 92368305602600) (lf 8560262138778398425162) (lf 10403094675)) (node (lf 7449468971) (lf 9150449844055423057960) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192777) (lf 1080969471202115648) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906676909) (lf 7231799293808627335180) (lf 15906676909) (lf 15906676909))) (node (node (lf 102815008792731) (lf 105562444988480) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309031) (lf 8265096202707324796972) (lf 4228309031) (lf 4228309031)) (node (lf 6510288983) (lf 1080976068271882316) (lf 6510288983) (lf 6510288983)) (node (lf 8523800679) (lf 909808493555859476) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1409359877) (lf 3244351) (lf 909811792090742810) (lf 1409359877)) (node (lf 99517413499043) (lf 6715371533333206204444) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042086981) (lf 7084387493895012302902) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 7969660047360073564168) (lf 15369789635) (lf 15369789635))) (node (node (lf 253969) (lf 3408249) (lf 7453277332776530870314) (lf 253969)) (node (lf 97318121808009) (lf 1116978477548650524) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893198019) (lf 7822284280641524072506) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738601) (lf 8781442887394336833544) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117108525670547) (lf 819754097288069172) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494582086001678942224) (lf 8265096200508301541416) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 963882476215304264) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735759) (lf 738667308863750156) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 87971467575444) (lf 112159246352456) (lf 87971467575444) (lf 87971467575444)) (node (lf 8120705079) (lf 7527109350565335220276) (lf 8120705079) (lf 8120705079)) (node (lf 136904298930391) (lf 1080980466318393428) (lf 136904298930391) (lf 136904298930391)) (node (lf 1720444884563509310) (lf 6051252714582900473878) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13221666949) (lf 3408201) (lf 7969876233336327274528) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 7527082315773431414812) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 8486367065097252634678) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 6051225685288554807304) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433735) (lf 774704907143184412) (lf 972874282441359408) (lf 1433735)) (node (lf 10994520702000933650442) (lf 7896017203845363302440) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1062963875027697804) (lf 9372062984415078187066) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136904835915945) (lf 8560181037701221892104) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 118209782210711) (lf 1116991672695062580) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607913) (lf 8855473075661373751336) (lf 132504104607913) (lf 132504104607913)) (node (lf 9002984002601856041108) (lf 1026938369496236104) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792662138928) (lf 7674755338759085572108) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805829783) (lf 954875280517398604) (lf 10805829783) (lf 10805829783)) (node (lf 12550815914) (lf 1008905279020531764) (lf 12550815914) (lf 12550815914)) (node (lf 696397) (lf 9150621006130030886998) (lf 696397) (lf 696397)) (node (lf 3195149) (lf 7453232285785140805654) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79174032212100) (lf 3318163) (lf 7969759141945038684196) (lf 79174032212100)) (node (lf 6715398561535624495238) (lf 9150404801462079504412) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575865442438) (lf 8265060179407863906358) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 108203214782563847118798886) (lf 8560009900915381501960) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436219409) (lf 1116978478823964700) (lf 972891874627551294) (lf 5436219409)) (node (lf 97318390243469) (lf 8412535045109425029160) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 7896161332227578953792) (lf 14966989007) (lf 14966989007)) (node (lf 16040878283) (lf 6272559594774731063308) (lf 16040878283) (lf 16040878283))) (node (node (lf 270357) (lf 1008906381418037302) (lf 270357) (lf 270357)) (node (lf 12148170899) (lf 8412535047308448284716) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631495) (lf 1080990361923141704) (lf 122609976631495) (lf 122609976631495)) (node (lf 1666396739890462770) (lf 7305604288900155785236) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 123708011454621) (lf 1117009264881107028) (lf 123708011454621) (lf 123708011454621)) (node (lf 96114251527134608588390430) (lf 954862083089530932) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025162959) (lf 9150621013826612281444) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195163) (lf 909809593067487254) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 1071939182068744214) (lf 155653)) (node (lf 1008911880453079184) (lf 1080981567373705302) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35738356162593) (lf 9150539922645040398388) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699579599) (lf 1103463281961631756) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1138699) (lf 3424613) (lf 7969786163542802956324) (lf 1138699)) (node (lf 1384489) (lf 7527136358968959959068) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 954863182601158710) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777095) (lf 738665109840494600) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10805715081) (lf 819747500486737960) (lf 7969885260326791331908) (lf 10805715081)) (node (lf 1062946280693907620) (lf 7084387486198430908456) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972615) (lf 8855392024062220468288) (lf 14966972615) (lf 14966972615)) (node (lf 130857723052202) (lf 7453151215494289850380) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5972959241) (lf 1080963975187660854) (lf 5972959241) (lf 5972959241)) (node (lf 12550824083) (lf 864785692495446060) (lf 12550824083) (lf 12550824083)) (node (lf 999917878962176150) (lf 954875277229064268) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1859763) (lf 7305631310497920057364) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335431) (lf 3178801) (lf 6272613645666841002010) (lf 1335431)) (node (lf 1351717) (lf 1080989263955099748) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 8855446060660679245876) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 5534689829625983565832) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 95118293082253) (lf 3375473) (lf 7674728331454972461094) (lf 95118293082253)) (node (lf 57727112224777) (lf 8855355975473992138780) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 8412724203990356328502) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273498665) (lf 7453250292487068925960) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14161207443) (lf 1080956277062172679) (lf 8560289168072744091736) (lf 14161207443)) (node (lf 11879702695) (lf 1026913080728682536) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 8855446067257749012544) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438291535) (lf 6272586616372495335436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 837756402512576650) (lf 963875882433953856) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12282380454) (lf 819754093060210740) (lf 12282380454) (lf 12282380454)) (node (lf 66526963769429) (lf 8855446073854818779212) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121032793) (lf 8191237155624174780436) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 8560262112390119358490) (lf 4630618117)) (node (lf 125905692598437) (lf 8264898035527627112476) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377182403) (lf 8486340043499488362550) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859779) (lf 6124994647185017716744) (lf 1859779) (lf 1859779))) (node (node (lf 647215) (lf 3219847) (lf 7453367404769078444074) (lf 647215)) (node (lf 1044931881915957412) (lf 9371954881531346681884) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 42336231399437) (lf 8486367067296275890234) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500509225) (lf 972852292208803848) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117110136283269) (lf 98965375221812) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030849709) (lf 9150548923247225389096) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 1117004865827602504) (lf 14295916691) (lf 14295916691)) (node (lf 17114718415) (lf 765688906628022284) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214846491) (lf 117657073008712) (lf 2214846491) (lf 2214846491)) (node (lf 8120705077) (lf 864790090541957172) (lf 8120705077) (lf 8120705077)) (node (lf 136354476007638) (lf 8855446078252865290324) (lf 136354476007638) (lf 136354476007638)) (node (lf 3195139) (lf 7453205264187376533526) (lf 3195139) (lf 3195139)))) (node (node (node (lf 581639) (lf 3244363) (lf 8781541979780278698016) (lf 581639)) (node (lf 88858040197222780681601030) (lf 8486313007608072929308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 954863182198407222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 7674539163777948139528) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7600842271574581133446) (lf 85770967253020) (lf 891820483057057854) (lf 7600842271574581133446)) (node (lf 6862972516324592599178) (lf 8855247895680004816936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 1008911876090298432) (lf 5436465223) (lf 5436465223)) (node (lf 1117024664621465828) (lf 7969930263337716285448) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7896026205551422750854) (lf 864791193341919286) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855234388183685070992) (lf 7084360466799689891884) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106488855) (lf 125351037190216) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507191877809) (lf 675621312126959636) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1318945) (lf 1035940071326973963) (lf 1318945) (lf 1318945)) (node (lf 69823350956091) (lf 1144013269854912564) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 1117018059967332442) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 6494019608349008805910) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286731) (lf 3211559) (lf 7969876227838769135638) (lf 286731)) (node (lf 2885984291) (lf 125353654517850) (lf 2885984291) (lf 2885984291)) (node (lf 1581232) (lf 8412679166894570913844) (lf 1581232) (lf 1581232)) (node (lf 1144037465621446814) (lf 1103509466550960216) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 614411) (lf 3424615) (lf 7674755351953225105444) (lf 614411)) (node (lf 57727112241189) (lf 8265006121918684200988) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 8855392018564662329398) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143526567) (lf 8560027915313891016712) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14027071633) (lf 92363808899083) (lf 8191327254005001420868) (lf 14027071633)) (node (lf 1433647) (lf 7822284270745919422504) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 8265105220901695832128) (lf 1712209) (lf 1712209)) (node (lf 1941733) (lf 8559955859918876213260) (lf 1941733) (lf 1941733))) (node (node (lf 32437539397651) (lf 1144014370239397942) (lf 32437539397651) (lf 32437539397651)) (node (lf 1387137825643986964) (lf 954857684640268332) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 8855392030659290234956) (lf 1777753) (lf 1777753)) (node (lf 2007269) (lf 738671706910261268) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597579) (lf 3326257) (lf 7453205266386399789082) (lf 1597579)) (node (lf 55528894341157) (lf 1080990363466727526) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 8855464075059188760628) (lf 15235375299) (lf 15235375299)) (node (lf 123709957996704) (lf 6124985639985762959368) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 112710479093893) (lf 3482023) (lf 7969903258232626429990) (lf 112710479093893)) (node (lf 7046766601) (lf 8412670146501176623132) (lf 7046766601) (lf 7046766601)) (node (lf 99135754527527676485861384) (lf 9371954895824997842998) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500755017) (lf 792708305369038856) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1220629) (lf 1116985075625295912) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 1144006672785145896) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353681) (lf 9150611986836148224064) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503584176538181550126) (lf 7453178237092054122508) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 15944730714125) (lf 1035933476472012864) (lf 15944730714125) (lf 15944730714125)) (node (lf 100617260679318) (lf 819754094268170292) (lf 100617260679318) (lf 100617260679318)) (node (lf 8120901717) (lf 9150666036628746534988) (lf 8120901717) (lf 8120901717)) (node (lf 16712106200) (lf 8560226080294565445652) (lf 16712106200) (lf 16712106200)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 7453250305681208459296) (lf 10000343173)) (node (lf 99517413499013) (lf 774704902646890524) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 864791188845625398) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339076) (lf 7305586267904576503816) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1302673) (lf 3408255) (lf 7674755355251759988778) (lf 1302673)) (node (lf 1044931881915941000) (lf 7822194198753371848744) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912724082829) (lf 1144016568389795898) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751456828358694338600) (lf 7453367386077380771848) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 954862087049461892) (lf 963869285632622644) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106114751766697) (lf 8412724196293774934056) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 1008922871206674504) (lf 1744981) (lf 1744981)) (node (lf 9372026984762097385646) (lf 792710504392294412) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2080595991) (lf 123154631229512) (lf 2080595991) (lf 2080595991)) (node (lf 532521) (lf 8855301945472603127860) (lf 532521) (lf 532521)) (node (lf 794715) (lf 9150611997831264501844) (lf 794715) (lf 794715)) (node (lf 3318163) (lf 8560009908611962896406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 3244369) (lf 8560262115688654241824) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 7527091322972686172188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118211393151171) (lf 1035927976699035702) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041038983332) (lf 720650711330979848) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3288473613) (lf 954848892238331932) (lf 909835981346619454) (lf 3288473613)) (node (lf 24741897609229) (lf 7084369471799921393704) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1116998268757803072) (lf 6375989323) (lf 6375989323)) (node (lf 1117024664621465768) (lf 8781623031379431981064) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 2214780937) (lf 918834388602028086) (lf 2214780937) (lf 2214780937)) (node (lf 1466419) (lf 9371756731943835041836) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 139646433181768) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132506789224625) (lf 7674521155976508391444) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6510092321) (lf 116557561413716) (lf 6510092321) (lf 6510092321)) (node (lf 34638576148511) (lf 8265060178308352278580) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825498701903) (lf 1144046255204073562) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326223) (lf 792716001950433302) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 7674755344256643710998) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 139646433181703) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 1008905279020679220) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 6051162634893771505672) (lf 1843297) (lf 1843297))) (node (node (lf 1663115) (lf 3309929) (lf 8560081975002093977638) (lf 1663115)) (node (lf 2751782921) (lf 85767947354140) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874309) (lf 8265105215404137693238) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071984270166999206) (lf 7305658325498614562824) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1812111379) (lf 954855489308098600) (lf 8560226107782356140102) (lf 1812111379)) (node (lf 7449485359) (lf 8412580081105698816040) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 1008911876090445888) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177933) (lf 6051207673089068548108) (lf 16175177933) (lf 16175177933))) (node (node (lf 85232590957989897477251082) (lf 1116994971498381370) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1098977826827436180) (lf 918828888023990316) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973401685) (lf 1008918473160212556) (lf 5973401685) (lf 5973401685)) (node (lf 8121147495) (lf 7969759133148945661972) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 7453250302382673575962) (lf 7158066364012550996100)) (node (lf 95119098552483) (lf 1117024658312331376) (lf 95119098552483) (lf 95119098552483)) (node (lf 46734412161093) (lf 9371981916323250487348) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 7305577260705321746440) (lf 6913040483) (lf 6913040483))) (node (node (lf 7526974222789667537028) (lf 3506547) (lf 8560226090190170095654) (lf 7526974222789667537028)) (node (lf 97318121824393) (lf 1008892084881145884) (lf 97318121824393) (lf 97318121824393)) (node (lf 12175256455500754599946) (lf 9150666024534118629430) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129454227529) (lf 7674638242969750470664) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5704687637) (lf 94567328858156) (lf 5704687637) (lf 5704687637)) (node (lf 62126769446957) (lf 8412634124301227360296) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898670224) (lf 9150666030031676768320) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194287) (lf 7231844329804901122060) (lf 16175194287) (lf 16175194287))) (node (node (lf 86322065875085) (lf 1116998269764829248) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120623157) (lf 8855256909476329340980) (lf 8120623157) (lf 8120623157)) (node (lf 8120901705) (lf 1008922871206723668) (lf 8120901705) (lf 8120901705)) (node (lf 69826438225983) (lf 7453178242589612261398) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 972865486348337184) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 6715425576528734748700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276495052932) (lf 864791190053584950) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1603338648727093284) (lf 8559964864919107715080) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1433739) (lf 9060286475) (lf 8781559999676346351658) (lf 1433739)) (node (lf 90067113590792198824411146) (lf 7084360464600666636328) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 1116994970223067194) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108608659625) (lf 7453376393276635529224) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5838921751) (lf 1026919680415924276) (lf 5838921751) (lf 5838921751)) (node (lf 132504104607917) (lf 8486529186987256873000) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307415701) (lf 1144030862041055304) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856716849) (lf 8560081960708442816524) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6375596055) (lf 131950724382792) (lf 6375596055) (lf 6375596055)) (node (lf 1531963) (lf 954862082686779444) (lf 1531963) (lf 1531963)) (node (lf 794709) (lf 1117010363385856086) (lf 794709) (lf 794709)) (node (lf 3227913) (lf 6494001593950499291158) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760605864921497911300) (lf 3359063) (lf 8560036937906308562980) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 8264961085922410414108) (lf 127005338443943) (lf 127005338443943)) (node (lf 963883583311200390) (lf 7822338321638029361206) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731273252903) (lf 7674566185375712411656) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957257) (lf 1026906486276390940) (lf 936859778536783934) (lf 5435957257)) (node (lf 130304007577771) (lf 7896026211044618059816) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 918839883140268096) (lf 7449862223) (lf 7449862223)) (node (lf 16040960171) (lf 5903624713299868942348) (lf 16040960171) (lf 16040960171))) (node (node (lf 5972877321) (lf 963870384875814966) (lf 5972877321) (lf 5972877321)) (node (lf 12282405043) (lf 7822239236948668891180) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 1080989262411497544) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367650955440) (lf 6272586620770541846548) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 123708011454623) (lf 1035944469373550603) (lf 123708011454623) (lf 123708011454623)) (node (lf 96111964126363120197550110) (lf 9150503893848021368884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364418591) (lf 9150666047623862812768) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293463) (lf 8781442895090918227990) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 8560226081394077073430) (lf 1335429)) (node (lf 15235080355) (lf 1117015861950873696) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 1116991671688183860) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 630578718783406088) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 42334217805837) (lf 3260783) (lf 972868784883220518) (lf 42334217805837)) (node (lf 26940786647049) (lf 7896125283639350624284) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 1008906378532306998) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 6494019600652427411464) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 1008898684568207400) (lf 8560289160376162697290) (lf 12013707411)) (node (lf 4228243495) (lf 9371810772940340330536) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 1116998268757950528) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906480301) (lf 7453160222693544607756) (lf 15906480301) (lf 15906480301))) (node (node (lf 102814874558611) (lf 918839886160166976) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309015) (lf 9150539918246993887276) (lf 4228309015) (lf 4228309015)) (node (lf 66526426882121) (lf 1117004865827717196) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800663) (lf 1044916484390240276) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 2483101701) (lf 3277119) (lf 7453376403172240179226) (lf 2483101701)) (node (lf 125905692565667) (lf 7084306414808068325404) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 837769591081353270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 8559955857719852957704) (lf 15369789603) (lf 15369789603))) (node (node (lf 385041) (lf 3424633) (lf 7969786166841337839658) (lf 385041)) (node (lf 128104984289445) (lf 8412724189696705167388) (lf 128104984289445) (lf 128104984289445)) (node (lf 927853687049044106) (lf 7896071256936496496698) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 57731139051561) (lf 882780298319216648) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117110136283283) (lf 819754097556504628) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494649641645491191824) (lf 8412670153098246389800) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107603027) (lf 112156226453576) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735727) (lf 7453223273088327909388) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87971467575436) (lf 112159514787912) (lf 87971467575436) (lf 87971467575436)) (node (lf 450601) (lf 864790089333997620) (lf 450601) (lf 450601)) (node (lf 136904298930389) (lf 1117009263874228308) (lf 136904298930389) (lf 136904298930389)) (node (lf 17114710238) (lf 6272613643467817746454) (lf 17114710238) (lf 17114710238)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 8191237162221244547104) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 7822230220953321111580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56629748359235) (lf 8855301946572114755638) (lf 56629748359235) (lf 56629748359235)) (node (lf 130307766132933) (lf 693629113566707720) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1695879) (lf 810733703893778460) (lf 1044931877553029168) (lf 1695879)) (node (lf 11745468587) (lf 810740297943646248) (lf 11745468587) (lf 11745468587)) (node (lf 1062962225558880396) (lf 918839882200711232) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905372803301) (lf 7674755336560062316552) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 819742003734659206) (lf 1116991672963498036) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 132503030800529) (lf 9150620980841263448104) (lf 132503030800529) (lf 132503030800529)) (node (lf 1098995421161226388) (lf 1080981565829988424) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1657386792259289136) (lf 7969903243938975268876) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14966595743) (lf 963882479772155980) (lf 14966595743) (lf 14966595743)) (node (lf 12550815898) (lf 1026919677798449204) (lf 12550815898) (lf 12550815898)) (node (lf 696349) (lf 9371981935014948159574) (lf 696349) (lf 696349)) (node (lf 3244301) (lf 7674593214670058078230) (lf 3244301) (lf 3244301)))) (node (node (node (lf 756683911430455428) (lf 3490145) (lf 8560054952304818077732) (lf 756683911430455428)) (node (lf 8486285992611741450374) (lf 9371765730346996776988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 8412634131997808754742) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214755541699262988326) (lf 8781370829800298774536) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9731940489) (lf 1144000076588236828) (lf 1044949469739221054) (lf 9731940489)) (node (lf 130304007577765) (lf 8486322021404397453352) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730831) (lf 954868680159297600) (lf 16040730831) (lf 16040730831)) (node (lf 16040878251) (lf 6493920523659648335884) (lf 16040878251) (lf 16040878251))) (node (node (lf 172041) (lf 1026920779659116598) (lf 172041) (lf 172041)) (node (lf 12550856883) (lf 9371765739143089799212) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631447) (lf 1117019159478976584) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007267) (lf 7453178241490100633620) (lf 2007267) (lf 2007267))) (node (node (lf 123708011454609) (lf 117657073041494) (lf 123708011454609) (lf 123708011454609)) (node (lf 96114251522628260181950494) (lf 8265096207105371308084) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862871) (lf 9150666049822886068324) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244315) (lf 936831191234363414) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 7305793441184017317910) (lf 286725)) (node (lf 1008911880453062800) (lf 1117010364392734806) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4362477601) (lf 9371900851529957670964) (lf 4362477601) (lf 4362477601)) (node (lf 140202699579551) (lf 1103492970520854566) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 106507) (lf 3457381) (lf 8560081973902582349860) (lf 106507)) (node (lf 26940786663461) (lf 7822284264148849655836) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852103) (lf 8265096208204882935862) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407277777063) (lf 7231862342004387381256) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879456905) (lf 864783496492089384) (lf 8560181070686570725444) (lf 11879456905)) (node (lf 1062946280693907596) (lf 9371783751342576058408) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 9150539929242110165056) (lf 16040714439) (lf 16040714439)) (node (lf 129757540335786) (lf 7674512144379207122956) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 729121) (lf 1080963975456096310) (lf 729121) (lf 729121)) (node (lf 6863008549520194945170) (lf 8265006130714777223212) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 972895731106496662) (lf 8265096220299510841420) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1728691) (lf 7453205263087864905748) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597575) (lf 3211569) (lf 720660606935629850) (lf 1597575)) (node (lf 29140078370853) (lf 1080989264223535204) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161600707) (lf 9150593965840568942644) (lf 14161600707) (lf 14161600707)) (node (lf 123709622460577) (lf 5682263782215928414216) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112710479126669) (lf 3408241) (lf 7453376409769309945894) (lf 112710479126669)) (node (lf 3288670217) (lf 9150503880653881835548) (lf 3288670217) (lf 3288670217)) (node (lf 99135754527527676485877828) (lf 8486511180285328752694) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642343) (lf 7674611221371986198536) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013756563) (lf 1080956278606266408) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 1035920280117641256) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353741) (lf 9150593972437638709312) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503521126143398363182) (lf 693631312589963276) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1286173) (lf 1008911876090232839) (lf 1286173) (lf 1286173)) (node (lf 12282380438) (lf 7527091336166825705524) (lf 12282380438) (lf 12282380438)) (node (lf 6510288981) (lf 9150593979034708475980) (lf 6510288981) (lf 6510288981)) (node (lf 1693419988264484952) (lf 7674737328758622568468) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 6125057710773940551712) (lf 2483200005)) (node (lf 99517145063557) (lf 8412471988117571960860) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377247941) (lf 8855274924974350483510) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859747) (lf 6493929528659879837704) (lf 1859747) (lf 1859747))) (node (node (lf 81605370723245044590002182) (lf 3416479) (lf 7674728333653995716650) (lf 81605370723245044590002182)) (node (lf 8560081976655523119240) (lf 9150611967044938924060) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535388872717) (lf 9150449853951027707962) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487820872) (lf 999873890375680008) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 810733704834072708) (lf 918833289358835764) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106114751783081) (lf 1008898681950912552) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134467) (lf 1144026463994478664) (lf 14430134467) (lf 14430134467)) (node (lf 17114718383) (lf 7453250294686092181516) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214846487) (lf 9328869448) (lf 2214846487) (lf 2214846487)) (node (lf 434217) (lf 8265006135112823734324) (lf 434217) (lf 434217)) (node (lf 136354476007636) (lf 9150593983432754987092) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227907) (lf 7674566193072293806102) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122439) (lf 3342667) (lf 7674755349754201849888) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 9150395794262824747036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 100061598515254) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 8559982879317617229832) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1187857) (lf 85771235688476) (lf 936856480001851454) (lf 1187857)) (node (lf 1417261) (lf 9150395800859894513704) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 1026926274868215872) (lf 6376005711) (lf 6376005711)) (node (lf 9150666052579048063144) (lf 8560226073697495678984) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2214780949) (lf 100064618414134) (lf 2214780949) (lf 2214780949)) (node (lf 8855301943827497320592) (lf 810742495758942252) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641372183) (lf 126450683035720) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057856721) (lf 7231799298206673846292) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 4362346525) (lf 1080976068271767559) (lf 4362346525) (lf 4362346525)) (node (lf 35738356211743) (lf 7822338320538517733428) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690001999) (lf 1117019159478976602) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 7453250300183650320406) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 8560172038198548529174) (lf 548875)) (node (lf 2886000675) (lf 126450683035659) (lf 2886000675) (lf 2886000675)) (node (lf 1581216) (lf 8486466143189543338036) (lf 1581216) (lf 1581216)) (node (lf 1144037465621381278) (lf 5460866824533992112136) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 1155211) (lf 3457383) (lf 7453250308979743342630) (lf 1155211)) (node (lf 3288670247) (lf 9150449837458353291292) (lf 3288670247) (lf 3288670247)) (node (lf 48933166964745) (lf 9150539923744552026166) (lf 48933166964745) (lf 48933166964745)) (node (lf 127008828350631) (lf 6494001586253917896712) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14027202705) (lf 92368305455144) (lf 8560262135479863541828) (lf 14027202705)) (node (lf 3288719403) (lf 7896071247040891846696) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434573) (lf 8486466149786613104704) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941709) (lf 8781316788803793485836) (lf 1941709) (lf 1941709))) (node (node (lf 50031738724379) (lf 918836587893719098) (lf 50031738724379) (lf 50031738724379)) (node (lf 99517816152213) (lf 94564040376364) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 9150539935839179931724) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007253) (lf 7453223277486374420500) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1335443) (lf 3391797) (lf 7453223280784909303834) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1117019160485757030) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 9150611980239078457396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976446263456) (lf 6493920521460625080328) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 112711552835717) (lf 3506545) (lf 8191264187117543702566) (lf 112711552835717)) (node (lf 97318121824421) (lf 8855392004271011168284) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 8855464076158700388406) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 7231916385199915925512) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1946329107) (lf 1116985075893731368) (lf 1946329107) (lf 1946329107)) (node (lf 1450033) (lf 7822338313941447966760) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670284) (lf 9371972915721065496640) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194343) (lf 8559982881516640485388) (lf 16175194343) (lf 16175194343))) (node (node (lf 1946378253) (lf 1080969471201902599) (lf 1946378253) (lf 1946378253)) (node (lf 4362526773) (lf 8264961099116549947444) (lf 4362526773) (lf 4362526773)) (node (lf 66526963769417) (lf 963886874530332756) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905574121688) (lf 5903651740395191353366) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 7453277327278972731424) (lf 11074084997)) (node (lf 125906229502117) (lf 7527046286976412385308) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964839618) (lf 7527136373262611120182) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1603338648727339044) (lf 7674521149379438624776) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1433745) (lf 3441023) (lf 7969903260431649685546) (lf 1433745)) (node (lf 1400875) (lf 774711500924616744) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 918836584605384762) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205487591464) (lf 7674728314962298044424) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 954862087519248516) (lf 98962086723595) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 97318390276241) (lf 8486511172588747358248) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544182333624451366932) (lf 1035944469373550664) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1974385) (lf 7453277316283856453644) (lf 1974385) (lf 1974385))) (node (node (lf 4228112411) (lf 125353654517832) (lf 4228112411) (lf 4228112411)) (node (lf 991297) (lf 9150449850652492824628) (lf 991297) (lf 991297)) (node (lf 745557) (lf 9150621005030519259220) (lf 745557) (lf 745557)) (node (lf 3350935) (lf 6272631657866327261206) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3293521) (lf 6494001601647080685604) (lf 1122313)) (node (lf 100616656707747) (lf 7822239228152575868956) (lf 100616656707747) (lf 100616656707747)) (node (lf 127007486173379) (lf 1080963973643829302) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892455) (lf 7231844327605877866504) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 963856091493089308) (lf 936857579513495614) (lf 5435957261)) (node (lf 26941055082509) (lf 819747495990444072) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 1144019866924679232) (lf 7449731147) (lf 7449731147)) (node (lf 1117024664621449384) (lf 8560289124092278980616) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 270359) (lf 918834388870463542) (lf 270359) (lf 270359)) (node (lf 3691421747) (lf 6863008545114027376684) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 1117015860944044104) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1085498367919587536) (lf 7969669061156398088212) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 87046201075363972919820304) (lf 1008922873824018516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823216705591) (lf 8412634130898297126964) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909938767) (lf 1144050653250650202) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227925) (lf 7453277321781414592534) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 8191264178321450680342) (lf 1106053)) (node (lf 15235063971) (lf 139647305891930) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 1026919677798596660) (lf 4765294659) (lf 4765294659)) (node (lf 6510338129) (lf 6124949611188743929864) (lf 6510338129) (lf 6510338129))) (node (node (lf 1155085) (lf 3342697) (lf 891803990382592038) (lf 1155085)) (node (lf 7046766631) (lf 1008892084880998428) (lf 7046766631) (lf 7046766631)) (node (lf 44535120437257) (lf 8412679167994082541622) (lf 44535120437257) (lf 44535120437257)) (node (lf 1044962122311188646) (lf 7453232278088559411208) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1812127763) (lf 963862688294420520) (lf 8560262136579375169606) (lf 1812127763)) (node (lf 3154468903) (lf 8486367057400671240232) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418185) (lf 1026926274868363328) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177901) (lf 6272568601973985820684) (lf 16175177901) (lf 16175177901))) (node (node (lf 85232590957989897410068490) (lf 105562176553024) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 134152566636692) (lf 8265060173910305767468) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332287348809) (lf 1026932871938129996) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 7453277320681902964756) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1089541) (lf 3162431) (lf 792718200973688858) (lf 1089541)) (node (lf 99517145063587) (lf 1144050654123114616) (lf 99517145063587) (lf 99517145063587)) (node (lf 55530505183301) (lf 9150666023434607001652) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 7453151213295266594824) (lf 15504023779) (lf 15504023779))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 8560262118987189125158) (lf 7527046280383705464964)) (node (lf 128104984289447) (lf 1026906483659063324) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893214411) (lf 9372062982216054931510) (lf 13893214411) (lf 13893214411)) (node (lf 62129454227497) (lf 8191147077034557440008) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 83418980840616371454885892) (lf 1026915282369413164) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 91880723694654925561987088) (lf 8855355982071061905448) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080987069898653840) (lf 9372062987713613070400) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 140203907735783) (lf 7305631306099873546252) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88521223348365) (lf 1116998270033264704) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362526761) (lf 9150404814656219037748) (lf 4362526761) (lf 4362526761)) (node (lf 123709622509781) (lf 1026937269984641108) (lf 123709622509781) (lf 123709622509781)) (node (lf 1720444884563640414) (lf 7674539171474529533974) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 1044923081460006944) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 7084360458003596869660) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172895966150788) (lf 8265006136212335362102) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474425541) (lf 8781325793804024987656) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1695883) (lf 9328869383) (lf 891809487940730928) (lf 1695883)) (node (lf 10994466657705893576714) (lf 810740296735686696) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1062963875027697860) (lf 9371972912422530613306) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136905372803303) (lf 7674737322161552801800) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 84023517546408279781031942) (lf 1035926879402246196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030833297) (lf 8855464068462118993960) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109380) (lf 117653784674376) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 62129454063665) (lf 909804095509348364) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6375858207) (lf 136348502523976) (lf 6375858207) (lf 6375858207)) (node (lf 34638576050203) (lf 963869282075738164) (lf 34638576050203) (lf 34638576050203)) (node (lf 794701) (lf 1144031961552732246) (lf 794701) (lf 794701)) (node (lf 3293449) (lf 7231871356900223533078) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92918464454789) (lf 3490135) (lf 765702100767555620) (lf 92918464454789)) (node (lf 127005875314855) (lf 8412535038512355262492) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035941177349128326) (lf 7896125297933001785398) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808136231) (lf 7969714090555602108424) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604689) (lf 1035913685531148316) (lf 972888576092618814) (lf 3288604689)) (node (lf 95119232770189) (lf 819747497198403624) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 8265060184905422045248) (lf 14027448523) (lf 14027448523)) (node (lf 15906660523) (lf 6051198665889813790732) (lf 15906660523) (lf 15906660523))) (node (node (lf 729111) (lf 100064886997046) (lf 729111) (lf 729111)) (node (lf 12550840499) (lf 7896026213243641315372) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 1117018059967332424) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085497268139327664) (lf 693635710636474388) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 106113677893777) (lf 1080980467862077524) (lf 106113677893777) (lf 106113677893777)) (node (lf 96114251527134608856891438) (lf 9371864822732938641460) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 105785658228184424664121374) (lf 9372063005305799114848) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326231) (lf 882787994900611094) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 8560262110191096102934) (lf 1597573)) (node (lf 12013887651) (lf 1117015862219309152) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 1144013269855060020) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738332016672) (lf 7231754255613330292744) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 999890383050096678) (lf 80999653353768227677749252)) (node (lf 57727649128485) (lf 918820091930968092) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333810761) (lf 1035927976699183158) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454243941) (lf 765686707604766728) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161191059) (lf 1008898684836642856) (lf 8781650089261079969866) (lf 14161191059)) (node (lf 7449468967) (lf 918826688061177896) (lf 7449468967) (lf 7449468967)) (node (lf 101553901283135817486237712) (lf 1144019866924826688) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1957999) (lf 7674521151578461880332) (lf 1957999) (lf 1957999))) (node (node (lf 6862900449933387776138) (lf 954868679756480519) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3691307031) (lf 9150548925446248644652) (lf 3691307031) (lf 3691307031)) (node (lf 5973401673) (lf 1144026463994593356) (lf 5973401673) (lf 5973401673)) (node (lf 8523800631) (lf 7305793440084505690132) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630585349) (lf 3309887) (lf 7674755346455666966554) (lf 4630585349)) (node (lf 125906229436579) (lf 7527028272577902870556) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 7822257256844736544822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 5682272789415183171592) (lf 1892579) (lf 1892579))) (node (node (lf 647185) (lf 3449251) (lf 8560081977201117233194) (lf 647185)) (node (lf 128104447385737) (lf 8486511165991677591580) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 864793389076840506) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 891787497708175368) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 99516339626117) (lf 864790093561856052) (lf 99516339626117) (lf 99516339626117)) (node (lf 91882494649641645491159056) (lf 8855392010868080934952) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6107619411) (lf 1008918473160097864) (lf 6107619411) (lf 6107619411)) (node (lf 17114718439) (lf 7969732107153134878732) (lf 17114718439) (lf 17114718439))) (node (node (lf 86321998758028) (lf 116557292929096) (lf 86321998758028) (lf 86321998758028)) (node (lf 8120623145) (lf 7527136372163099492404) (lf 8120623145) (lf 8120623145)) (node (lf 1117015867454570708) (lf 1144030862041104468) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2089198) (lf 720658407912374294) (lf 2089198) (lf 2089198)))) (node (node (node (lf 73735) (lf 3490121) (lf 8781532972581023940640) (lf 73735)) (node (lf 8412526040113757855876) (lf 810733700873879580) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687899719) (lf 9150449851752004452406) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132901) (lf 7231817306008113594376) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1433759) (lf 810733704162213916) (lf 7674728336952530599984) (lf 1433759)) (node (lf 12550774955) (lf 8264952085320225423400) (lf 12550774955) (lf 12550774955)) (node (lf 1062963875027648652) (lf 954868679756546112) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132506789388457) (lf 7969903241739952013320) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 963857191810515078) (lf 864791188308672519) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132504104607889) (lf 9150666016837537234984) (lf 132504104607889) (lf 132504104607889)) (node (lf 1098997070629994644) (lf 1117010363385823304) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 132507192107241) (lf 8560262104693537964044) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671579287) (lf 112159514902604) (lf 10671579287) (lf 10671579287)) (node (lf 12550750362) (lf 1035926877187407924) (lf 12550750362) (lf 12550750362)) (node (lf 630813) (lf 9372062999808240975958) (lf 630813) (lf 630813)) (node (lf 3293453) (lf 7969741119849947774998) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92368171745412) (lf 3514795) (lf 792723698531827748) (lf 92368171745412)) (node (lf 8486322021408760414342) (lf 7527109337371195686940) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 8855355989767643299894) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777123) (lf 6125057697579801018376) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10805715085) (lf 810740300963545128) (lf 1044953867785797694) (lf 10805715085)) (node (lf 130304007577741) (lf 8855256902879259574312) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 8265096213702441074752) (lf 13893198023) (lf 13893198023)) (node (lf 16040681643) (lf 666609714825691148) (lf 16040681643) (lf 16040681643))) (node (node (lf 5972860937) (lf 1026920779927552054) (lf 5972860937) (lf 5972860937)) (node (lf 12282388643) (lf 7084387488397454164012) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 1117024657037197384) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007251) (lf 6272613642368306118676) (lf 2007251) (lf 2007251))) (node (node (lf 864779649745649808) (lf 1008923973335646294) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1581121) (lf 8412670159695316156468) (lf 1581121) (lf 1581121)) (node (lf 123710025162911) (lf 9150666050922397696102) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277083) (lf 972859988790198294) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 548869) (lf 3309861) (lf 7453367393773962166294) (lf 548869)) (node (lf 1335331) (lf 1144031962425442390) (lf 1335331) (lf 1335331)) (node (lf 1441187619047604256) (lf 963869282344288308) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1144037465621446862) (lf 1103492970789290026) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 221195) (lf 3506533) (lf 909817289648881700) (lf 221195)) (node (lf 2751782949) (lf 7896071240443822080028) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874311) (lf 8412670160794827784246) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608413863) (lf 7305649318299359805448) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940553) (lf 864783496760524840) (lf 7969930296323065118788) (lf 14026940553)) (node (lf 1062944631225090188) (lf 864783492264230952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 9371900858127027437632) (lf 16040845519) (lf 16040845519)) (node (lf 130857051963562) (lf 7969660049559096819724) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 729097) (lf 1116992772206690358) (lf 729097) (lf 729097)) (node (lf 1482805) (lf 9150449846254446313516) (lf 1482805) (lf 1482805)) (node (lf 999917878962077846) (lf 8412670172889455689804) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 134155586912434) (lf 6272631656766815633428) (lf 134155586912434) (lf 134155586912434)))) (node (node (node (lf 1204363) (lf 3244337) (lf 7231844337501482516506) (lf 1204363)) (node (lf 55528357437477) (lf 1117018060974129252) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235342531) (lf 9371954894725486215220) (lf 15235342531) (lf 15235342531)) (node (lf 123709958062288) (lf 5903624711100845686792) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 112711552868493) (lf 3441009) (lf 7674737338654227218470) (lf 112711552868493)) (node (lf 7046832169) (lf 9371864809538799108124) (lf 7046832169) (lf 7046832169)) (node (lf 99135754527523827993837576) (lf 8855446061760190873654) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129454243913) (lf 8560054936911655288840) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161240211) (lf 1080956277062172683) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 1080956277062434856) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 9371954901322555981888) (lf 123709085556881) (lf 123709085556881)) (node (lf 13503584177088541343790) (lf 7231817308207136849932) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 18143888236565) (lf 1026926277217255488) (lf 18143888236565) (lf 18143888236565)) (node (lf 100617260679318) (lf 7822239241346715402292) (lf 100617260679318) (lf 100617260679318)) (node (lf 66526426865737) (lf 9371954907919625748556) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905574121688) (lf 7674755343157132083220) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 7453223284083444187168) (lf 4630814725)) (node (lf 125906229469349) (lf 9150341751067296202780) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747289221) (lf 9150422830154240180278) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 675614715057192968) (lf 1876069) (lf 1876069))) (node (node (lf 1187979) (lf 3359103) (lf 7453376411968333201450) (lf 1187979)) (node (lf 1044928033423917192) (lf 6715389554328785485864) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724082885) (lf 102260621770810) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751488355205487820840) (lf 1044909887320473608) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 954848892909928580) (lf 954862086109429812) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 132503030849705) (lf 1026913080728829992) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 963886874261880904) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452495) (lf 7969759128750899150860) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 4228128799) (lf 123154362794056) (lf 4228128799) (lf 4228128799)) (node (lf 8120606761) (lf 8412580087702768582708) (lf 8120606761) (lf 8120606761)) (node (lf 6376087627) (lf 9371954912317672259668) (lf 6376087627) (lf 6376087627)) (node (lf 3252619) (lf 7969714098252183502870) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1237127) (lf 3178833) (lf 7969903254934091546656) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 7084369465202851627036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848774) (lf 1008906378532159542) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003056068993060733092) (lf 6051252706886319079432) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1140957193) (lf 918820095219302428) (lf 972885277557686334) (lf 1140957193)) (node (lf 26941055131685) (lf 9371756729744811786280) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 1035933474257174592) (lf 7449747535) (lf 7449747535)) (node (lf 1080992019110461608) (lf 8191327221019652587528) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1543675913) (lf 100060390408203) (lf 1543675913) (lf 1543675913)) (node (lf 8855301943827497287824) (lf 810742496966901804) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 103367511432038939215151174) (lf 131948912263240) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057856689) (lf 7305586274501646270484) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6509830173) (lf 1117004866834595916) (lf 6509830173) (lf 6509830173)) (node (lf 69823350956087) (lf 7896125296833490157620) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701911) (lf 1144040757645852762) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 7969759134248457289750) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 7674737329858134196246) (lf 286739)) (node (lf 11208532131) (lf 131950724382810) (lf 11208532131) (lf 11208532131)) (node (lf 12953452704) (lf 8855401024664405458996) (lf 12953452704) (lf 12953452704)) (node (lf 9371954918370892693662) (lf 5682227753418909384712) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1269899) (lf 3506535) (lf 7231916401692590342182) (lf 1269899)) (node (lf 26940786663433) (lf 918820090991411228) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259986953) (lf 9371900852629469298742) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143297191) (lf 747672309095251976) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1204243) (lf 918826692289069096) (lf 8781623064364780814404) (lf 1204243)) (node (lf 3288719399) (lf 864783493472190504) (lf 3288719399) (lf 3288719399)) (node (lf 62127843434569) (lf 8855401031261475225664) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941677) (lf 5682272791614206427148) (lf 1941677) (lf 1941677))) (node (node (lf 85231410240267290920763402) (lf 102263910252602) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 134152566751396) (lf 1008900880974020652) (lf 134152566751396) (lf 134152566751396)) (node (lf 48934106603593) (lf 9371900864724097204300) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007221) (lf 7453232284685629177876) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1597587) (lf 3473717) (lf 7453232287984164061210) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1117019160754192486) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 9371972909123995729972) (lf 1613893) (lf 1613893)) (node (lf 123709555343520) (lf 666607515802435592) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 112711552966797) (lf 3539313) (lf 8560199068592405823526) (lf 112711552966797)) (node (lf 92919941079177) (lf 9150539909450900865052) (lf 92919941079177) (lf 92919941079177)) (node (lf 99739700883462732043010058) (lf 9371972910223507357750) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273269289) (lf 7305703361494888349704) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 3557007381) (lf 819749699509993516) (lf 3557007381) (lf 3557007381)) (node (lf 35737416605737) (lf 918826689000734760) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322190992) (lf 8855473088855513284672) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114734831) (lf 6272613637970259607564) (lf 17114734831) (lf 17114734831))) (node (node (lf 18143888187405) (lf 1080969472745799744) (lf 18143888187405) (lf 18143888187405)) (node (lf 3691421737) (lf 8412535051706494795828) (lf 3691421737) (lf 3691421737)) (node (lf 6510288969) (lf 8265105231896812109908) (lf 6510288969) (lf 6510288969)) (node (lf 1999084) (lf 6051225692985136201750) (lf 1999084) (lf 1999084)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 7969786161343779700768) (lf 13221568645)) (node (lf 125905692565637) (lf 7822194192156302082076) (lf 125905692565637) (lf 125905692565637)) (node (lf 954875284410613892) (lf 7822284278442500816950) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134550210374361710628) (lf 7969669054559328321544) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1695889) (lf 3473791) (lf 8191264189316566958122) (lf 1695889)) (node (lf 32438747504683) (lf 8264916056523206393896) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306155323589) (lf 9371900854828492554298) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404901) (lf 7969876220142187741192) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1237015) (lf 98965375369268) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 8855446054063609479208) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311307530389) (lf 1080980466318344264) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856913489) (lf 7674638245168773726220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6375596059) (lf 126452897726536) (lf 6375596059) (lf 6375596059)) (node (lf 991273) (lf 9371810779537410097204) (lf 991273) (lf 991273)) (node (lf 745549) (lf 9150666041026793046100) (lf 745549) (lf 745549)) (node (lf 3482023) (lf 6493992586751244533782) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899086345) (lf 3342673) (lf 7453232293481722200100) (lf 4899086345)) (node (lf 127004935774371) (lf 7896026204447548293148) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023044291) (lf 1116992771199664182) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029942616135) (lf 7305631303900850290696) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731785) (lf 85771235835932) (lf 972886377069330494) (lf 2214731785)) (node (lf 1351106279510458404) (lf 7527091329569755938856) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 7822338327135587500096) (lf 6375989319) (lf 6375989319)) (node (lf 16040960227) (lf 5534689831825006821388) (lf 16040960227) (lf 16040960227))) (node (node (lf 5972959255) (lf 954863185621057590) (lf 5972959255) (lf 5972959255)) (node (lf 3959857203) (lf 7084369473998944649260) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 1144037459110920264) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919587504) (lf 6051225691885624573972) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 106113677910173) (lf 1008922874092453972) (lf 106113677910173) (lf 106113677910173)) (node (lf 69823216705583) (lf 8486421107193269551156) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 8855464099248444571744) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 7674638250666331865110) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 7969930271034297679894) (lf 1138821)) (node (lf 11476983971) (lf 1026943869403299936) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 1035926877187555380) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 6272523563778688778248) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 24740957921293) (lf 3162479) (lf 909818389160509478) (lf 24740957921293)) (node (lf 57727112241161) (lf 1116978477548503068) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745221) (lf 8855401025763917086774) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071984270166769830) (lf 7674593206973476683784) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 10134659219) (lf 963862688562855976) (lf 8560289158177139441734) (lf 10134659219)) (node (lf 4228243499) (lf 8855301938875533361192) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 1035933474257322048) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676941) (lf 6493929530858903093260) (lf 15906676941) (lf 15906676941))) (node (node (lf 87421711769747) (lf 105557948629003) (lf 87421711769747) (lf 87421711769747)) (node (lf 1499191) (lf 7896161321232462676012) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 1035940071327088716) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 7969786154746709934100) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 872488965) (lf 3211583) (lf 7453277323980437848090) (lf 872488965)) (node (lf 125905424130211) (lf 6641584557038233780252) (lf 125905424130211) (lf 125905424130211)) (node (lf 55531042054213) (lf 9372062981116543303732) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876195) (lf 7674512142180183867400) (lf 1876195) (lf 1876195))) (node (node (lf 7527046286980775231620) (lf 3375481) (lf 792726997066711082) (lf 7527046286980775231620)) (node (lf 128104447402121) (lf 1080949679992815644) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980291) (lf 864793387868880954) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738633) (lf 8560081958509419560968) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 99516339626131) (lf 1116987274916986924) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494649641645491191848) (lf 954855486019764264) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1728595) (lf 954875276826345544) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 7453205258689818394636) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 720662262378037388) (lf 1144019867797536832) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 532535) (lf 9371765743541136310324) (lf 532535) (lf 532535)) (node (lf 136903762043093) (lf 1035944469373599828) (lf 136903762043093) (lf 136903762043093)) (node (lf 1720444884563640382) (lf 8191048005539336503318) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 7453367399271520305184) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 810733699665920028) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276964839556) (lf 8412580088802280210486) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 128108474425509) (lf 5903651732698609958920) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1302663) (lf 756690508633669660) (lf 909823886718648368) (lf 1302663)) (node (lf 10994520702001000833034) (lf 7822230227550390878248) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 936861435992506508) (lf 9371981919621785370682) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506789404841) (lf 7969885227341442498568) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 118209782145171) (lf 1080962875944468532) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751733905) (lf 9150611973642008690728) (lf 106114751733905) (lf 106114751733905)) (node (lf 1098997070630109332) (lf 1008923970718318664) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1657386792662138960) (lf 1044912086343729164) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10805829787) (lf 136348770959432) (lf 10805829787) (lf 10805829787)) (node (lf 1414164371814629402) (lf 98962086887476) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794653) (lf 9150593984532266614870) (lf 794653) (lf 794653)) (node (lf 3326217) (lf 7305658333195195957270) (lf 3326217) (lf 3326217)))) (node (node (node (lf 756683911430455428) (lf 3277151) (lf 7453250307880231714852) (lf 756683911430455428)) (node (lf 127005875298467) (lf 8855256896282189807644) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575395639430) (lf 918834385582129206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108203214782563847118798918) (lf 8191075019440519381000) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436088337) (lf 1080949681804935196) (lf 999910174259494974) (lf 5436088337)) (node (lf 130303739125925) (lf 8264961092519480180776) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448519) (lf 9150503900445091135552) (lf 14027448519) (lf 14027448519)) (node (lf 15906463915) (lf 6124985642184786214924) (lf 15906463915) (lf 15906463915))) (node (node (lf 2214764553) (lf 1008906381149601846) (lf 2214764553) (lf 2214764553)) (node (lf 12148170915) (lf 8264961094718503436332) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 1144039658134208584) (lf 119311441649815) (lf 119311441649815)) (node (lf 811059) (lf 7231817312605183361044) (lf 811059) (lf 811059))) (node (node (lf 123705863938193) (lf 1080980468130512980) (lf 123705863938193) (lf 123705863938193)) (node (lf 96114251527134608856825886) (lf 7896161325630509187124) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658228184424395685918) (lf 8855473108646722584676) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162395) (lf 891795194289569814) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 6051252716781923729434) (lf 1138823)) (node (lf 15235113123) (lf 1144037459983581280) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 8412724202890844700724) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 7453115184498247565320) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81000833945388945089052676) (lf 3309935) (lf 7305793449980110340134) (lf 81000833945388945089052676)) (node (lf 2751766537) (lf 8265060165114212745244) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852041) (lf 1080963973643976758) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755045) (lf 7231889363602151653384) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403111059) (lf 1026913083077722152) (lf 8560262142076933308496) (lf 10403111059)) (node (lf 7449600047) (lf 954855485617012776) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298487312) (lf 8412724209487914467392) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826572574823) (lf 7969669056758351577100) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 711654513434574986) (lf 954868683179196480) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 34638307581975) (lf 8412724198492798189612) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901719) (lf 8412724216084984234060) (lf 8120901719) (lf 8120901719)) (node (lf 7986798679) (lf 7453367392674450538516) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 7969903251635556663322) (lf 1409392645)) (node (lf 99517413531813) (lf 7822176177757792567324) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289283) (lf 7896044233139708969014) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 5903633718300100444168) (lf 15504007363) (lf 15504007363))) (node (node (lf 385035) (lf 3473785) (lf 909820588183765034) (lf 385035)) (node (lf 128104984289417) (lf 8855446047466539712540) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388921925) (lf 8265006138411358617658) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 909801896486092808) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117108525670533) (lf 864790093830291508) (lf 117108525670533) (lf 117108525670533)) (node (lf 97318524526761) (lf 9150539916047970631720) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 1026932871938015304) (lf 14430150867) (lf 14430150867)) (node (lf 16040911055) (lf 8560027917512914272268) (lf 16040911055) (lf 16040911055))) (node (node (lf 87971467526284) (lf 116557561364552) (lf 87971467526284) (lf 87971467526284)) (node (lf 991287) (lf 7822284277342989189172) (lf 991287) (lf 991287)) (node (lf 123159866687700) (lf 8412724220483030745172) (lf 123159866687700) (lf 123159866687700)) (node (lf 2089182) (lf 7231844335302459260950) (lf 2089182) (lf 2089182)))) (node (node (node (lf 188423) (lf 3162443) (lf 7453376406470775062560) (lf 188423)) (node (lf 1368103) (lf 8264952078723155656732) (lf 1368103) (lf 1368103)) (node (lf 47834057990211) (lf 9371810780636921724982) (lf 47834057990211) (lf 47834057990211)) (node (lf 128108474179749) (lf 7305604282303086018568) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695903) (lf 819740903416971292) (lf 7674737344151785357360) (lf 1695903)) (node (lf 12550791339) (lf 8412526037910170271784) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 963875879145504832) (lf 1695823) (lf 1695823)) (node (lf 136904835899561) (lf 8191264170624869285896) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 963870385950048390) (lf 864791193073483830) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7084346957107568115856) (lf 9372062974519473537064) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1761367) (lf 1144031961552699464) (lf 1761367) (lf 1761367)) (node (lf 132507192074449) (lf 5682272796012252938260) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14966579355) (lf 1008918476045942860) (lf 14966579355) (lf 14966579355)) (node (lf 102816283967642) (lf 1080962874132201524) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826911) (lf 1026943867054456922) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 8560036930209727168534) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92368641532038) (lf 3375461) (lf 7231916400593078714404) (lf 92368641532038)) (node (lf 8486322024707362447494) (lf 837755298638151708) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 48933166964805) (lf 9371864823832450269238) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608643271) (lf 6272631650169745866760) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879456909) (lf 810740301231980584) (lf 1044957166320730174) (lf 11879456909)) (node (lf 130303739076749) (lf 9150404808059149271080) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 8412670166292385923136) (lf 14966972619) (lf 14966972619)) (node (lf 130857723248842) (lf 7231790286609372577804) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 729109) (lf 1035927978913873974) (lf 729109) (lf 729109)) (node (lf 12282388627) (lf 9371783753541599313964) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 1144046255204073544) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007219) (lf 720657308400746516) (lf 2007219) (lf 2007219))) (node (node (lf 1008894837821505680) (lf 1008923973604081750) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4362592305) (lf 8486457135990288580660) (lf 4362592305) (lf 4362592305)) (node (lf 140202833862863) (lf 9372063008604333998182) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293467) (lf 999881586957074454) (lf 3293467) (lf 3293467)))))))
set_option maxRecDepth 524288 in
private def p36199 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf548e083fb256f203445a8838a56b0a4c75852b387fe100482652b187320e6c7ec52af9cc205c47d94865907e21923fbc8c10fed4ab6017801908a5456e026915aa5570acc084806900fd4aa60ec80e2a54f083c12b5219a4320b62952c04f228549ee030927aa54703e427280c4a5431a9c29a529f809245c294ec04d22851f9e3f380c4a53706940c75299821a13dc0715297821a4a5627c80e2a52715946c8407b857e01ea040c04f057e0202948c7530a394a3e08081bea51b18842c2528ba3a61f42944c05d01161f34932523380d248ca943c2e506694a1629085d50a394a0e20c84b2a3c347840625281862a47026f3cde708ba35aa93fc84f10c3230c430527d81220c84071527b873209aa93cc29324ef017406287e111821f44039800504b90d561aa80e2a30f04240ff484da30e213293ac5b5089d49ce07f927180d20c8c071526d839a021c936526f87324702936c115073e478a935c0cf06cd49a630985f6a4cb138402e841924c9499e02e92658912118a3f2c7e50189498e433851ca38f471c06247e58fca484403947eb8fd60312930c7b307f5494e06580d124a5455630c91548f8f01743e3525f8bae17d292ec7e10189496e4118405067949661ac840e84bb0974132524da49a031292bc3e315d149561ea83f2a4a71344059525188060cf28f0d1e104d1493e3d983f8a49b1f9c41dc89d1075492e3b58362a3a3004c06291d10f85492643c881ca48f019c0f0857502b9490e0e680872485212645a884890af20fc42b52458ec20d9a921c3f3031e20f443c87fea4831f8c0625155818a14848aa87e0a47f015c107825285a70f5416948a980d222a291ec08905a548ee44e881aa4730b5491bc09d246b207443c87dca4671a1c23c5231811a03fc17c92028f971f2c437522f864609e2916c103081d22a619188a8917722f445d522b8fd20312468c87510fa2342914c815230e0cd2913c27507451ee63cd85e70f7148968ee8410a447012407d9162a3bb03f48ee5221809a01f290fc4fb01c54876283860ca437012c03e51df81f6477a8ddc0cb01a246ea90cc0c523a2205a90bc8c1102946460269190a42b083433a826aa42722d44065211916a1f4a8f1c05f018a478c0aa4833919220ca907c10b241b1894101520b902e47ac19c47d991861f62904d1bd0671481e89a887ea40b19348e5c779239621fa901c053016146e60338049237148060448061041a47d416a880b23ff230c40b51e1a3c220328fec1f9082147ee03091f4a3bf023402480b08f9b215c3e5c0c50f9a1faa3e0c80910221f043e587d110aa477a428c7e501891f1e06287e10fca1f043e387d110a2477e8ef8072a3f322d442851f7902221e442a51f5841a09928f9c04900f3019c03c51c980ca47228f8c4190aca11a28f7c04b22c945660269158a3db027419a87d923d7230c41251e98096040c04051e7812613d407151e5916a1fba8f1c7ef23c322d43f248298f9620a28efc00708c5477604681b52375476e44e87fca39b473440451d9880a0cd28ebc8c1101101de0328076a3ab230c3fc51d3918221328e8c8c30fc5471e8e387e8a39f045c0ad47f18fe2227440751cd91821f428e5c8c9116147260248078a38f098c8e2c7cb1021470e0fc862a84bb204406287cb0fd1095612a801b04b947061068262a37f0cd48dec0c5104623043f051bb80a202c2454c20f04f101f6032807c8f9f1f3c45451b981f601e28dbc7910f6e44de89b87a4a36b00740188252a293013c8a451b3848e0e3a0d1c08f034546c628186268e6b1cd43de47ab8f1a16dc3d551af8432086c3c351ad8f1a1eba8d5c5190eb546a605284dc918b1e4c35587a4905b231441651a58f1e46928d3c79f08ba159a8d2c37307211e9e3c487a6a34745d401951a18f1214fc2db81410aad467e02b8256a33b1e2436a87a88f4f1b543d3519b83f218ba439c8c910e54666207835d86ba0d24071475d8eba1eba463c77b0f5d14d63da8757118e2324451452d8a5a033c29a51978f1615528cac019005e113a8c9c57f0af204a28c8c065057a01f28c7c38d023605128a8c42322a10e3e3c7838ea31b463477184871dad46368c18ee509163b528c5c145005a09628c4c809230f23044114835918220d28c2c0cf01be07fa8c1c49d090a3b628c0c10300f145fe429917d913a1fc28bdc4750cfe1e1a8bcc375071d45de06a80db006545d610982150f0d45ce03584fd08e545c6032810b00f145be08181d903f945b608e8548a2d71e042c1516983b618228b3c10303b207fa8b2c10322c7019403c4205822e051a100c205019608023d6c7890f5945863c487aaa2bf188c8aec4f90a65456e0328105057201ea8acc065057a01ea8abc84d22ab23044335153864a1d2a8a8c09309fa12ea8a7c78f048e19aa8a6c4f70c1701ac20d84748c0f182c06f8606a29713dc299514980ca041c03d514783b6188c27c860ca28b019427b8474a28701940838078a28313dc239477d8a8a151c3c2877d071e44fe128823d006544f610b82e2a27722e4440c8c5110144e638d87aea26f22dc89ac8c9118d44ce093819ea2631e0434a8691065609e2897c5410a8600ca896c3330eb544ae10b8327050144a62ca85132249165e89485970b36338a894ccdf0b5a342a893c5150a323692892c45d0949) (ReplayFast.packedGroup 6 0x76418880670112415c7bd902f1cc23cac01c8061041a03c414782e905aa206440b881d116a230c43c880d104a1f748e08335013a04b41f2815b005e4a1a82bc0891f520c440e683d520ae083416c8819116a4aca82bc0891e823e3c174811303560b5c91d818e9f530764769c067239d117e03c845f0fa740dc84884d1a172021c1ea831b041a1f4a22fc07903ca117c8198ea309a238060c0904a9043190c01948158e1a1eba268d08d25760764033815b022e3e4401c801902c203f41478061039a021c18884d102fa4332268c0f1011a15dc2ba90c7219e13bc06291bf0fc20b9446080b50fa201cc24484832196134486147f99156208222fc07903ca205422f47d385b2206445a925488bf1fe422f8e610be30604815445f841a0184044831100ce07341ea82d91032205c40e88b5118621e43e9880d0fc6209441b87ff1f52117c08b815b02be078470080f1051e03148fa866d0be2100c83492a309de419482f8577229a419c82b803d093201ca2f8c66d01be03740e6831107ee0cd419e87b10e460b943a691bb0e96069488e85f1032538060f0811700a207341888e011ce23b7c07a8403254603141fb8edb09de17c476981930aee15f40d2814724a615527d4c311011208341ea82d9102e230c3f18819116a20343e987c5039a01840898fed034e39c4078828f007203148fa801300e6137c336841308b611d482f445f8622022410683d505b2205c4618837104a1f8c40c88b5101a073403080671c6a3e14078828f080603148fa925107ee137c336874d0e421ec47d4874b019a037422f815a8ff3022418880671d2a40bc82480f1039a0f540bb8f8f022e056c0af80cb03c242b491b88c30ff2205c16c9203001e4a6a91bc05d0fc6031427790a50aee060c855481580f2079440a9236a5670c4492ac80d00c20e6495a91c0902b08340ec831100ce056c00c810f022e4954730880982f63dea1f5c20d00c202240ea90410afe15d481d903f091a01cc3e888c1101220548e083eb05b14a1e10680610112206440b88b511861f143e9880d0fc6004c03991f5018a116c33684df08ea40ea92ac0fd011a3fb40d280b301621c6c3d7877b0e0948de03c81e51d2a40bc1ea81cd03b203f4188806702b6058408781171f1e1ff415292368ffb00e4078805d03b202241fe81fd040606940c787fb0ffa22d444e87d310360b5c197807302fa42ac2bb8625214a122485452378072043c00c83d5039a03c402e8e0501fa02241888eb1034a063c3fd87f9116a230c3e987e3104a01cc062833d02fa137c3a6850f21564b148544eb181fa023405991390161117e087801907aa0224188808d05b23fb440b81a5118602c4412928680f3079403c903708be4242408c06703b2056a22fd0b90636021c10683d505b2205c4618837039a117c1cc92b324a9117e03381d91d62056c0d2810f1fd901e60f28311102248dc819808708be412c07a840323723d140d492c700ce01e4065817902b6045c7c852c7806a013483b828505da47b291bc3110112083422f91b9246e3cac81582e905aa205c4618825051a4602937c0eb05d206a493752bfa57e06a40d38f02a57f3cdc0d58f84a4df02241ea82d9103a21e43ee8fed000602728c0c311230148de106808900c20c441ea82d9103222d44068399258d47ae40c88b5101a0184188926ea30303d42018334a1c30e6495b4fed811207341ea92bf031d3ac6205916e90230c44846902f011207341ea845f209203d48dc8f4105d206a416b881d10f21f743ff92d08fdf47ac40b445f80ce07640ad801908bd1fa691b82d688bf019c8c041e59d62079484b90d7207242fc7fc845f02da414222fc20d010e0c3c030845f1eaa0ba416a8819116a20341ce92c688bf08341878061073a0a348e0880d116a20640b482d51f320b948ee41e588be40dc84890b91fda021c0e683d5022a018418d820d073e0b649268819102e207445a88c310f21fbc41b87ff02aa49541fd818f07fa07942f781a5209a438408181db03f9117e1889223259e4b248198fe51e8a021c0e68115073e117c83b850d02da412a286c04d22c9117e075806100ca082414282ed0082098c408880910f223043f487c90fba1fcc41180c5002602840aa83390826117c286855f218e450486552c98622022410692cb25923eca968c09d0006063a965c20d01120184188839f25a20e7c106808900c20c441ea92cb05b14b4679582e905aa4b2e9658818a59f0c44846902f1fb23d0404481cd07aa045417482d7103a21e43ff818f035206ac82491ef1f1d4b3638d84d4a59722d440692c6a5930f5416c8819116a2034030831125624b1e14691c0a58300840178474a49b021c96052038112023416c82d704160b94901906e832b04540e680f100ba0f540448311258e06540c781a5249a42b40b5904901fa05cc96190aaa49b17b48f181550be21fcc41e83fa8bdb17bc2f6924d07f54b1e04487fd113a206c16b816b02ce0b9482491dd1f1d4b163128532a587076c31081fe88f701ac23d52c1832a4afe16c923ba4761ff2957c10b0a613ac695792bf25623ac474a81711fb120f643c883c9d634ad49608eb102e23fb2960c3ff256e3f940b88ea2a56f0c6c03081cd24aa4adc8e052b5851a4ad295fcebf257b05c47fc52bb87fe42e295cc31b039a)) (q (ReplayFast.packedGroup 6 0xea404281811d4502167a2904b080640cc0d4808520ee03ac0e68087061e4b1c28887fd03520a34075830f000a003c0e6826910161f648ea915e8ffb19b40c290cd23224344338867321a6431c28287fc8a230a34201830f00c2098c40791c523ae458c400922b1046041c0f6851111850216187828501d6010417680848a1f00e4146807900720f9481981771e8a0ea407590bf039a021c1878061072e42447518037257645ec40591c523ae45cc3ec87d52456208c83b807309be0cf482481870a1e027c86690cb097a20dc085852ea2f742fc7a28ea3257600dc0758e07061e0e5c1318207041241dc824808505ca05ec7c8805707460e34129825b059245e632e87aea09306940d590491f2145ce01b80eb10161f6417681ad0139457e0c8914b8b9e027a848c103212241dc858c04d22c54246075830f0082082417682631016475c3ec8823013a0cd40d283fd22dd0f9601c830f02ee01e41cb820d07ca3cac174909105a90f96106830f07ca424640c9213051a098a268d21320cd0f9616c82d507aa0ba47aa41778072488c0bb90d709a240da0bbd22302ee3a8c7008e07018a0f9241bc6210c4a433c27290ca8ffb15dc23c40c580a203120bbc039244601e43fe81771d7e06048284177841a0c3c1cb8177051e39c4730840307aa41a42f5c2d923fe20da0bbc20d01120c3c030839720ce202c40791c523fe200441d82d905aa0f541738e61205640b40788177080605ac0e38f7b07f23ecc9158117209206940f681830bd640fc9239040a0933ac41d147fd841a0c3c1cb87fd1d7e0a3c833880b23fe0b5417291dd0fff05ec7cc47fd872e4ad4106830f20ce202c8ff82d905aa0f541728e6123ba2022288c51121951fee0898fec865f09a40cad1f708c500e603c8397205e425c846909107aa0c5c01c8f4105d20b5c40d883b07fe41a201cd097211a424403c839724463a5401c818f8302412201cd02f032a3f640ec81cd07aa1fec01c81b51f1d00e681783d5039a06547ec81d90ff6069418b81130072063c92187ff065e492416b47fb81fa0c5c0fe920307fa05f640d883b07e500e601c902f022603f40ca8fd903b203c402e81cd062e0f5404381a5031e490c3fd87ff23aa0ff43fe9211107a4904101815d00e60fec26f802f02fa1ec423990ab214a184431284ef091242c22f6c1d50bd904b6186812c810b02148f6425d80c209728a0c06123c144f6035917aa267012c8b1512b89d24a223e0c0630f813fb618b8fec9193018495c42d381120b4a461c31124a123060459282917b0c6c93648b580c64852459c4eb23e122c634d918c9157015c8c5407b80d601ea450c06b2531227e2719266913b0c549004897893e460a039c05d00e5063e043818e84c7018413140a1810a028216ac08905a90646043819088cb018c232446380c6118a04ec085013912c604584b088c3018c230446980c611a2233c06308cd064e043819284cf0184133426b80c209aa132c06104c909a6030826882ab017c0aa44af811612ba04fc085013d0b6604482d88967022c25942d781120b5a445c8bd1115216e45e885a910722f444147c5916a1f12402c8b510091fb645a87ec90fb230492e485f9182225a422c8c110bd210e422884290f721f443d487590fa21d2438c87d10e1217643e885c911b22ac4464885915622123e4c8c90f9122264648888907f20fc4504895907e2252437c83f10dd212e41f884a90f321e444f489390f2224a403c879100d21de44e8876906322744184801913a2002423c8c3108d200e46188028ef322cc3bc47c991621de2009c7c900251f163e28012a0d30f540e6831707e5419e0309280a0cb03ec0248076a0bf13dc919505780d248ba758c057231d20760359140902f041c8a5480d8216457a25dc093097502de04680b6816b023405a46658f1619921c9c78f072509e60348278850301a4140427d80d209f213dc06904f509fe034827e85c7024417147e9812244f22abc78d0aad11d6035847482b7019c0ad416180ce05820b1c06702c501fe032807e8167023405940b1811a02c20afc06702bd0576033815c8cc71e2c331466b8f1619aa333c78b0ccd19a63c586688abb1e342ae45598f1a15622aac78d0aa9156e3c6855a87231e3c1c843958f1e0e523d4c7890f511f8e0479132833f023c0cf419d811e06720d0c08f034111de035847688f301ac23c447380d611ca3f0c78f22f11f4e21191728f87041c8ac445f809e45920f2c069225503160da8eb080f3079403c909721ae40e485f830f010e0834062905101ea117c7aa82e9051a1014096445f818a41448dc81811d7d04b691482d4818b42fc1069039010e435c1878fa91f3203147aa80eb05d200fc0d59238818b3ea47cc9039025a3afc86b81d9217e019c0b080c5039e43dc2ba817d21e9031601c828f01e2044c1068087061e01840be90f50aee15d487580c521ed116e38b87ae825b03f48f9407983ca01e422f87d3062204b422d902f1cc23cac819902b051e0214174820d05aa1fbc8c0445b88b61f0c7008ea28f87021c18883d5041a0b643e1828f23d51f0e1888e7124de387a22dc0870622423474a90491e820f5407881a9006e0ba43f4412d825a3a8c7d483e582f63e42062c4ef018a09743f087e31182230c3e887c300e6116c009412d9f52) (q (ReplayFast.packedGroup 6 0x114143845f00f200fc1728f2b009245c4702418f813a03940758039031e0c540be915b22e2012403f828325dd063e04e803901d6063c076831502fa456c2f88f3b050e4bba2f8c03901d605f42f887dd034a3a523eed1df22dd17c604e85f101ee05b480945f1813a03942f887dd226639c23eec5f10327064c07545f1813a03ac01c818f01da05f48ad85f11ff23f441438ede8be317c40b48f028be30c54832828302d23e620c9d1ef02f9027604e81930be203ac04e819303021a2639190508bd7191441043eb8d121e1a0c9c09d01d600e40c9817b1ef60c5403080891fb240e47958293030e05c41cc8037207e3ecc833811703b24714923815d20820fac2bb922b09de40ea0c9c03901d6027479b85eb03261f740ec872325791f7608482030c4a17b6391818721e917ae18a820d00c202242f58293030e05c487a8ff9022e07647d4815d248e0e5c2bb90f720ce41348754193807203ac04e8f3702123fb40c980dd038207640ed85ed2579064e18a80610112080c39190f30526061c0b890f51ff218840c98fa88e470a4c76f45ed862a0834030808907aa486416c881910364794909883b0fba04541cf8155249a419c13583fb0bda0a0c14b8723223a491488d4fed862a083403080890bd643cc149818702e243d47fc81171f52491c0c9c39721ee064c8334fd9a3ba06d402882fd05f246b49374f8d82f63e9a7b4c17102f63da279bc31525d21ffa76ec20d062a0f5416c881b1076073495147dda026139480a409d81d61f7404e8edc9c6b39c40bc8e34813b00e408280eb2266027276fc31525d9027604e902b02f23dea04ed15b020a0c548e492bf0ff602747c68179208d1fee78181791e6d1f7607580390ff63b7c76e831522b61f747bd902d1fb2069404e929f1e553f660b4817f1f6640fc31291668ff703ac3fd8edfa3de3b76730817d862a083475f92eb07aa07341cc83cb02f917ae1ea85eb25051fee01c80eb041a01840c78fd91cc238d40bf8edd1dbe06943fd4edf82124b0c76f81cf09ca486475f4fd9807203ac084831522b63f647bd902d008a0a1c03c803f08be0b9479580491c0b381405a4fd980721f740754e9580724194141804922b604240758315041a3e640898fed210e011497380b508be381638684d48fbb456c3ee831525de4a647028f552472421a702c20d050e4b523eec1092391063e18a8edb207a3e9c8ad908b050e00fc7ac87dd21e503ae0758e951c0a063a7c7c4271e8310943c34e0581d63a5470280391f1e039c7a0817b25013e3e01c80eb1d2a38140bd8f8f030e05c48558fd9022e07640ae8577214a40bc2448483091e42a485090af215b18943b5852d099e1eba817c0eb1d2a061c85581711fb205ec7c78117248e42b40ec815d0aee4294277902f039e157c02e909701120c5c90c87eb00224be642b846081d700e4082913301d54866044831707aa4862837c105226503ae01c915b20de3e3c817820b24a63d040759096a5ef473413252e985264bb27ccc20d25d23e6297ac4f708e9434e02590d2a5e714fc2aa52f19e6e00fc8234f859f0a03a478152efa5da3e647aa803f210d4bb610692e88ff73afc3fd8e34a5330a1c7c651dfa532477a975c20d1d7e4ba61ea839922bf457c16c52e7841a0b9416a88192426419c1cc8079210d4b9639c87baa5c7141423a52e186e60e3a96fd1331f214b76281847aa5b71d9c3d752d98c46080a2fdc5fb0f7d4b5e3eb886f0a414b5679d80eb1f194b4e0f0815aa5a31c3438252cf8e861eea965c74d0e494b2600b8076a58f18dc33152bb8e5e1c0a95cc01722c54ad6192876106c54a8e1fe92a2a5670a0c03b52a98732419a951c39907e54a6e03392a8a5330d2c832417d82fa0b62944c7690f5d4a1e17d87aea5070ff483483971f524ac2940cf8f23ba0bf43d7526f828e053408d838ea4db1d2c933c63d0e09498e0829162a4771054230403f807e48ea92ec55f02b9495638987aea4a704148e447dd84160c5c08980451fda1f7403c52518cda11d2921c15d005e11ca91dc2eb00f148e60d5809ca46f143c2295235902248ce00c9162a45f47bc7c8522984ca00442315215883611ca905c39704d147d628191f4a40718dc3824431886208c2900c7090e0947d62bf8478a3e7140c23948319062203a04ec2eb013947c63a686e6a3db15fc23951eb8eca1eba8f0c41b23ab15cc23951cf8836113a8e0c03108a146ee43e87eb0fa2215c039800708c146e63c487aea31f15940aa518d90fa498a8c5c55f0c11460e20d847a8327484c0c9504d839e4714826517ba42201ca8b9c5050c15457e2688818a297105423150d381ca458a85cc50501c54246186920b05a94136277922aa09300b4090839104b540de32f84529f2b21d43bc4f4d8836114241bc41b08a51ff63878304813b0104105809d246a0b523eec2e5034a477a096c08905ce082c0964511809a01da287c421083e1e1a1f2c05305fe134c05a4193839e1394428417785fe1eba042c5fb0f7501e6105838905aa08b44028818807301e401c8177010a435c81b90b91e9a0c5c1ea81cd041a0b6440d924923b61f741f2904d035203a40c98fed0006452a1f2d0d7041a03ac7ca831707aa0e5c16c88192426098c14191e9256903ae0d587fa810b05dc01c8079072e143c1f290bf2096) (ReplayFast.packedGroup 6 0x25d61b1841091bf237c4ba85cb12f14bc62df91609ebf05c476648dfa5ce262494c897511be25c62dd916091bf25c480f88df031a031c0138017011e051c8b181311c4a05c47af52ed8b724582973d2ed25e20efc46f85d112e925a621a8968a577024c0488045011a00ac00b870d25cd3c8638492ba9e1f3c3c1ce8f20a5e3407c1df8978a5db175c1df92eca5df174c47552ed91be4bb42e98970a5db023404781bd02820f2449d52eb8e0a1c1c384874aa5d31e0c1c7492f877e24ba797c7131e5d4b9e22984da9e4b17742e889dc936f26dc79283d51ee14b7e442882e9ee7023404883531ee5407e046808f25bd3ebe2da8fe482cb024c048804511ba0b9400b8029011e096c479822b1ede407c0b28fae9ee302340478f711e4941f617582e71e953ce679c82e920f93df67be8225045624827bec8ff044e254a797c093011a149426c49b7812226dc79781a903563df2797c9b7011a024477c81a71e5d4b7e0fc81baa5ab1ad432652bfa57e04c40978948a57f237409988ea9ee33dc41cf8f5f1f5a06bc78752bd91f2174450850238cfa1e1a7b8c08d011e40847b881af1e413dce38a83049e471acc4eb49b7811a02440478f23204606bc7b9498b936e262c1f18962936f0f841f689b68fff13a43ff52bb8126024495d4f318d721ac44944f25811a023c7988f24a533009c068815aa04b409449d83c7120540961d983bd11fd3cc694c8f7f03563cc2792cf2520494ac68ad8410a54714cc26c529f811a023c0dd4f7581aa031c2994f259eea06bc7925299834e06a477e5295864e085c13d528b82120ab4107832304ae0d8c38887aea5070c8c10782ad04f52c7e02a80b4843f2cec5968435163d087610e821f0f0d4a06044830d2455494e10782b104f5493627684190cea11a2925c67508cd491604584eb10f948f618d81d510a1416e30b85f6a0b3416430b861b20b54166885861920b148e63cc87b6a45f04240ed80e2a41b141423c52058ed613dc298520386420bc48e4c21105c5424e01790c3225e051a75bd1c91d6e0a4c84951df820614428e4c2a7051a0a9474c51c78d6e1ac46bc517f8d4a1aac34f8d729c6b16d429f8e34a2cf016c91b515f898212fc77f511d8eb2446e3e788be82e73c1c0b98eeea1ef1c1c38684baa1eb14143dd50f3821603f478247ed89c612243f68466a1d7127c24a900aa1a7015c0a550d18d1e0a02867d151219b1c3438041118222045477850cb824a068a863c05b0065430e31f8786a17f0c3419a87ef247942be186820b05ce0b52856c4f10cde118a855c0e1019e42a613d90a5803601da850c7530679425e0ee811f02c542462b9908d8a0611e2820c4fd2081422e17e836981fe02d21b0c369019a0d82843c37b07b141de05781bea0cb141c8a9505187363f72826c6330c99412e444887e829b18cc9024149829a00640a450478e121eba820c42308e9115e3888774889b113400e8456a07f040405a503d8f0619a281dc37507bd40e63858edca06709341c9502f86ea0e42816c4450ab540ae29f8558a02b091c1ca4ff98e223b727f6c7810cca198c02d841f089d3f9629f85569fb30dcc1c94fd1888a19a27d9c78f0f5d3e6631b86fe9f2307e42064f8d8c7600ca7c2c78f1c0d3dee42388689ed308fc9704f598f16116a506c13f0ab5278e31d863900650d564f18a0c86870d0c1aa4f559e8a18aa7a7c73b01c53d160fb81f101c527ce0a0839293c7173c2e689e313e63cee38691ac9e6f167c3d24f2b8de21eba76fc6db0f513b763c587ae9d470dd41ec4e9582820e52738c34b081517b62f692b1073a425a730c4f90a56038a71ac1410aad381e38787ae9c0b018442a91f9238a214400582649c03022c276887c9043023407e80e29037006412947d98fb2213a404c0f301ce03c47a747ff8832123c3fdc4630fdb4a2c03947dd83b6042c94a47db80be1594459917f02a91f16188840307e51c8e3c7878b04b11a2601e80f10552126c03945f18c7a1bfa2f6d2b11ff110c608f881087131c6c26d41938e9e19bc392418f8576492a0bec35f06ca1d841634081820a020209ac11903ae06c40ce411384aa095c1bb8390814303b402184c50141027624e87a30d9901163859202807f0b9c1059090807300e401f908d008a3a8c04e8e0081d70d8c0708530813b01147519033010e0a4c0c3817102f643347f28f9103b2045c0ae92470aee433c86381cf09de3f647a2803701d6039c04e40eb9c0e122424784832196434485690c2813b018403987d110fa0c6c85f4045820a0114825817925bd011604e90cb008a03b49298f44813b47bc7c8817f02d243347f2862524a606f48b34045a2b641dc10480612066432c1438045245d01e60438061063607348e34045a2b641dc0438113008a0e2422f90c324a63d140d584c5013e1f6c3f688050f8a10c409a403f807203ac04e80e5007e03bc07980e700f21a2481540e9862a08341ea839f22bd01e603c80e91e563f6440440e981d23f643918f5481d33da40ec87ff0bda3b7490640799eb23f647c6403f813a039401f80791cc240ac07491c91e5501e601f809d01d600e403c817d21a6027203cc3151c6a456c072807f22c60a0c0248f850ff603a4978403f807e01e48f78e6080f3064c01fc09d01ca03ac18a8039031e39847bd915b205a)))) (q (q (ReplayFast.packedGroup 6 0x255497387890f524c0497b80d70192009400a81ff02821ebc1ca83910cba1e14089855b0e3611424aac7ab0f521b6437080db019214cc06b806b00ce019497b81ff24ce3f6c4aa900f02e23b527edcfdb12e52556033806525f611744bf8153076239344aa817b02823daa981c96504c2273a97ed3030f52036c06b80c925fa1b6c299930d261f080c97b530da60203243d486db01b2009400a9309089e4c2c1b1840aa6171c64126903da07a0e3a984c7171f654c0693388fca5fb1ea43c4930123d64bf2983cfb311fb4c1c1d883bb11f94c1e48083c512714c16034806725ff0dcc1d352fd80d2019c1d48025002a114c97e8025002a114c034806700ca4bfa980c025002a114c06d80c900d2019c032853326014c0e3d480db019201a40338065004a005437086df0a66114c980d26725fa4bfe7268e971d9a0e744b2896f086e25ea97ec06b00ce05c4807900909064bee7ed8964a5ef019c03292f71c9a05b473952f7830205c47e252ef8c6a1a52973d1eb0a6542660349099054a0a7c836509980d2019474682991cf93fee4de85d3138d3e563cf8f95234d3f6e0348fdb07360e7484c4fdb80d2019c7ed83991ff5499e034806707514986104884f10aa200c8e288930462099c1d986caa2f70afc03f509d856640c603b801b04f11f160e387c4a04b0ffc146833ca0430c3c12e50038f8209927f4c37b07b53f862bb815c9f87105423f84609f7708247dbc31d04c93ed68bd886a9f63013c03e48639092218a7d6d17708e93dc631e87069e3b1a1c9294f198e7e18f43484f11864e0bcc38483629e1f107425d4e3da35e09e250fc3ff054e0cf250ac1d5063e4982503c1cb022a05524ffc545085710ac3c349fb8236006c1bb814493df0c5413549db83a205524dbc3cb07822b924a3c5db191523a63c7913887af06ec0df8119034506260c483d691b7251c46d813311d1251e098812f128d2646033815d004e038a4c0c06904f600a4071497d8f261e924b6c53f0f0d25a621a86b70c9524ce3c887a491c30de409d8392860b1c6c057830491b3024c04892668bdb23643d485ed00721e247b988df11da248246fc6470dcd17b601c85ed11b20eec4c0893312fa237c319808d012241343258223060e1c6c4b4896c91bf00e42f688d911c2237c4c7c881114a102c4c2c32d0eb124ce01c89318f1223b638c87ae91c33dcc4c2892911c23dcc475c6e70f5123862f283af12ad236601c8f7311b217b401c8093011a024447088eb008a1c3c3828921060a0c1c3818631065a088c38e875911061932475c8eb077a2602475c5ed00720ef446f8093011a0244022870f12fa0c14183832d04461d6482688839106229a46fc09301221c7446f48e193120eec49648df8e1e1c0a2f6c69b00723dcc3d485ed11b328cc4c283bd125117b601c85ed0d621afc49085e5204917b634d87a90072262449686b5145217941d7895a8bcb02340488719049a0c1a04cc08d01220d2c11f8300807300e404c8991203e23842e8898e83174bdc03940998b96263a04bd00307323f8201cc8df012e407c0c5803922c223642dd85db126100e680f929900724bb447680c7012600ac01380170122011447991610b7623ac0a388e522c6114c0a984371eca05ec72440398bca4bb480f92990bda06348b0808f011a3c3c04d8027002e16ec0a38f710c4a18847db80c7002e458c049802b0122023c02292bb0072114c4ed8153013117b6976901f22c216ec95d9299011a009c00b814713f627ac4ee809b0262054c77745c78c421efa0c5c09725ce284480f85d111f1025e973809702cb28742e58a10812f237c04b81650316171c4f785cd1411171e46f809702ca062c2e985cb13d50e1611386528317023404787ab037a05041d8894a82cb059404b85e511be4a641c287ab031623b21c2c38525de23c21c2c5e511be4a6406880c7004e005c0ff8147136d062e06a80d1011e27ec304903082cb025c46f929901a2031c049802b004e005c048818b02ca282447789fb0f5601144f581ff028e27142298a0b03ce04c421b8f8082cb1794049808f012200e43d480d1018e009c00b85c9070a07fc0a38f7111b20594022839508220aec089438581a2031c00b808f0f5627fc47681ff22c6079c7d6839d2041062e04b91610bbe1e2446f87af031617b43dd83850b8e28242e989ea8bdb177c3d489332532035406980c70056024420583630db21d2c23a90f70f0216242f649338ece102a2f6c9fb13fe178c503418b8bca4a6404985ec8133023404788d513ba26ec2e48e3d1f6a12547d840978abe025c0c585df01321eec8b083850b7d235646a8f1d097e3c6246ac4c1098640220c5c0970abe237c06a80d10316458430487bb070a157c2df43858f1202340138029011e06f43d7854f02820e1437787868317157c2f2929901aa0344307818a8bcb4bec3d4418b8122023c7db818b07aa054c7f4418b9ffe0e7484e4099813228242f38a14813317842f78a1e812f157c06a80d10c12237c94c80c70056005c047847322c607fc97e81531f5a025c47885e111dd025e0e78093011a020c048818d031624cc46a8a090bca079c7dd8f111f863f0416782d1012e026420c91d09f5b3eb40c08e3ca5fb054c7e481811ca140c60c68fb79f6e0e7481852fb81a600a413c86d90501) (ReplayFast.packedGroup 6 0x1e1a44bc8b1112d4e5e08b83a6a72b016c229539381f246329c8d27d08154e3e06e8202a71b24cc3d2879518214e2e2398698a713053c2b452398e3e48e29c3c32d06114d6e1a9840a8b1b16842d1858d1ab94c5e2d085a317c148660e69218a093045c824507d8f324c5a812c3112049287e1888a1e9e7341f479c50a181f2428291ec0612479416e272905a8fdb03cc3f651d981ea47623edc1d30fb5064e2788192a267041c899512b81e644aa988c50b26b54276191909c9fab123c7ea5307a60e4c424dbc3cd136d25b63c6896ca49713c492551c78d3e471a902c10d2409063e086818e85a70c5c16948c381ea230a45ac319116922ce03188b2a69b016c9a6538583be067a9c1c1d902b9474634e904ca1a30cac868407b820a01ea7ccc70b1f31049e0ef8126a1931a048e847e9864e1fa2862d0c9218a120c75253818dae11d29bfc67520054df6283832901c5478628191e0a6f70dec1d152d584524b529bcc32d08154dde36c87a8a6eb1a6c3d453738da21ea29b8c32304fd4dbe016801904b14db6107827ca6d721f40068460a6d31e0c34a53678c6e1c2c33250f7a1ee1c029b2c39d12c94d8e3c283a6a6c30dd41ed48a9855a22a29afc41508c946061739180a00726e48014e2384120a1c13149ef841a27ba6ffc5cd0bb6176454e479b8f3e1e543cd8dfe82ff05fc71153578d664d5a9aec6b30d4e1af46fc535b89124c927fdc6350d211aa635486a50d7e2c92354cb290d5235ea458cffb11614c0e1e683c91775225e7fd8ee5112e3ba27fdd3031ff54d669ab8d750d7e2c8a9abc6c10d7a2d5a9aac439086e2c729a9c69d0d661ac46bd517f9aea45fc6b853518ca6220c3ac534f84120c6c131534d85760bc432f934b8422095a9a4c7870a1e4d1e3208032a26f1e4489b87b4a68b1a0c971534386360e648a04127824e068a9a0c10300fd4cfe02384930c9210f299ec70d0c8612dc37f533b86be1c541b3533982124cde1af903706cd4cd61078280a3a31dec3c082b5235e0c8c13d42318412098c1188f6d9006202a71cce3902e23db20e5c087022a072c8e853338b261664998c59f1b894cbe0279162a65b04148bd532b80fe01f40679329803a11ca7dbc6751f6d4c76033931d09061224804502d841240b2993c61f0c114c9699284950936444a992d10109424412991c7810ab54c862e285c30a7e156a98fce6d1ce611f4737531d80ce0194724931b88fa39327eac4871fa94c6688d87568f971c5c371451f8f96147a98bc71f0ced4c563c28588a627122c24b8ec8a6234c4488184a322094c4624c849b22294c1e241848f091a4432981c48d0912123c88f5301841a09728fdc31523f527f606d80c9099e27f429852e79db211fc76850378e2a1eba816c28520413b6e01080150f1e1e340a54e219db6130c7105029804a00542298717089d3fee7fd849f094244527fdd1110946444a7eac4811d993cd631a86649e531e042c24e57804200547d9814a9c63036406487670dda1c641b14e278c66192a712c1c51ddd38460128015206d286650c902903563cd250cc1af034e3ca250bc53f2059280e3c887b494031c6c05784dc93fb009400a87130e2211424fac9f51c4e38340d48e2493eb27d470881ab1cad27d60d781a71c1d27b6115865293a34c044bb49c7879624024dcc011000a1fea47ec06900ce0ea447e494180d625044aac489092a3e724a0c06b00ca2446719847d1c612426033806525cd23f68b0895500d6019c47e89111212122424a817b02e23d9c2a9900492131ea44aa8965138e24241d886e11282274428b89b9124b1c347d94911a2c223f44aa80d7019201ac034806700ca24447498e4302d205b47158e690aa607fc748814108fa4c0a488d16111fa16dc4888965124a2702488d16111fa16dc3d489551222144c28c89ed124a260c4b586e10e264c1a492c153124927b650186e10daa2802492c06700ca246e1cc8e46922301ac033806512ee27f40a983bb1c96246c22e86d9143123f63d4895500ce019401280151faa249447e8453122225dc4e389ed2622285a488c025002a255449284531ff624444b2891f80ce01941cc839d1c8d244603380650a3227d4370890112224c4448f49f580ce01944fa898314464c4621b839d1c913fee49287891ff61b541dd8965260314644c14ffb85061b9c1dd89650a2649544b548fd92aa1ea47ea8ffb092a23f2492c6df2602249448d48fd804a0054989845326221b7c47e531382e201ac0339005091225941cc8ff4a623009400a84532612113a7eac7a912aa1e24034806725e2157c989931502e23f5498887aea62b12544b2803d092a03cc035806900ce05c41dd8fd700e6138c20a87d123a61182989c06900ca01ac0338021002a3a4c72184e302d205b47158e690296051c0da81a51c2a3ecc07693111d2211f420a8043098a11843ec809ea623009400a865b08a524264b283bb12114c3624484871dd94c0e4b283b1128123b64768258924b1b6c484851912494c0636886db26064c0428c898304c228aa981c6d126054c064bb82611431280648a897304c2280297ec1751c7d4b9e3f892e702f24bee0b68e22a5cf019c3f880651ec338fc0b48e268fe306040bd81711ec1055613587f102a93f6e00a80230e2e1c6c12d49558f521e2406d80c925fa)) (q (ReplayFast.packedGroup 6 0x4742a90c19907b5547e21b8d42a8ff51fc1ec551d8a4e148c071551b8792307aa8cc3bf07922ebaa8bc6b317c148263aa9208aa2b1e1c9a3c63f268d544e320826f0d295446a268032aa1f0efc57b550d887e156aa85c05b08a254260188256aa0f0f3c5735429879a50a2a51d48529455146a288c1aaa0b08d41228032aa07180c3dd4c9b8b9a326a6a0c439086e35026efc5cd1bbd51ee1dd8b10959b51ec3df44ab84522b321c2c6bb00e212ac1c2550190ba221aa7fc2b10f5153f602b92a6a9f70f045fe54f987823072a7bc3c11831522e1e0948a9a2b0f0468a54f5a07e06eaa79c5d329e553c62e994f0a9e7172c6da426184c242caa78c5cb17f142e603590b8a9df00c42a454ed8f7a0ca475154eb87822f6a255c88710ba12aaa74c50f08a1539e7c7847aa9cb0cac71e54e38cc6016c12954e18b5e16646a345a98b52164c6ab54df8b5e3542420c7cf108153762a2913ea9b7048c0af54d9848e199aa6bc5450f0d53564518756a9a704f4128839297f72fec2e68c12a9a3179c9cd54cfa97e533602a81bca997224c36554c9864a102a6e3c8891145369e6e385d91b4d368e2ec8da2a98f083c34a54c58ba617545f254c397f617645f54da59b4a174c2ea8d8c9b4b37142ec8da4a237519488d93a8a98322fc4468678a7f318d43334d83a7f2360aa5fc1b9037a03f405a4db3803600c42274d839b6617542e58d829b6736142e78db2a97b1e2c31a8786a97734dc2ea8d4aa97318ec11b8668a96f16942d48d6ca96b371c2d68d5285df0cc417754b39952168463754b19f52160a9f0d4b119f94c5e98b8be1184a16846015317a9664c5c9f054b397b2169c5fd54b18b5a3372999cc850b4e319a998d30317c20f0467552a38ba61734689458f811a024c06380d525450e061c083d88b1b163c2c685b1266636c22c7d3312962163a998d3311b5d52c62c885a71aad52be04783da8b1f35b42c78dd6a95b1e443cb8793196152ae0ae83a8a953145c28c8bd0a94f16cc5ec54a5877e2eb2a51cbb5076e2f32a50c37502820e42a4fd49f183a1784608549f8bce178c603549d8b962f5a98cc5152631524e2d8859f1811510ea499442a937422c2085499a9321af435f8ad4a9332b8c3618bdea92f1af45ee54958b861552a49c5d50b962fa21eec3db07ba02441c05491811e02441ee548f8a0e45a294fc0c701a2080c94f419b870200cc0cd83da8707167c2d98d5687030e041c18032a91b023c04681bca9170ec41e28aeaa913080c0dd54879a36173c67b548587820f241d88c5ca90706e40de80fd040552061d883c118a951fe19487bca8fb10b4019547b8c12141c3de547987b251de37d8786a8eb0ec44c35473876232a2a38c1b107b551be0fa840ea8db1e4438f86a50a6951ae13a86350da61a4aa34c5ef1405519e29f85b70aa9519638f86a50ead518e34a869328c31414239545f8db21eb2a2ec6df0f51516e22e907ca8b314643cc871f0d4e179c29a54538a7e514aa2bc1b1033d51561158229159d514e2db8580a8a30f0468d544fa89e173c2e58da4a89f37842ea8d9a8eef1ddc1c5544d8c821e1aa25cde30b9637c2a24c5ef0bc6375aa23d4451bc2174456054458b96175c55c544397d6173c6094bc9879a2f22a20c5cb182d50fe60e85cb184d02ae055844709b950f660a85cb183d50eea1d8a5f0ba2304aa1dc5cb0bae2972a1cd43919ea173c68954398b9617546795437a2761e92566c22b159950d654485cb151550ce1bd896c8917127424b848b220150c62ee8bf2a85f34942eb8a8ca85b18ec11b86648d9f1c4431a86cf0cc550ae1e68bc6a8530efc5d05427885e04ac2ad5425a84a2a942ea8ac0a84b17742eb8da4a847508c67a85dd1515508e2ea85d7150536de6db85cf1b1150862e78d8e9907320c2e58c84a83f31cc2e78c82a83b33ec2e58cfca837173c67754198b9e3632a0bcdbb0b963712a0ac37b07bd504e1a78308a823174452d540f97f2173c5f2540d8e2646e2a05c22b04522b22a04c5cd0bb23652a03c5cd0bb23672a02c3cd179d4ffe2e693fea80710749ca540184ea4dea9ffc5d917d14ff62e985cd1bc14fee2ec8d9aa7f317342ec85d31b254fde2e68c1ca7eb159478453f38bba2e429f8c10521394fbe2ec8aa4a7db224c42a53eba05a3bda9f4c5db14992fb62ec8beca7cf174c5394f8d8cd619942248f8ca7cb0d6420553e38bae2fea9f0c5ad17a50d7e084835f27bf03740fe53dd8ba6297a9edc5250c554f6629286268edb14943b653d786b60d1c07153d58bba2f929e9c5d915054f4602980b6885710a42154ffb8d9e3fea554c6e10f512a669e893d31532175455453d38bae17746c253d18bb2174c2ed8a9ea79f2abc2ee8d8ca79b33bc2ee8a84a797192c89d8932a7931e5468853c7821a103a9e2c6c30d562d4a3b8c771069e1ba29e1c093225e15542ab841d027200ca9e0c6b10d6e2f7a9dfc3bf176d28362238a0ca77b029c26e53bb805e00740a553b9803a09629dbc02d03454ed61e08d34a7670d2c18453b18a8a00ca9d7d39d18490d0e1a18770a75b21c444353ab8b46169c6b753a98d4a25f29d3c3c31a5d4e9635e87a4a36f1c7c35291b6a747077408f819ea743042c299539f8d621d629cec5cb18354e6e3cc871f0f694e1e1119386a73304341b348b18a8e) (q (ReplayFast.packedGroup 6 0xefc53955d994a2575e1e48ac0abab097c1d155d3911a233a528ca5128ba2aea528ca5115522afa528d377157a18cc3cc869d0e3e102c196834b0eb2294445288a711462204445913523a219e491c822b0732297c9708a72aba31b4c33255cf848e4b82ae6c6a10d6e2af49bb8ac0a40f48e490391d0ab9703e427291beab93016c7a355c783ae0672948c0f925211f9602e87e4ab8b31942e58c66ab8746bc13e55c18d0e182aadfc2af041e09e299fc4bf267d56f627185631f8556ee048832701c556e6274841908c1463e0e9918eaa93041c30f9548ab6f18dc38055b5ab6a56dc9338938ab6f56d41df88fd12b156d693383c9076223f44c355b387620f044af55b181e201caad7c51925ed06261b88188ab5b13c41048194ab570ea449c509587364252ad4c4832211569ea3a8958ab4b1f3c4c247c986de1f2250dd04d227625f24bbc8fd143601a403383bf075225daad1c6e70e1646e2ad0d1a504b1428618990a0a0f31c2483c559f815e0e227e8c7171fa108ee38c823aab3b045c9c150938062424a930c2a124c105f6192817cab370e649a75599862248ac4148a1eab2f19d492691f704d1065633a81951f6d56561a8834101c5564e02c9195028d56462dc87ac9e6f1e5479b558f8c3e1eeaac6c23f071d15ae0b8856aab171d243de55898e3a1d5aac3c059089d56161bc8390ab07042c90f4f4f8446194a203c333080d1ce639c8f4eab0308fc3f0557f8f7a1efc206840b245f0c94917557d8f7a0c948fe557b87920f3c56b557980aa01640db55778e021fa434c5575811a024c26d5557a60e3b3caab8ee8aae7458c165557182ae0e9a5e4c3c9179155beaa588b0aadb26d4ab5c3c112b5528e13a946281f703ec05a50d98c72110c331504fa09e43642029052a76f4edc67985d919f552162e685d913b950a6a5194852851558e2d885b3139554be3c183a49387167c2d989c2a9771e44a974c8da976174c2ec8d3c8b47168c6465539889654e2a5bc543034508ee31d823b0cc94e3e066938ea893075c0d150d3837e06ec08c90d29bc301640a54d35a89252dc6f04cb5996a34d26edc5450859336604781a301ae00ca5e6c6370cd11e6e3cd8dda936f2f344db8cd8a243094489054b5879e506e1df8aeaa0eb06fc0dd813720e9430e1b990c2a76f1734a0d50bb80ae094a841c4430a82156a83cc72d0e0141d604780329e874edc1714f399e7242dc7a182ed20e9369ea5a8da69ea3068c0dd4f478126558a79ecf3d21763d4417590829e7b3cf417382ed1e8d3cf679e82e920f12db61f383e316d9443e88587b3221d55a619082e2aacf07740ae54e3877e312a109c7830426538a5dac3bb078a2ed271cce3902f605a4727556583ba047c0ad481b805a206aab1c41d0065541e1e4950699230384171453b8a7614e46485561885212eaaafc1412abb156c999c7850721168e99985ad0b4553763c590df0f1622c4a6e541981965062a97c79b2a5d556e4fc85d3143533661e483cf15a5065e28184748253065c0dc81d9025132d666c83e1196955661b983a2a1bf0dcc3c350dd9d66437424190deaaaf120476b45a398c6319c2d18c6eaaab15946ab5121a27e553c8904c5daa961e1a623cc4718b930ee1f18c3a9a4b349468255458836553a582cb01160a0f8458d5257aa8a495c5754d258ba634921c1c5b107054c361d381230f0d448609b8390a22f445c9869120aaa74ba433247338e0a1ccc1715551826e00caaa7c37706f200caa9cc4432a71552e1be954aaa9b15c43c3554b86fe00caaa4c4f90a5d551e72985651db155161f383ed1605550e195827aaa8316ac2d88d4aaa730504aa054dfaa72520a62eccc507da3172a5bc5e71ba53716a5b94df1b895506470839306ee00caa5ac5d30baa363a2a3c54706fe1e1aa59c53d0bde469aa02d12f006604e42ab53ab95c21aac56a4dd19ba24eaca5a53e1815e136261bc78507452f3e5e793e1186d2f3e69a83c9179d4f861e19404987f0f8c1f38c3e991b52cc64645a1a7c233ac68285a11a494f869f085a70b46338a6e8cd811ba216846fa54e18a2a4492a3dd47b18a9413e1ff8401209d16962d294e0979b2f344db83c5163154fea9f83b707962bfaa9fcc5d07762c6265cccb907da313a623c3e707c6311a75bceb705560a9c14a8e8caa7b522c56883b715a5046e08d811d0f0d54ee1bf83a2aa73076c0dc5537841a4862a10c5132841028e7a280e301460f5aa9acbc30bde2f02a99c5cd161d376e3c98ddaa84310cc2d091069b631e2c7034dad8a6613726a3c5cd1acd2e5e01394208b3716ac2cf8b968b2316442e685b30b3e351a2c8c59b0b4e16446aa459b9b5a166c6a44b9daa6617346d8859d1aa12e6e5cd8593173954ce6dd85931ba540268048e4909124012969c58525a61602a98ccdf02a6312aa43c9330f4a0f0c9e453b5a76a0f04a43552f8f3237629dacc1b0b9e2fca5e6c9b7179930de9da8c36aa5b189c31785ff1e89545e20d8476986b545c61a552b859242c41614dfd8d4237f2a94c6b70d721ac459355278b9a176463b55258b9a30626dccdb90b9e362aa8fd505071d27fe2a289ff0859503e21c951ea7ff4ffca075421802e052ca4654078782300a6decdbd0b9a50826ded4071b7950660678610a7f74fec2e69418a7f74fec6dd5523a396) (ReplayFast.packedGroup 6 0xde94c89891326017406980c701260234048808f007224dc4da83e11cbe28cc1b28333206a42dc86a8f4b21ae3fac16882cf09d2106407380370395397e048907896a724b434d8e5f2ca224b49ba8e8f136a4f945a94e9b84ea0b22747d3752ad53a0e7918a289cbf4dd472f4e7f8d36123c992492da6ea24b272dc0d501a216ec2db8608925b004c155892c9cb31c5c2c74b538d361ea45178a330d4e275a50cca1916a5386674d8e591c260b9c70c4e5985d20bac7404013ac82004c06392b8946b3bd43248efe87bb031c964401380265934116d375145d045606a80d30126024497540838aa6114a009d375002501068fc84628027594c51a83dd00c6034c049808d01060244014808f0d3639644ad9361132639fc4c4929907da391c70d8ebf1cb63a7408a839d08323a3c13c82831d563a0c020820b05d6004c403822c9d57024474e808d1c360ab411f8eab05d224da73fc69b14525944b0f4e599452005c0488029011e0e1cb2a94152ca2264c496825904523a0c72c83d51cfd59561c38a29002e00a44c483ad136a5244b2a8993125a09641f682291d055956a488e710071594e34d8ea0aca309d434a964f8f060e8ab0fc92d0d76275a81dc091011e40ea74dce171cfe0bb474d4ea18c7a587a1eed37507b9397e4c483b112b50f760478e5f01223a8400f802b002e3af41ee83d5132559369ba964b94521a844eb564982da39ba7c6c7171f19591e38b8662ac8b1c548dc5323888a4c8c7e8564399fa175c5425435a86a175c2e88d12ac830244049804481ff03fc059563f847e0c0a45dc6b311750b763f0902f00ae0b72b1ec6990fa61bfab1dca590bb2296ab1cd13b0c9d58de25a86feac6b1a6437154558a0a4a6a5cfd13b23a12da6104828904cd132e56e8c1f044e2da2112d455173e08945a541018996040427a8530a39707e43144ac3a396192a058c0b1158558ce14082c0ac631ce4042562f8c064b92b16c5cd1ad158ae39d876ea37b03e48de56298e1e18f438042dd85ba0b8412b56278e7a1c02b12c34d0611588e2b987d2ac430dcc913561f8e7a1a428e0c01b238102de02880b6ac3b1c648da42438486586e38c8664ac3311142aa556faade00cab0bc7bf0f7a1034205922f8a0e48ba302c6050f7d218e39e869281f7105c25888630879012602480faac2b3ebc2da961380b2155283cc63d20f1584638b866a8a6b1a7438f87990a69583e39685f0aa270e64a894dd981220ca4ac14dcd9bb2164c6e65513863609a2a36c2e507a60b8a197c67306360cba698d513158200ca661cd3119860fb462c537f89e24dfa813c4f708f13cce13a82c29e4f10d432541af8dc21eb20d5c627021618a20d3c1af0356069c79941af9e4e06bc8134b5396a63c0247dc8f911f623dca3688f49ef30acc2044b539f0606a47bc41959dfe3bdc78084f10412105423f81948d831b04b07961116aa1a945a94b79ac262ebc1128b78ac2708a41138b60ac231a7c3588b58ac1f1ab435c86bf1bed1b063608b2916ae1acc5ae46c18d8235f4b06c6bb1bf51b0636086a8ac1728a449b822b12b55826071802904f1581e0b68181030a393ab02c02d0289580e0158450ac031c2c3d755ff843a0b8a787c4ff1e1d57f6342827aabf720a419a52898f5e133c94495f9821a14c2afbc0cb01be14c2afac4891ecd57ce00c91beabe300bc00c95ef8e1a1c2c22855ed83c2058297dc17903c61fc497d51bd862646f485050bf84160b9c85f55eb9df63bd40968ef8a37f00bc22840e99dfa3bbc7788ef701d23be284ac089061a0b9c8df484b873a42523efc84b0fbd57a6083807eabcf1c3c8dc55e5842e0c9c13c5483a90607640dc5567823e559a919c16102be032c91955e389fa108c23d55df84aa4a9caedc37300ae0e42aebc6711f76204c44a86c8a4c319cc9308462aba33814231825d801a004412e4a8783d6079c54355b78e1656daae6c6352ba15696279872aa993488c1605391822e057a9bcc32b04fd430e9c88ea28a3b138428e4b9b86ea1e1a560c63f08de1a5255fc1412349166e2cd8b9a957b1e3c8614abb8e1a46e2528c71f2bbd22ee28a843511071d5c441864a90630e64acd83d190620f42058ca43151602c445d93e5157e29443868a9e94a32af4205832d0e3e1c2c55d86330d3a1d64452888114a2192a45dca4315164f94058870b14862a2c0588a9526ee1c3454f8ac1157e2aec35887910a2a22ec9bc875a91771ac445388bb0b661e9252fc2bb0815294621a8a9481632a2c52895d714be290c058840aa6a31ac421b85a70ca644ec9d240b18162091c55d8223065a0aec1ac82ad157e1ea456093512bc6576a9a8d351157a1ac49cf88a5110219343188692a6a31c7c8e88883273d481e1cc9206904309d41d440b18e3a091c55d823f048a088c54a95cd2bca2af49bb8ac10f224f9455f94c91042032c06f853301624d4419684092b4a076415883a92bb54d46af39350ab4b032c9bb8ac12a560efc13a8a7290434ddc56095cd0e3a16cc41093a50812569445f482191e225dcac185b3274a22e4440873f0ca62084af3c42f086a137454f55e5abca4f9455f55e5ab9a577e4c7904cabaf294454595df2bad578e38e871f157a09d4af0c63d0d25577e52195dd8816576615d87a894a32a2c5218a511582576452f92e12bb7))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac42a91c50206335c27185071e12185c7b98efb22b601dc77a828305663ed677b8fa7ab363bf27b9c0f90eaa14827b0c1931e1a1d5466b80f91ec2141c2808f091e06158428e91572b713d860c98f0d0eaa004c0818cd700ca03e42718f6110aa47e48e2886b0a423dc630b8f0903b6038c185832906563be477b820d0ce60a441324f61882a040c66b84e32b7a3f0c2318eef0abe19cc0ec899106563bda7a5c45f1dfe10540c98f0b11324d0266bc48908fa3834667c45f1dfd22666678cd71c1920960458f0301123be40c9881f8dfa3c322f4c48909e2227c932846719a23c0c2f488991e110cee1868089215e0b9c40f91ff107e209492089b107d20cea798c0e12b7e033c27b84f509f63c047818f0d213a3bec7988f0b056e40c2798c4191dea1d4414e92a51e4719bc77f8a35090242b478bd3ed0d913c4e04493009e1f0e6477e4ebf85220a141478f0b1dea383475587c31e093aae0c98f0b1d3a46447064e9d81f20c741478e8f89124dfa73ac4c71dfd062e000800b0315287e33681db0a0601ac34786831dee3c2c18782910026287c3ee80e31e0a040c70684a11d0639d47814e838116138493b4e758a06076c03586831e16004c50f80e3020638343e9857f1cbf05c47774a1f8d063c2c3478ef7052219b419487371dfa3be48fd9213104e20347828755143d371670187ae9133138c6e2889910be47e443384632522105425e8f0f1dfd3716189875309c61c9266acef1039a3bf2668c00d06261d4c07c84e300c61fac8c6886f19a1064e3a9831301f2121c271819310be219c66a4d959df61d4c14180f90912335c7858d2d1052287c77e4d2d90aa1f54856800700e5335e18980f9050612249bf8ef70ea6138c1588ef5007601cc3eb886f19ab4a44668c5d50a41333e1898753050603e415b82bd1dee3bd433a95ad1f7611f49098eff104e117c3d3c33d080a3bca394c31f09ce11cc23a855f0afe15dc3368f091e0e1ecc0ea872920b621dc44d45f79e1a041c40e84f7228a157c2bf85770cda3c2478384f31dfa0c7c3d981d50e52226c43b85f70c2614cc3d38fe5188d330e33a841509e211a2660c55f0afe4e04784853309e61ecc0ea9268996b4a342c44cb199623b3c2449106996311f42418ee2988f37142d9954098870e3c8d28c4180ae051a61dc5d11b292fce5f983c9078233da5f9cbbd079a2fca5c4c715069e58fa5bfccc319ae0f846584b7d995e34b41f08cd496f72dec62b83ed19812dee1f383e318812dde66183e707c6310a5b6c56f0f0d2d4e5a98b6f16fa0fb45c44b5396da2dec1f08b7e8af315e48d74a25944a09fa569cad31cea05c47e34ad3830e4bf2519cc47196928be51782eb05ce3c5a517cf1305d23f3a512d335059528760ac858294231a3c9064a0f830205c47df4a0ba2be3e82261ca0b1f4e130c7824a0b898a12fc7814a0986221f924fbc0f31f6a14724f5c159074927a6271861b090a14824efc01d08e927762ff92e490d312fc28e886910c212c24ecc3971169147625f851c93a71dfc1d349cd809e01da4dad29525060c1a4d8c3190e4d262639695e092c7258c83982ab1cf9258e14f82a11d31255e5d68b770456328a4a2c3e7187524fe6478ccf07c2341a494ccd119320f8468848f795a6502c58947f18fe24bec7b048f1891211f476848ef89264442473c141291900de06980c7058e00dc16440998786250a009d6410025007e38b88f68027007c00980990d6e1ac44e940998026007c51286bd1399007e04c893f003e0234015801700522514478907511de173c2e588e691e3253c49485cb1e5e2542473c8e71e5e23c24a2c5d70ba23c947978a0891ef1114aba409991ee0264009893f12ae1af44a1493f8792004a496c92d13be172c4ee492d8b9e175450448f78132004c47b88f49253253c2e7894491ef23dc7fc8017005202647b9825b00261a6c494892d0d861adc490492d8026273435c890c9253031c00b957291ef02647fc801306b223dc35c83c912a523de1e488fe91eb0f341e4893e8133026406880c7040607f4a46814111ea3cbc47948f58132004c47a83cd002626a435889b091eb0344063809903fa52340a0878f08b623cea4289eb0b9e276204cc96306e6258c8d280d1018e02640ff81411f6623cc3898d8291e7258c8d280d1018e02640ff814111e6004c47a86b1141e17344fb48f5941617344f848f392c6573c49487111f6502664b1809925c21e3c7d988f511e6573c388892891e7005c01488f304ad23d600b928b074523ce0fc80c70d3623cc389952b04ea3c9447a48f3802623dc3588a0b0ba223ca47bca0f0ba223da47ac01311ea1a7c4794929802624b449486bd121924b61e780128133004c7b985e5013224b24b1d03b002600e41168f730bca24b649689210d7e2892496cf31002523661e689628ffb05741d24013a6ea28449ba80130b962872168c08d01221ff201bc23f06c9004e00980d500561a6c01b959108e500de01b8f2f13d2173c50842cf8e1e236201bca332c823a0a009cb53125a004c9ba8373236600dcb258a2e845b40ec04c8038802708b49ba80d316a600dc0148281125a004c036869b058e091cb25422d845a00de34d87a9006d072e04980911ee1039e3c18690806f1a6c009892d16a6594481d808d012200dc11f870f060d) (ReplayFast.packedGroup 6 0x3bc41cf88990fe620f441491c51c463bd4108915b1df60a341ff826907f20fcc33687b107a61d2c171874d05ca0cda44cca070abe459400e9460904b040c8ac8ef50506566c407917d101647fc15f8efb0732226478691691df20244194918b01be075c0ec882521523bc28c5c3290122040c0328dd91e0a0a140715169820645648578ef4a2bb48d477751579cea14c2394cf0d0ea6139c07c866d061603842af87291dde017c0e881551dee0c9c77c92810e4b21e4392415583a2017c1cf815510a2478c909800f04d50556004800b02a91ca62378728a2ab0224106902d20423bd4141828f0a22383286bc75327254356105831505120992863d1cd00e542de0ad8eee8af3157c2b28578a153281c77750a5830e3c1a84ec57f1e1141ce2729154a06b1a1c8558474a063019408280e29fd712242468f050c3e3c1a7f2c089062e21427dfc50f218d259e0c38fe48f9b118c856866d0ce63c3477b82b3214a550a324c45f1dfe18847df8f0102063fac782847d09c61054031916500fe42c400c82831dea491c0888eef1e16226499682b71e1a3bec77b864901f22b3c1ce8efd075211844b381d10f993faeaa4915d281a4c827dfd0910ae64cac9bb85c29f6b018c270808b01ee3ed423e84850d923bfc7838f0901023bec5678fcf10a221f48fc92131f7d3f3e0e081c503863bbc7788575023e05727dac0f703c6018c270808b265a3bec5678fb510a207140e18eef1f9e3bc27f2d2471e0d3f3e0df93a29f8f07840ae4fc3838e3bf27dacfb523223bd27dac32d2426078c7da8405053210245834fbf89c2022c8c88ef51f863c047df8fb50c263ec403f8eff0196033c23e918b2b713f0e848866d0d0e4faa7dfd1911dea13844338fb51f623bfc8af847d0a353ed614182b71f691b2604584871e1611f477f80811df62b3c66b8ef301ee138c03181c9245647143644acf86160c3418783131df23bdc7868217056e57f2364c47d1dfe121c785804f00fa464414182b71f6a3bd2142c28504120c3c271806301f2033c28385011e123c0c04586c91de6072430c887d10ce2b3c23e932f1dfd2b3e271851b265e457a364c08b09c6018c66b86c910aa47e48e2885104c6074c0e783971dde10c477846c988321b2423186731e15282666b80631df603e414d803b00e61f448e991d714123bdc18782091d3a098c78683970a0e14047848f03248a56e40e981cf0abe3bbc84b8ef09413335c77d80f9053600ec03987d710de1f5441487d123a6137c567866d1ef63c3428385011e123c0c04595b90abe159477795671de23bf40e68a089ef73bec14d80f9062636543a9929506720b9c77c4acf89be03e49328f030a023c343a985e98bd214822bcc1631ddd0866701801b0062086c10c8f7b042e088c0678103020e041477d8301042e3be41738f071e0a3bcc30d80311c0611cc23a85790d0e18b4785829d159d3dee5b68473019e01da7b8c20f055e09ea7b0c1d11df9356644c8f0d02060cac34282b7215122666ac88991df5356615f93409133040c9978eff082a35648a1807711323c126acc103265e3bfc6ac804d1dea330c77b82b700fd330e1428cc30cea21548e28fba9e974cb477d4d598206157c6ac8eef1ec24cbc20a8efe9ab315946ac8f09265a13e477d8f4b1e093d8608181d902ba00648a180771e0a226415f8efa8d93106427495b908c6192478686751dee0adc9a046498abe19246ac8eef03b21b226acc55f0ac615947838f090c4245a2364c10302ba559c0b0899100323bc41cb832506520cac8a180771df63bf477c8ef71e0a0a0c07c820d00f119262af80df0a0e3c242b28eef02ba00648b24111882a335c271801302221b143248efb01f21d546ac86731dee0cac3648461104a1404781851d1ef64cfa412c10300ca4a6c0718eef03b64fd2364c649008e10544278847267e3c0c42b87d710aa224c66b8f171c1a044436285011df61d5441286c89e2f03cc03948258cde3c343398ef7065601a442b87d723f2004c271806301f21a244128e0d0206038c0e088511b9b0c4477e4d599e2e118a362c11108be3bfc20a869b0206335c271915b1dea28d402382a124c23bdc15993f100ee3f6400d95430cda4fe42318adf10aa0f24a65411188be3bfc20a8f0d03261d3c77d915b1ab23bd204ec10300ca027477f84151ec21b1477d804d1dea0444786874f1ab30a847914111946a3bd477f841508b2162c34d801319ae138c192922f1e121584230884f108e4cfc78185010df24a6c33385871ab102760098103009e1b14006801108323c0c04e81110a0237343398ef706564a6c0ba8eee9b9b040c66b806509c6119c2af85630ac23bbc78481d900fa559c4c8922f05063bc41958efb1dfa073477b80f920410276027858b0d36335c27184591e1a064c3378efb0f460274233855f0ac63bbc0ec807d02ba1eb415981230aae1a5c6e6409d8e9e19bc081885511264acc04e46c599ae3dc478681930cde42b43a78efb10aa224c04e87a305060a5415086c51dee3bd432388a9041e56827b8c10319ae138c088846308c219cc2af85630ac23bdc7778f090656076428389908223004c0818cd700ca138c429885523f245f48e2886b1f7e044477d8f711ee504460818065064a48bc071929b1e123bf40eb8eef02220e6c8c74fbfa3f2)) (q (ReplayFast.packedGroup 6 0xa8414c88919e963c2a3fbc7f7100a0a0c423c0cb00fd20961538efa902f0764408c1851de520260c08ef303b2397a3fbceef03b20cda3f9c4f109e613b47808f092c463c0a3f7c56508cd1f7617883628f9b1d4419e47a3863e3bf2365d2151dfd1b1e03b8e0c8d8b141423d456380263bf4188831f0ac5192618683190ac73bec786810d09f649c22b0c0f91ddd12be13c802d02bd117e941843d853e3bd2218c10925350cbe271803b09423c5c3eb886f01e60cbc786874f25090cbe271803b09423c5c3e891d30a02141c7818f09083256e42b2855f1dde037c01d84a11e2e1f4442287f702ba559c0878ef11dfa07342e481910bba12ba169c2830a160adc15a82b10d0a383477d8ef500760b4c78084891e2e1f443ea9217106a20a419783f594120cde0c08ef2865f38344048efb06561d2c3d890af1df207941cb8efd07fe0c441fa833507a60b943f442d380761a1428585050c163bfc24a8f170fa2485c42290af1df21bf478184c309c2099e20b84b084631d3c3a98f0b056a3bea105ceff082a3c8a088c2b3056e3bec0c98f0a8207121c7b940f9801e011e0b68ef2801f040c4128f0b00123bf40078f0101f24d041578ef502223c14023845f1dfe28d4240820b1e0e3cc431291710a5e0064b08881118d20e6c777420b808e040c0ba915c808f117c004934104e2003c78080f9104a3c2c1578ef502223c141598efb0026019477f8415008e3bbc0ec87f2808f00249a082af1dea3bfc023800f1e0210544128f0b090228d403280f902223c1400982710fba3c242778efd03aa0e5c1598efb07fe0c4408181750aca3c1c2308625109e214c423883b087a0fe425e87b30a5e13ec786400f801e03e614188251e16040c15080e98a223bd2007c009001e4aac77d400f8206209478580130012003c0748f0d08be3bf43a8820b26820ffc07c420b9e163c343a88311065a3bfc26f850309ee13f47848f050ee63c0c26b84c303aa124c04589e521ad03e600482af1dea3bf418881d9104a3c2c009810300ca038cadd82711df210c4173820b1de20cdc3f782d281d30caca2a400f9dde003c9a0409d99824512007c0091dfa0acc77d839b046100264128f0b02063bdc9a082830d8e0274783845f0c923c240078f01113245948588ef9003a00d477a8a35041a4b8ca30866d0aee47ec777880b100608bc1738efb073a0022007c09d1e0e1924784845f1dfe1b1c9a082831dee20947858013020601943398481082a13bc231885523f2471443591fb1df20ca40078eef03b24a6cac185011e0a3c0c3628efb01f21d5428e400f9dee4d0414188251e1619cc04e8f0708be3bfc24084150c923c24277846310aa4714429917d073a099c007918e813b1b1c9a082831dee209478580130206019422f8eff092e027478284fb0d963c0420a80e91df20ca477e87dd25363c2477784ef073e0cba074cef7104a3c2c3658f010ce61b1c04e8f0508be3bfc24b93410506004c081806501d2037477e856323f63bbc409885726be157c2b081612ace3c241cb8ef125b20ff495b4563873e419c40988570ac64d7a074c2cd09f603a4ac1409d8d8e4d041418ef7104a3c2c009810300ca0274780850511323be43d180e301d34a6c0eb80e88f471b1c9a082831dee209478583251dfa3bec07c8755073240948c490668d971b1c2829341104a3c2c009810302ea3bbc94d90b1064a0b0a363c45f104a3c2c77b8f0d0ce24d041418eff0d961b1c78384970f461b3444891d72a263bf2363cf0d0d963bfc4128f0b1dee19c49a082830a1a3bd451a89db1f76124c4098f05112a189436387a126411b2e77f88251e163bdc33893410506040c3a6874f0ea23c1477d82b91dea28d47dd881310ae22543658f070c921894784881709e63c0424084150f991b2e24b87a30d95276e77a8a352bad20964ed8f01104a3bf24edc10313b63bdc15b90351983007403b49db8206276c7869345140f00748b149dba6823bf415f8efb0732276c7778231846205d478349db8206456477a934105063bf4acd9213104e0afc77d83ff21423c1427b880f10ee07649219163003a3302412cd591dee20949a041118222333a3f9d5831e1a1d44791400988be456c99693f91dfa117c8ad932d1e1628d477a82a11dfe04140a787f31e0200248b2807f0abe007415987d3103a0ea426b84c318f51fce9968f0b08be3bfc27784150d8a1204782832f2bd20acc77b4009a65a3c2c8ad8ef505420414004807f0fe60acc8e2934f1ded212624d883988ea106c77f4231846220160b88e0c84630ffc188832d03a2040c324845f2162458c03f8f091dfe3bd400b801d046220e485483f901be1ecc23a8f0d0d061a3c161423185064794909884900124d3c2af8ef70fa6207415b8f031e0a3c2c20b933e801301ac0e8805f140e276c778816d02e2043c0048003001e3bcc706864908be075c0818f09216201fc77a8283046220e441e880524264d3c77b82b705663c2c77d8a35062208bc1738ef92b76137c27b922b01f23c12118c1711c1a05b4779810300fe0a0c8b1801d21623bd40eb808f03a242a477d82b3057e3bdc785831b146a08c41e083f307a6068a854c06b065a0c441ff83f90f663c3428292e3268a038c13982c291331414081806501220ca477e80e325360c6c0e081d71dde) (q (ReplayFast.packedGroup 6 0x3c34061828101f23bbc09081230c9103e607c8804862f3bcc0b58e0c81871e8c78683171e02011c061810f004e0024701839706fe0c7c33686850d161cf439f86491e1622c40918eef0c223c248c787db0fea3c0c42b86fd0fde3be424383191e090c7e3d18f0d008e0c2c016827b0e4a002494182b3056a3bd47068f0b0bee158c782431791223bf41bf8047005e380c18f83171e1a3be434786fb11621b12448c047005a43443d18f0c903312243648e0c902f1f6c77747259b9a3bea324c68b0f0d0c6632483151ded09ae10d8217006211d427e870680bf00b400490b709ce03cc336805f1ec209ac77b82170d0e3be4785808906321d3c392922a84d73d840148023001209ac044808b1df23c0c19084fd2062038c7068109206909ae18e805f09ce03cc103885124260e74135480989ce13c42768f051e023c0c04988a08bef0a0c00482b51e16004c2fb8803a4e21cae08483368bef14141978f0080f30184106808901e60a4c1cc807920ce3bc4909923d1fca3c240e88eef023e259a0c7c321031d117e14795b080f7141400483252062005c009807b1e1506560098f0a810303cc77b8f0104123edc409886f001e3bcc0ca89e90ea61d3c77d80811e150fc6086917a87bb0c9490f431b857e0acc34b42d585aa0b5e0ea8efc85ab122407984f100c60c64044887d0fa20b5416b86751dee4a0c77a803b08be01ca16bc089063213c416a806301e648ac8e287eb10ae122400487c70fde119c777855f08be3bdc4ec816085ab018c07987eb10ae1224004866d0f8e1fbc23382831dde157c0ae816106fe048c14f94bd1dea46949b741e186460ad41b182e509c613fc0b78f0324ca213c42a91ff10f2078477c831922561cac16b83f11df9078627f8f0324ca215c3eb848901e60bc477a803b03c10a2e77c820703bb0c6416a416f81e60024336816f1c1a12240ee8ef706460ad49419295130209ec1b18ef51df2141c10382e500763c3418c82d5103248440f0c29f00e507760b78e0d09c603cc03180090cea3c3428383251dfa070493e80e31df2023c10692191de107060338e5e82df002400782bf1de60f747da8f0309fe49c48188ef7064a19d478640f780120c2c18990311df502fe14582911dea456c77d4009817e3c240f08eef101238340078ef300123c0406f80cb02de458c783801d23a902fe4048e0d01ee200c78280f300123c042fb8ef70382037c06584e52162458c77a801d009e11d477f866d092602fc816889081ef200c78280f709c23c0c2728f0900123c040ee96231e0d07764018f0501ee139478481e11dde076c0b78ef281ef3bf44018f0501e641cc07b8e0d00123c0406f80cb03ba3bbc18d8577140e11ca18dc8171e0d07762fb8ef710063c1407980bf03820c6c0048f01073e05548a0855f0506225205fc8031e0a03cc0048f010bee3bdc06f808b010e02fc7818ef1084607747778efd02aa157c23940f7934a3bcc07b80871de207740b58eee81ef17dc77b914510063c1407990730bee3bdc0e0927881e703cc07b8d58a0e719b48398e0d00123c0406f80cb140e11d2839c66d00123c042fb8ef70382037c83984752082106c7818eff011600f414987e4a0e717dc023d1451ded00262fb8ef700123bbc77e831b10063c140ec8ef301ee011c706848909c645c433a90731e1945c61499002a0e7200c78280091dde076477980f703ba3bc404381c10bee3bdc0308efd0636078478480471c1a1224839874d01be037433687bf0e95011e2fb8ef700c2200c78280091dde076477980f709c60774778808703823bf418d8851242647e4065804722c60e5c02792331dfe157c45ec47d2475011e2fb8ef7019642c403f8ef505064d3a004c009008d211e07c8e0c8013200c78284e30bee3bdc00481d703b638347788f091dfa03cc2b288bc900717dc77b91711e160a5440188471df6202470685f71dee456c7d38ef490072024706800f1de6200c8bec16d1ddd200e2fb8ef71dfa0c6c0ee8ef1101238344238efb22b63bd4104880f1076202c40191711e16003c77981c1019603749529163073210048708a35003600d41f98ef928da08ba423c5f7101238348b8917d108e0cb4161517d819642c28b8c8091c1a003c77985f71dee380c8be8efb061e03d48b8517d8196037415f876b06c644e4afb5171901238343e18ef5001e3bcc2fb8ef702da3bbc0ee81e122e23bf47788f092426021c91e916989de45a478051718bee3bdc77e83991c4545a627984eb22cb3c3478184232689063e178818ea2bb1d8c299514586363bf2854d23d1df940d60b58ef28bef17dc77989a5801e07643fbce5f1c1917de42381c103c6060470682b7056605b47858efb1dde101407a81dd03c23bf42048ef11e12021c2fb8f0509ca18643aa95990c5626922fbc847030238340b68eef05663bec15b8f0b055e1fdc06592a522c6007481a8f0d0ea2082c2fb8f00a06b211c0c08e0d055e0adc78592a5146a3bfc0c28f0702da3bbc15981e308123bec20290351e0212049b38ce4a06b1a3c2bb90269e63037c06585329e4703d40788d599de6003c7064ccf8e9a14ca660c8c31df91f3618987cc93cb3bfc8a68f009133170c7834847908e22624edc68704f522664048e0c912b037c065932900ed1fde14180cb0fee383403b804d1dea) (ReplayFast.packedGroup 6 0x3c8c77d83dd1e1a22840718f0109ea0c7c20c8f028beb004c7918efb01e63c1405d80e5001201a419182b324e20f7494b88a11c1a13d47868f091e023c0c3d9866f08320c7c42a88792b4912ce1ff87cc87ef068c77843e982ba3bba18fc48f21590c6e00480692b763be43ea88290fa2217c02e801301c649c41958efb1e1a3bf479182a90ea213b470087cd07d226c212ec10d07b9047e0238029002e00ac04980131e063c2c2748f010d063eb2023c0471dde047c42342318cea3afc0f4ce0504ba11a20e7c4f9264d073627b8f0483170e7477b411f808e397a061c0c300e503d6147845f0187001413140bd852e062c8a0408781e211d2023c0bd010e3c341928efb06563bdc1468efd06523be495480bd010e3c341958ef7023e3bc477e83291df20f5410680470461021e05e80871df60c841918efd1df23bdc061880b01ea19b41cc89ee81eb030c40580bd010e3bec1918ef71dfa0c8477c80f51e020e6445a40f5817a038496040c3823e3bc405e80871df63bf41908ef907aa0c8c77b820d008e07a2043c0bd01c2048c090802f005a380c0618ef7010e3c0407a80f108f6055c13e40f5810e3c040618ef7017a0384017827308e9021e0618ef7039a3834152805d023e3bc405e8efd064e3be41ea8f2301ea021c02384f1245620a418d83ff1e4642fc3e681ce8637047c77880bd01863bdc77e83271df20f5407a8f23010e011c0e68e0d00ba13c43f3883b02420a941ef832d07fe0fdc8de8b030f621ecc7828409228e3c220e6c11f1de202f40618ef71dfa0c9c77c83d502420f7c066801925663bf40078ef308063c8c19690bf1dea0abc2048b02818702f4066801901860a0c14786c681873c8c07a80bd01c2047c7788087005e030c78484f3039a383418d8f0124a23c8c9a18efc86373c8c33a902d1dea3aac18cd29d1e09073607a8061023e3bc4043804710a247e491591c50012073478086751f6e4504008839708d2157c0b041cd81ea047c7788087008e02f40708123024200bc0048e03038644f49218f0b0aee128c78341c3a4ee1f94336810f807a20e2061c02f021e139c2788f0501863c02087cf231dfa03d408f8ef1010e02f4070802f23da3c0433a934281eb047c66a40c38afe207205ecefd01863bdc030811f1de2021c02381cd017a03d408784df0a0a141c28087eb1e023c2478188650b922302087c0bd023e3bc40618ef7024604840138e03021e19b48118f0b0222070c023820d07aa47ec118c80b03d347fc16c411180120a4414b8efb20623832087c02f017a03d408f8ef101863bdc0908123021e018470187870df604420e1d4771df10446a9b8ef8821f380c088810f1e1104467018111032315fc36241119e0213a478186f90f0d043e2778f0107d64b8a07ac021004e002407280f301c613ec78240bd823e3bc40e680c31dee011c0878021004e002478680f501ca03cc0718f0509ee13e47808f090cea1ecc05e889b2b4902f60798f0509f23c2427a8f030b9202f48ed8877032217d40d2861303d2461477940f59e1a047c77881cd01863bdc0308087008e03d4088922b0fce21448e2887723f2070c2af82311e0219d4234801124f508c62af811f1de20734017857f0aee3c2478387b320b64bd478241c3823e3bc40438047039a030c77b8061022248ac43c802f03863c24118867508ee3c02118c7b3008e56920e1c0c31dee018408f8ef1010e011c0e681112456471401792dd1e0219d41cc93431c463afc1498ef51df6456c70641118242047c27984f109da3c247808f032326578a07ac1230242380c31e87868187048c0908e030f0e18f407a8f0101863bf40ab811f1de2008401380090222039407980e31e0a13d427d84f91e063c3478487bb0b921ecc6f38dd4822300b413d828301ea3c04031811f1de2030c77e81cd0242048c7018787072e021c02381111e1a070c78284e3245620f411883ff08023bec77992830566335c77a8e0d00761f92118d0690df63be20e1c11f1de2030c1cb8efd01ea3c04016827b02223c3401080270012560c27d8ef301c6041c0c08e0c82230a0c03181cd010e011c0108027005a0024278922b0fce20f441491db10ee044478281c301c643cc0868ef31df6476420087c505ca41a41e982e31df1070e78284f1039a043c27a84f91e063c242e487b324be0642088c4f1050604447068d9509120ad43e3866f1e1503d608f8ef101863bf40e681210246380c3c38157072e021c023802f005a1a3413d86c52bc611ec7868f0309be13dc2818f051e121eec07982310b921ecc5098deb24562aa441e8ded079a0fe2061c123024200b4701828101863c04078c68d0f0d030e7018123024200b414086491e1a19b413c811f1de2011c18c80f51c1a030c27880f301e23c1477d84f509f20ad47818f091e1610642e4848f08c6213c43084b28187380c32480f51c1a0a0c06140f59e1a13c403184590506021c007831b056e3bcc77d8f0b0386101407a922b10521f3218cce030246048401682810c923c3413c8021004e002407183191c1a04440838f048633009c010800901c603940918121005a0a0413c8283023e3bc402380c2839f3c2c07cc2b11de9030e70186491e1a13c43368087001205843c386811e16123c3e381cf1e1215d48524047805a380c18580470f46)))) (q (q (ReplayFast.packedGroup 6 0x3c2427c8fcf0a063c140408f0686333c2c77b86710e3a022c1aa8f0309fa1a5a0f6c1031df60acc77b8283080a3c2c0078ef306160c941908f0d1dfa3be433881c71e261fcc0c2410382063c1408390b1080a3c2c18c8f0d0ea2004c03281031e0a041c00481ed09ee038c79182831dea200477b95bb007e3be2400c4051e161d44185800f1de619c410482652426209c6604319880a3c2c009806502063c14083800903da13dc071832d06560c6416141ed82063c140838f23050610147858013001e3bcc032804700123c0440c884d11223c3427d80e306560ca477b8ef91dfa022410691fb0806071c810880f09de200478481ed034a4e148708ef091233c040818f0505061014785875106324a94105431982060c62426c1031e0a3c047918283080a3c2c0078ef303d64a9477f8481082a224478687cd109a42b2448c4051e16003c77981eb0c2620640838f230026019400484fb01c60c2c19583291dee3be48fd9213104e333c19e4819820e1014785801300ca0024339866f1dee3c34195921e8207003c779810322f920464148cc08207003c77984051e161d54141861b1dfa230c40c882b1e0221bc27181028f4f3c8c00787a68f870c3c27184870ce63dcc43591f9242648a22b0c10500fd10162b0869b10be157c2028f050f860cd477a8f0d10223c1c2bb932d2bd24a947808efb056e3bfc6618ef69023003c4084405801e3bcc7e184051e95219e28083252061217e023800902b9101600784051e0220667798047001205742bb8185830a3c1a202c00f1de63ed4781804710323bfc032804f1e8e138c03180f30012380c202885f090a3c1c8c88fb102ba3bd41418571212a087477c485f801e3bcc7da8f0310323bfc20e84e300c6186c56780f311220034668887d1e1a219c280851b097a12ea30dc00f1de6011c30c861b10bd22460078ef31f6a3c0c02388191dfe013c20e84e300c62b3c004889123f24974230489181e6011c004886b10a2146c4e48185097a057493a8f069033138c0318acf001e3bcc0798047001211f420a919102ba056c77a855f072e118442a91f9238a214420282991c46265c4858f791ded1b26271847d22950a160078ef309c614042838f031e123ed436486191ee63c2a061cf011dee030c77a8209050a3c3474e8fb71c1a484c00788271de6101485040c3861e018c07984df019e011c0048eab1e1a14042838f031e12022c20c881911225744915887d10a219cc8e287d123f23c2c2308579072e030c8ac8e0c9123011c00481c903a63bcc777800f0d8a3834adc885510ae47143eb883d01850a16187832d0a023c0c2838f091032022c07984df050a383401d8a090fca21de0e48ef2842f3c342808f030a0e3c24045806301e6137c10782171dea3be418682d72456492485747db9df61d54285869b1e4614143b987db041e085c77a8ef9053a00fa3edc4fd1e06022c2818f090a0a3c343aa84df1e46011c13d828305ae09ac706800f1de610148de8f79135909ae250805d01160c4c26f90d70fca457c01a841b22ed06561338f0909ca03cc9418ef50076065428284fd1e1a3c0c1358f0b09420a8c3a7807313ee1f5c77f886f0836148430b8f0708ee11ee2bb8e5e84d70ad413589da832b1cac004819484cf0024281826706461cac0cac8030fb60652133d0910a063bec133847b0afe05ca133d0911e0e127c07980310826106c2118eff1e06138413382832a863c343a9886884cf106c77f803d08463c0c8488f07093e140c079826700e5200e004880290c30aac14f8f0b1dea1a14941485f9e0e491c7844847861e011c0049211242603d40b9883d872e056a41cc41b1e463dcc2908f0b0ea64d1478642678fa22114270860b1dfe457c1334805891a12644f247f5a29a3bfa3e2c03b06263c8c9bf80731dee1f44034921700120c4c857937f1df256ec77b44d18d06182c9a286e3084e1c2c33443f186561a144c0433587e23c2c285833521e6041c19b8e0c866b3bec3af84fb0012134478387f5100a038c0488ef9066a3bdc34291610f892016032806702e6383219ac28d1e0e201419a84051de6003c3f348059e1e419a19ac28d061e3c8c19a47f59e460c2c194832b1dfa3be477b839907fe0a348338335a426209c19a82e71dea1f0c3f3c1871c1913463af84fb0a6614c477d8f230012187c3128f091de645a40e48405100a3bdc030828d0fea19b441c87e706523bf477c839909a23f923f3c7e701c520e603280670fed201677d8f23001201a41958685130256ec15882832bd51fd6791800922aa060477c8e0d01220ca403280e287e33c2c3af84fb021a0fc470687ef8a66061c7838625066d1f9eb2092bb0b761b8a3edc2b513011f16b2086e28e4b0e5c3b582b527321b1e77e83fd249d1b16023800924b91a2e70680ef1de63c8c77d80f31e0a0394023800901c20c9419183211e1a3bdc77c8671052e47ec40988570d163c04247831f2496106420a855f1e063bfc0ae84c702e61894297468b9c1a3c8c77d83231dee0a5c1928f0d0ce20c8477c91fb101e20ec77e8e5f0beb011c004815d02b615fc1cb8f090f66285446483f787a60fda1eece0d01de3bcc2fa8ef700263c8c77d80f31e0a0394141800900ce0f7478686712a26204c42b85f7068a483c85245f7801203940798f050026) (ReplayFast.packedGroup 6 0x61c7838efd0ae20f7405cd1af04f502060078e0d00761ffc78184f500f70cbc782406380063c34009800f1c1a002418e804d24fa038c77c868b23f6475c3e880631e0213c40304063801e3834424800f1c1a043c039404d863a004c0078e0d0012038426f804d00c23c04450850309fa3c147848f0309420b5c7414061891e400a026c00f1c1a011c0048e5f0bee21548e2920b02b5000e0098009064a000c0714041801e383414b82a31dee4a0c77a40038012004c12e8f05001e38342808f030a0a3c0493288570fae47e404585071e12137c25080f321523bdc001886100e5000e0078e0d008e380c001803d00763bfc77a88a9041e3efc1cb83a1102d003e030866d001e010403d8efa80830184336804d1e0202042028f0b008202fc7824041801e0184336804d1e0202e478684051e16004c032800909c6121c3aa80f70656038c28082851e0621ac20c8040801f101478581051df60a9c2028f0b020a3bec0838f050eaa0134780848709c6003c77980631dde186c0748f7280c701840838f05020a3bec072866d009a3c042028f0b001e3bcc6e681c5090e138c03180bb23a621f4006846281771d5492d4061809a3c042028f0b0026003c77980611dee19cc05d80cd019e0394082810702223bec78287c3061e138c243861b1c4a574207bcef7009a02e478684051e16004c0328009052203dc07184fb01863c1207bc4051e160a440268f010ce602e4786800f1de60ca477c8efd23f6462446140bb809a3c042028f0b00c23bdc3398081001e3bcc03d8efb05223bf42018409162901ee0268f0101723c3404084051e16004c0078ef300ca002412e832510ce3c140718f0301e6138c243850708323c24231861923f221ac07b851a80c302e47868081001e3bcc19592952a863dc47e18ef900363bd403b8089009a3c0403184051e16039408281071df63c1418682e7053a138c904404d880a3c2c05c8f0d00f63bec03081071e0a1d540268ef5053a003c77980bb01d32044436404d809a101478580b91e1a01ec77d8061020e3c143aa80cd1ee23bdc1878291017621b441487a6817701342028f0b01723c3403d8efb00c2041c78287551e46141405d8474813b4274777404d880a3c2c05c8f0d00f63bec03081071e0a1d54791801300ca011c336868f1dee0c3c148809d104e20ac909886f04ca081c1048ef5009a00cc05dc41b08463bfc78184930a39027605c8f0d00f63bec2028f0b0d1e3bdc148830f00c2041c78287550f4d018605c8f0d00f63bec2828081080a3c2c009800f1de6019400480e306160cac1948ef71df23bf4148820d00c219b41329213104e46040744061801e3bcc05c8f0d1dfa071c1948ef9011201ec77d84051e160cac77b829100c20c2c7918081013a3c143aa88c3104e208c909887d20ce1384272839f1e063c247778423032102e604084051e1602e433686710cde3bdc78081851dea3dc406680ba830b101478580b90cde3c043388ef70cda02040c280cd043209ea0c2c4051e16020405c866d0cde3c0433880bb1ded040e1738338817701dc85589de813b041c04e40b981763c142028f0b01723c0404080bfa2923bfc24080812292041c2028f0b0a223bd451a82a116464fe459240bb81723c042028f0b03263bec082874f0102456c4e68ef50542082a05cc081080a3c2c05c80cf09ee13f47828f0301763bec05f915b139a3bfc26b915f27f228d42498d3e817f02e42028f0b01763bec0818081017e42ac77b4103801e3bcc2818f0909ee3c1430c8081020618ac5a6410389fa3c0c27b8f05019e02042028f0b22b6273451a84d722be4fe459940bb817213f4781808b001e3bcc2818f09039213dc7828619080a3c2c3a780f309be033c38e8081065a0c4c3b980bb1246147c07bc9cd22bd02ee0678081080a3c2c14e80e88173101478580b9104a02e42028f0b002600240829271017e3bda05cc4051e16004c00480b91dee02ec77d810524e102ee0078ef31dfa071c20180f71e0a139c05d40f7810257a205dc4051e161d44196871d01023c143b98927124646f205cc00f1de63f0c2028f0b002603dc05c8efb1e461d443d38061080a3c2c0098065008e209c41192131c0209947dd8f03040e3bd4211804d006502e62028f0b002603dc0328009020a49f477c8efd073247ec407883b008e002405c80bb11920fdc1fd40bba3f6202c8ff820d07c60b6205cc04700124adc1fb83f2810310147858013001e3bcc03280090506040c77d82b9020a0acc77a8ef7010202ec05c80f31e0a097478686711f76203c41d819d09ee22841a385331dfa0e6420083f90f663c2430f8184833b0a0c0818efb05723bd41598ef700121014785801300ca02040798f0504ba3c343388fbb101e20ec05c80bb020a003c779804703da49f477c8efd0732100495b83f31de20f4c0df819c83db3c0414181031df60ae477a82b31dee00242028f0b0026019404080f31e0a097478686711f76204c42b804709ea13e47818f09249a22cc2af83e88103040c77d82b31dee45142028f0b002600240818efb03da40c426f82b31dee0a0c0078ef300ca0204786825d00f6141c7828f011e12121c33981c92ba102062028f0b002600240818efb03da40c426f82b31dee018415c8ef50506003c77986711f76484c18c88510392)) (q (ReplayFast.packedGroup 6 0x3bd40878ef900f63c140078e0d09c204420b7c07b1e0a003c70684df022301e477e410f822201ec7828efb00be01ac0018f0b001e3834004927d01de4d3427e874d1dfe3c0c01e849513ed010603d8f051df6017c0358041001e3834004810e822301ec7828efb00be01ac02080031e16003c706800905060aec15a8ef51dee043e08787d123ae43547dd8ef91e1a141493e410f801e383401d804700123c5c24f808182e20204783407b9df6017c0018f0b001e38343b584f70fdd017e02080031e163c0402f807b066a1dac7868531021e12f4278800f1c1a371426484cf1e063bfc24184b124fe118a087c419082a455c78140fba27214c207bc4c70a6103ce0078e0d091a14cc3128f0680f7017c780804100123c1403d8f0301e63be4048927d24e23bdc0338eef001e38347b09145225503ce166807b1e063c04782805f00063c2c00480f31dee0ad486483f10e0d03ce020800f1c1a499442a91c5052647ea03dcf0500be002404992711dee3c040078e0d00f63c3419281c101c503be19087dc80f7003c706831d0526003c70680f31d1d017e00180411e02017c0708f0b001e383403d80ef256a0d8c3b38fb3053e0a4c77a8ef704aa3fec94140ef801e38346e282fb087901ee00180411e02017c785800f1c1a380c03d8f0501de4ad42808f0324ca215c3eb806300764a1c77a40ef89be3c040078e0d008201ec78280f309121f044dc800300be380c7868fb71dee03bc78184ff1e120b5477c8f110f5d03be26f8f010082003c706807b1e0a122407989b90f823c347db8ef700063c2c70184ad0a124b6c0f0407b8006010402f84df01c2036c06a8f0b001e383400483350ed64a5c27a8f0d06c63c24781807b007a00ec77f8ef50cbe0bec05ed1b90dd901ee172876b00f63bdc05e8ef5031e227477c40bd9f763db405e407b883201ec234884f10a647fc41d80ef20ae579414540ef85ae1e8c392407b8aca01ea05ec2e51f760824405822f23fe191c37681dd23720bcc77c405f81c2036c06a8f0b001e3834004828305760ad477a8ef70076017c7868fbb1026475c42b87d100c63c1494b84f51e123c0c459924d00f71b14777406389123c5a02fc00f1c1a00ec0238009066a141c7828f0901e61fb42448579072e017a020c0031e16003c0208ef700f60aec05e8f010cea018c786817d1c06381a05ec0031e1619b405e8f050ed613dc902914d204e14cc82084db25da1f2a05ec00f1c1a000c785807b05763bd401d828300823bdc33680bd09be140c27e85051e123c0c786831d01d23bfc20d847701de127c23d8f0681df022c079800f1c1a0b5c3f240e98a16125426184171e2e1f4442284b0817b003c70680031e1601ec15d8ef50076010477b82830cda182c77f84950179018e00180411dee01ec1a280631e0a003c7068f0b05763bd401d8283091202f678b87d123ae3e9a040cfe11ddd01ee0208ef70cda000c785807b01023c3433a8f01208202f4782876b240a45341c48360817b01ec70180bd06424cda05fc49f0c2e4b5c78b40bd81e6000c785807b01023c340208ef70cea3c0433690411e06003c70680bb1dfe182c070933b0e0502ee28584ed007a1254261841701f621a432391f081031d84192836680f7010477b866d00063c2c03d874d0ec21dac1a48f0d1e0a0c7433a8f0101e60024404800f1c1a017402690410a063c0c784808b1dfa1ecc0ea87eb107e1c9a03dc0411dee19b40018f0b00f64ad41b18f0d064219d478086e72082011203dc00300823bdc1a080631e0a0b943368f0b001e3834373864700f63c0433a848902de3c340408ef505e21efc8a9850100890206144820900763c5c11788070fa901ee0018f0b0cda1b9c0049041009a01ec2828f0c80f71c747cc404d80d6013407140638cda002419a8f0d0cea3c0427b88a1009b00ac23a40418cda000c78582b506464a0c94a80411e0a1dac1b183070e321b9a020c66d00063c2c15a92951df200240208f0d064626040318f01001e383486482d51e1205bc27f920080830ad495a870f1369000e0078e0d0012004c001866d0082013477b806910064a0c77a80631e0219bc786825d00f5018e191800f1c1a06540e6404d8006004c00486710ce63c3478083252171000e001800f1c1a01ac780848f139e000c035806900ce1a6c9b483a70099017e5b4803b218d0136001806b00d2003c7068f01091e3bdc03393651ddd000e0078e0d0556000c78680130d36003c706800900c6017c77b8697063a013493e80e31df21a2c04491fb1dfa203c909883b010217d4777817303a20e7c3f980bc8103003c706849b09463bfc78391e10fe648f4784405f80c6000c78680130d36003c7068047001249c426f805f1e02039c0408f0509ea13e42b18f031e1202ec0ad8e5e8177003c7068419063e214c41d808b091e0c8c701839704ea0b5c3e380ef1de61b1c99c4081801e38342478013008e380c07980811dea083c7df8eff0d9200f442b87d71e2d017e26f83230026011c00488a10a0611b42388f051e1202ec01a917704ee017a05dc00f1c1a0c8c009800911423c14250874f01e63c5c3ea87d7112621bc36685210f42184c30b889880c7004c0078e0d0012018c77b880306464a0c77a80bb01023c0445081951e0902ee0078e0d008e00247018e5f02ba) (q (ReplayFast.packedGroup 6 0xfc78087d3006a000c791803b1dee0c3c2af81551dde15dc030cf07009b003c3f34035801e383401a8173006a3bbc26f803f1e0201ac0078e0d00121fcc786804d1e1213942758f051e06479c820816b0e6e4b14779404d8fe63c3401a8eef018200fc78080031e46003c2b98317143e483201ac03f1e0201ac0078e0d000600ec77b828f008e0024701815b02ba0e5c2be85770afe3c1c78484e509e613ac7828f0d1e060cd408f842323ce128c1948ef920ce475c3e8845f0d1200d477f954b2692453201fc047001200fc060804c807f011c004803f072e42dc01f803b031500fe039803f1e0a003c70680031e4600ec77b830f051e017c03083351e1a400c2418eff04d2204c41f807b2b2e3c0c27a92cb01ed01ee02380090abe05441f44073808e0024026c04124ba013202fc67500bd0136020806700e613a42778f03009a3c22039c03f1e0a000c01d8ef7061e003c706828f1e4607a4118805f8ce60cd4786404d807e3c1427c800f1c1a00248f3804d09063fac73a852e809b00fc782800300763bdc187800f1c1a0a3c791937f1e1a0cd419486731df247ec40991d710ae1f44232800708bd010600787f6807f1164001803b1dee0c3c0078e0d051e3c8c0048e9d018612242718f0d007e3be4048832901c6019c7778f6111a6017442887e52376484c002815304c500fe77e803b1dee083404484e3001e38342448003061e0a3c791805d008e002401f88512376484c2af8263073e0fa201fc4e3001e3834244800300763bdc187828f008e00240e88eef007e098c40991d70fa2117c003815d0abe4be201fc03b07323bda01dc003001e3834020830b06563c3401f8f0500e63c0401d866d054a013201dc00f1c1a000c791804106563c341938ef91dfa00fc78280731e02122401d8ef503263c2c1968d9502063bfc01e82a5001e017c7064073807e3c140208efd064e3be41958f0d061603840018f23001e383403995c10d0e3bfc820803d092a3c0c07c80ba80e701041958f0d000600fc7828753064e3be4791832d001e3834785877305521284593803b04e63bd4820808080bf018c3ea83ff10524282026c1931e160cb40078e0d1b2a1d4c02f807a807700ec14d80730fa2485c857403f80820c9c77c832b1e1a000c791800f1c1a013478582a90ea202fc01f8ef4817f000c020832b1e1a01347858751001e3834154832700d2011c1078081017e572477f849b164e41e48208b250cde3c0205fc00f1c1a0aa477e832b1e1a3c8c13990411e0212cc24788291a5902061078003001e3834020832706560c2c07080d300d2011c781831b0d123bfc02d803308421c1a026c041064e3bf4001800f1c1a380c0268f010d0e417c97a842701020ac49b694d70742397a040cef91e46003c7068ef505360ffc096404d80823bf419380031e460cb4026828305620ffcaf5404d80820c9c77c832b1e1a02fc04084f11dfa03840018f23065a003c706805d009a040c77a95eb06761f14201874d01e63bca081c20f00b6197cad0936c81f33c8c0078e0d05060ac40398ef50faa0ffc17395fa817f003c7068eff090600f4020832b1e1a13c41938ef901120c2c00181811de60a94791800f1c1a1f9416b8f090f7a451a040c04106563c34278832701c2000c791800f1c1a19b434080811e0602fc77f803d082a120c02687fa817f41e407b4081895a1c1a026c00f054a3832020c0690006003c706800900823c148f38f0301023c04152804c810301047828069001213dc071802b00263c2c34392f4809b01047828069001212b40268f0909f256ec071808100260cd47868f0b09f2000c0078e0d0a663fac3e280f91219020600983351e161d94381404d80823c14001800f1c1a0134247848d066a3c1c78682d7083213a41898f230116003c706805d0fd62194700882300120cdc03cc3130c4a483c1fe833d0e9a14b425e84b0809b13a404580411e0a01a40018f23001e38340268f0b066a3c3418982d70f8e1f94336803b24a63bd2026c0031e46003c70680090026038c27d8f0d0cde1d44696882911261f341e686cc808301a40018f23065a003c706805d0012010478580130eaa038c26f804d0fb63c040c98f0d0a0e14047848f0305ae022cacc8efc809b003c7068f0b0942000c3aa82a90a163c8c196804700120134780868f0a0613f42388f0d0ee63c247818b2704ea09bc0b1807904d5013600181930e7e3c32020c003065a003c70680411e02013433686851e1a3654189875300be0a9403dcf23001e38340318035000e00f401d889f1dfe3bd442a865f041e20a412b82e50671017e3a984e3001e38342448f230fa21f5c8e9886f0bd101360208f0100060cb40078e0d0012494c77a803b0536018c3ea88291ef6013413d8217130101360208f0100060cb49298ef5001e383414d803b00c61f544148f7b1e1a3c8c169874d00be013477c405f861a040a026c06900060cb40078e0d00120fd4add404180063c8c0078e0d008e00243438f1d04ce3bd4784803b053613940208f0d0ea602fc04040418d0e0024282804c8007003c7068efb00063c2c02f807b1e0a010477b83230d0e065203cc1d31ddd01060078e0d052601ec7828efb00be01ac0078e0d0012010477a810f1df205bc0888f030126038c1928f0d1dfa139c03c41118082) (ReplayFast.packedGroup 6 0xf045b24285a2c2491c3df426f8e221992135c5d3171d09a61348b8b0b9a2e32134c9710282292c2eb8b8e84cf16ec3d6426584021fc2131c70b0f0a15042a1913f179a15441c94231885e519a117c37329b9027e3858bcc8087010c21d87df013d06161158881105a1ddc32641838306061210fc6b30d62360210ccd411a9e10d46c54217827e154ca3e420d8aea57b2105c68526f108262ff87470f75081e035954483db3b342608eca839b235480341c5838a073459941e980b24eec2294095812a28bc7e682ed1fc507861e583bb189507767c7847283a7006c016814683a303349ef41cd843e07142198b22839304f409b9346838f016491b41c5a6aa087a0e1c3e107da33b20e0c05700a606f208ec11d2761067e1b98abd2a2106764f1824d00bd03f608c819e80f3046403c40b381fa0144059419586f2057a0c9cf8f08ed064661f8c50831f1c243878364831734d46fa4183852a258a004c00926ba060c35b86ab1bed060e9ae81831bf506164b18293050e3a2a0c1c64726ba37f2023c0470d6e50da0bfc03105c60ca499e417d805a006412b417393c6199a0b7c7150482504a0b5c72f0f79058e29f8541294505561a3962a82a3199c3c18392825b111c2ad411fabb64b82088c373071e0e9412581570065043e42e84a6821718fc237869082071c6c18440f98f1e0dcc97091a5081610341d18057251503de199840710821d6207ac6010f7d03ce2ec8d4881d3176c54940e58bb2365a061c02f003a0512006c00d1ea63cfc1738f48818303047b5817b1c9903060b481711c6d02fe05f8fc902e239da05fc18102da394205dc7850749027606e827a81173b9c77587b31d85022665884951dad021e31e86370dc502063c487a922c20e8c1d2840b21925534ab3407b856a102a03cc1d7033d01ce34e86331105000e034800280c7581c569406186f204dc819405f8e3219a202ec42f1e9d0136387962906061c744c240478d6e194a020c24b02860e4a01fc033225e543201ed3fd282d00ee0eb8f43205e0464a2b40358e364f82008ce3902ea061c0bf400f8b924a4a006c00d217a0bac842400d85da0ba483d400b864a1d8c1b24009a2fe471c9a98d7c800f1d2c2808704800b1c342f8400180020102001c20f1f7d0006001800f1c1a1cac42f80011e0215dc783800f1c1a001c24f80051e09001e42f80011e0215fc78485771e0e003c7068efb00163bdc00180e5108e21ac0028f0509ca185c28d852110723dcc8af875322ca3c2a002c85f00023c042bb8f07001e3834001810b03063bca000cefb00163bdc187800f1c1a0a3c42f855f00021f448e991d7000a001c02f826500221192003c85f0abe00043e891d3000a3bec0058ef7061e003c706828f23ae011c0048f0509c61184008883d04c5001600087d11df6002c77b830f10be157c0078e0d091212347828f0700be15d40028f088003011c004815b1df6002c77b885f0abe0e5c0008f090aea0182000c30f001e3834147800309de00040e48ef321e6335c03180f5000e4be44094001800603940078e0d00ba07a402f8f0509120002005cefb10be157c00180e5001e383402e80471dfa0c44152800b1e0200343e8896703023c2477984ef05ae43cc66b8001a3760004031400d80163c040078e0d1df6011c77e831110be157c00180e500ba474c0068f0b091e061c78392471e1213bc16b936a801b0024023815b1dfa0c441d0885f0abe380c006866d0d0200143c3857b1e11003641a800f1c1a0024023815b054a3bf41ff8311072e000c07280cd00ba494c77a804d1e0e491c78484ef05ae425492283f91df23c0c3d9881e80170024023815b0742217c00180cf1c0615f47c78086800b13bc8e9800301ca003c706805d08ce11a4244800d21e621dc43e4003808e002401f8f010016000c2818f0903a63bbc01e815c8007002c0018f611ddd000e01e80731e0a00d401f8f01000600ec77b830f001e383414780470012058c1cb80790fa2475c1318269000a19b4af191831e0603a477f4079807a01cc782803f1e02003c706800300763bdc14780790d9500f677e800b007e3c040e881d50139002e0398f05006a000c01d8ef7061e003c706828f1e4601ec77f803d092a01e43f287d10016475c787826280f700fc780841b00f63be404880731e0a00fc780806b00060024040847501c611cc77e83290e51020677e800300763bdc1878f23001e383402e803f1e0213f478185031e12491441180731e0a14147868753204901ee0398f05006a00fc780800300763bdc187800f1c1a0a3c791805d01120834789928110a219b49248879242201e477f841b25c63c343a991bd05b21c9c1f18efc80f300f424a8f1680e700d401f8f0100d6000c01d8ef7061e003c706828f1e46017400484f700e60cd400980e306523be4044807910a23c4c908866d0d121fd203cc03f00f63c02039c03f1e0201ec0398f03011601e40408efc80f3000c01d8ef7061e3c8c0398f030116003c706805d006a1fac4328f0d1c02208c01f8f0109ee0a3c0e180090cda11d4813880508263c1c2bb8eef02d601e47794081806a000c01d8ef7061e003c706828f1e46011c0049141072e0e7c85b407b9dfa13dc00481d103aa071c7778f091de647d42bf880d0c461cd43074073807e3c04820866d1dfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0c0348065002a008c1d78eb70e4a1c8c3d7865d0f9a1bb21d7c28301b203240348065002a008c1d78fb31c621e8c0c143af8f4e0a0c034806512b21f0c1d78183130e38c43e047a780d2019c1d487a68eab05043aa89f28fa3050430d89f28f9b005401187c30d8a095a3e5c6af01b2032400a80231f6610443d1c2fb0f460d8a3e3c06b00ce4c523d3c3bd0f4d1f0e00a80230f86094a3e2c7131f651f063e087ae8f870054011872311d91f06034806713a51e9e1e789868e4b1c9414990988f473fe412b47658eca0054011964504ad1e6e1df89828ef7019c241848902f61dec2a989fd1ed51e5e24a8e4a8ef701ac03380650d9618948044777a75a192a3b9d2590d5d1d9635780c900d20d64370952a8ec744ec71347618282156a3aac7850ab51d4e05a81b68c3b07ac30e4751828215723a7c6a514411ca6358869d1459040e05781028d5f01a403383a90e521abc1e683b7130d1ca693387288e6f14e43cf8633086e2b0a393c06b00d2019c39347338c661174325904b20f91ca63d491610e521b8436f86d90e6625944bf874f25da16ec4b9845d0e6d1d3e4b280db01ae032429989d1261d1cde4b2897b00d6019c0328025002a114c4b784371d9205c48024733876e1aba395c5bb2b691ca635783b7138d1c9e4258ff68d5f1abc49e92672b651abe3578905260a0eec4af472580ca426414386cd851a3a02365c06700ca1b265078e490d8f05b473646af8d5e091c49286c88d5f1abc06c80c900d2019416092e106ca257c28883bf1366517435780c901b20d94364871b0d8d1b264d389950d5e26bc06d80c900d6019c0328025002a266c2988451086a14547af90088d8f46b472b46c58e2a3eca35dc06900ce0e6c1cc8fde8d6b170c03146af80d2019c1d486af077e257a357c9b30d5e4bb44d1899500d60194012801522c21ea42dd86db0daa1b844cf8453134e26ac4828071086e117476446af91fa26ca351c6330d3a192a345c05929991a26a4896168ce7021c39e87bb23e61a62338c7950f2e25ca337c69b05921a541ac80088c5318a43378df90d7635ea337c6af0d4635d2314cb2916ae1a845ad43d387a63b94ad491128c4f0bec8d646238f061e1434a94e501cd186e3c285568c330ac4b1a43298dfe1c1419495fe8c2f10d402343d3a6220f4c76c460f841a1efa265cdc70eb1089611284ca89e7527c2798c128c171e342c68e0a8c07180ca9493591ae61b0c5aa46038c0635f4b068b5c8c074d5c9ac86b5165117de229844f0e2e3cd22facdf30b9637a2240c48111dd17a6886911508fa447a157c2af244116a627f9560801f12fc00745a58b0a3ca43c285948b3344bc2ad4595a9ae55ba2c8c3730749160e2148abc839b23540e68f1b098a404a2bfc7bd0c2115e69cc80e109c9076e31781db0c4d15d62a8916c816317542ee80b08ac7158c6744573879a0f245e545639afa0f0c5ef4521aa8e3bb228fc61f0a5914760b881691c5d146e7b1817b1c8d144611f839481430e7c3ec80a08a1302449be44f3984e17bc60444f18bc617846af44ef844e08a45b544ed8bba176454844eb80023e4c1748f9689d34f3c2ed93ee89cf1ef491787be89cb043429944e38abe0e0c2cc8d6c89c31e142a085432a0a27ca26fc3831aba16bc6eb44c98f061a4a263c6a10c663c9a260d6190f023f4225ec5950a7a17847ca42218c8a0882259c945199512c639e85f0895b552c019864512d9123e00b960288f70f245e144698bfa2872233c08d0601119635c86c319c9118e58986b7160d11863a085f088bf08cc1208032887b451c21e41ab835607f4314443d8a7e160a056c0ad088e36b221dd3c118691086b2185db0ba62a2a201c40314ca0f3452a440387920f0454643fb88060fea20cc419162e0f145e5441987960f0457144178a4a1dd2209c3cd1a5110160f28281065656da201c3cb07822b7a1fdcbc7078a2c4a1fcc3f307ef0f24a1543f596f62df21f9cd2b078230b21f8c60321e9049609281a087d3177455943dd9a6a37b2150c63d05410a7634e829c87a7121c47841938ef6064a151c10d05450e7e27188bc801704340054397811a49ca1c4c63d10c50d56143959a868f1ec4a5d43278f420c9a059c1b5016501e60d8807886831c2c963433d8e12583a19dc53f2c290ce60159092866f1c24399433580324122199c78f21bd0cbe47a956c864f1e443cd43218b222e7218fc37d28990c6e35b93c48633106c212855a862f35546b585e71ac10c4e02b91a2861f0074017815b0196458a044c08919621234242847f1d990226044830f0932124476a430fa202127c76440898112440a186c5bb0c4d064e3c18192861704fc09c934685e70cb4176c50b0eb50baea80912885cf1c548d642e582a6405a16cc35728dd0b5e29b938901750b562dd855685a71c6c8d642b38f1a4952155c6330d4219da044c08922210aa60f283d8854f193496f828a854713ec8ae42a18e7a17c4383870f0fd10a76319939b2ba641f214dc7050dfe0ca43a542978e3e01ca14ac5a50b52352c2ce8dae8523154c0f4408380b2020a04ac095145e3c52147d4b10c510a26084820284d701642a99195029509a6134828904d62e02145c36f071509ae8b0826b0b762e3c2e58b8c84d709ac0a4408186f602047f4426b9f2209ac5c5428984d2) (ReplayFast.packedGroup 6 0x402c883910b22064164aaa47cd802a037cafb8f548f830f3454047a7854a3a42177c517220d0b3617780f3281a0b323cbd4eb19c90bbe07982cd05de35443898fb307922f4a177c0e901e60b3417787970f4717342e98d608f2f3cbc00a852513ba07e48e1860123311d961e483bf17450bbe07982cd0e260bbc6a887c119b90bbe16680f30f8a1734177438b8c7a55da177cd690f463382166c7cd059a00544df9616859b351c3ed80f30f4e1d943ee87970b9a2f5c5c6836f026608ac1c5882f110a1fe48e88d6526ee2c8496a82ef0c620b3438696268fbb1f343ed801501f200e4b0b47db8f4e1f1c07947cd8f4e1f3466e87d58faa1f661e08bd28fab33740798d4911d2174454883b718c60dcc8d292e10f5204f41d182b1254d1f3607989250b9a1f2e67083c117ad1f1e3c4913881d3173407447a78f4e1f1c6a485cb0ba2352c7c88a908f8f1e9c2e685d30bb635847c88a928f4f1e9c3e1cd51079a33723e0cfb307862f4a3d3c0f30e1a17346b48ce11f661e8e1e18bd68f370f3c58347978b9a358a1a1c01513ba39841a1477b802a585a3b9c02d29dd0e26750838922a20a822d4d5610b524b3a3b2c5cd198d1d3e00a957e8e571bcc3d747298e7a1ef2079c0f30e4f34ec2e68d3681e7173c07947258f1a411a391cd51281e35d2365c7870bd700542f546bb848e4d9a271c0152a3d137e27184de8d5f1f4c75046718e7a1eea0f6d449037d036e21f85548143159405040c9802a04f4aa84069a74a1af498c406780ce538c6754067879a0edc637402596ae0f2456f4023822e0572010c1ed1c39005600a86af00d2008c0648021072a45842dd8f9124dd00860648069004200543d491610b76052c0338909002a032403480210b76052c3c486af004a07e431288db0e46114c32d87ae80cf032403485bb0d95008e034802301b6032497689730776019c48a42b38a32030206dc02300d24584982872b01924bb439387251381032647e806880cb1a74528402380d2458401180690b7623f2011c6af00ca008c20689bd0d761aba032c55f25e201a2011c06900463b7c3b2402380ca01a43d48e1100ce1e2406d80c9002a008c338825701f60acc3cb86af004200540fc814702d21c8a338c0690cba46e2033c0692bba1aba032c06700ca008400a95b502961b2c39388db1212004403487890c4a19c4391472780d21abc00a91b903f247f48698fdb21151c9603487a91c22458400a802102961e2406d80c90046236c39187d50f861dcc36f80fb04b51b2e00a8021029656d435789bd12121aee0fc87d8875f120c85142b38d5e104415d87ca81b3394c0c08fca81af05b472a406981ae01a47c886ae80d7422c0df40698f82036c35783af06b2139403580d901ae01a4033806505660f241df83a9127227440a080c085671e8c06c406b81b21f0435783af06b2036c035806900ce019415984e50b8a004476d83a90f5e40a404487248ce340a43d742b381ae036435781f90f820ebc1ac8021002a242476d814b0f5e4c1481486cb01b603241df896512de0acc21b8531261225ea06cc0d70d5e019c03280d90d7619c40a0955b0b8207e4031467181b2035c357806700ca004448481f90b850ace365806b00ca4bdc3cb847d092a592206cc06900ce03641d495a681b3275406b86af01b227e4aad81f91f6640a43658433086e279c9848a2681b3275406b87c10d5e0ebc1ac80db1c6a050427282b281af1f0435783af06b2036c03380650042005406c86710e5228c439380d713aa051c03185b512ee1394ad74729875e1abc33880d9260a1f041ac80db00ce019401080150e4e051c06b80630b6a139439283bf0f4d035e06c8021002a19c439381470a7e035c064806b00ce32d40ff47278192019c03283910022242496187c68ce31aec1e4806900ce0efcad540d981b21c9c03380690d5e1f041d483af06b21e6a06cc74f0ce2005401081450f1a1ebc06c87810e511d3e0338015004219c40a280650cdf170400840d98e4e019c03486af0f820ea403283af06960cb406d80d901ae01ac01280230f1a1ebc3a787850fc60f6c171870b21ee19bc38e911d0f991d3e3388015004205143c687af0e53156c01280152bdd1c9e33886bb92b201a403383a928e919c63e086af075e0d64035806900ce19c48d29015072a0e4415d93690e4e28c45028987144e054c39486bb20011c9e3e083af0d5e19c41ca82bb00d201ac1c89369044640548d283590e9e1c9c35d898312f625fc5cf87cc8e4f0194763817b1f3519c60348067075219c235ac17102da39e2338c6b5077e25cc2cf87c10d5e0ebc1ac89830ce20cb44b286bd274a22fc3e7875b0a2a24944b546b5804200540a3806b00d2019c502898702a6275435a859d1f661f6c39383991fba1dec7eb47278fb6019c393877b1ff91f6e034806700ca247c72143af875e24ac0348067077e0ea448047d7849a1c64aa9474f848e1abc1ac87db0fae1d3c3edc69f0d6228aa3ecc5db11c51f5e3578359048e288a3eac0d7019218940ff47cd877e3cdc4b9479780d6019c032931d20121e5c80747c188161aba30dc61b07210ace4bb806700ca030428c851314620acc4f346b581ae032403380652b6a05040ff86b48f4f274497b47a3a4ce1c961df89648e4701ac03289411f4a3e842418e36875f)) (q (ReplayFast.packedGroup 6 0x31bc0078d8107da275c0a083bb2abe0e541c88b29085e088c02d823506f21444329803f10fe52fc4198188882b0efc20a83bf0fcd211642285568fcf019c7c895c48fbb1f741df87e6907b354c2e68d6a843f003c6bb821f1afd1f9e63185cd18c912ce39f874101c5070e25981c318951f76b168d50838712cc0e18cb689fb1cfc78c84fd0be112ce25983e1128a31c23edcf8f2279003e0b5800e8c1318243df47d587622f823e6d3e50b511f0602d87f48e771ab46b846718e761ef2074c0390ef5003e074800f0ce119ce1ab834501c519c633885d1138a1dea338c8e50ef516a61df83cf15d90e261dd8c6e81d303a4007838889cf14fc41c40e981d2458400783cd088f139c54b40e981d2111c2dd800f0b52175c2e88d608b532a542e58a928aa30f346ba4447801e111c1c483cd09cf17446b44447801e1f0454b441594d2174463243d787ae17742eb8d3c87af2a542ea8a8e869b0cfc1a680e287132a042e88ce0861b05c40b48e3a85ff07640b04099819e037c0fe400f81321a2400742cd87622bb20e6c5eb0e0d003e00791610f7e026400780e91cb61dea010c1cd02e2008471084bf098a387a150c3c507762e8a007c0e90f1a1ebc386800e824f27142e589ca81db03d40d1404383da06f2007c09901d20b3409382ff0272050400784e7027e1e343d780b32935003e07482cd024e0bfc29681a50a96170c26f830d0f0a15042d48551001e0a8400486e308ee447c88a910d22323d7425f841501da010a150c389054219ca007c0e909be170c09f81390f1a14b40d980b3016a032c067815d03ba182433887db00121b8c88f901d222a4464821800f22450c3616680e9292a123c18642ff85fe170c3c687af0a7e156caf887d5299d0bfe2ab855d0a861504228884900aa07b2093c0e907ae0b3417f853f088e1f340dd81270f7d1f363df948f0f79180677481712039111e22380e885ff03a41eb813905fe0b3404c86010f9a139e3ea81bb09ce102a3eac6050345139e27389d70792250a3e6d495091e1dea300c0e907ae111e04c878d0f5e02cc17e841087af5234186c77b01310bfe074814105fe06f40df81d72892432c22388e085ff03a40a0878d0f5e0bfc1ca42cd813203a4166878d03f20c3409c813f0f7e18041eb81a30a9e06ec81f862e87af407c2f587af0f0e07e43df8601219606ec84591fc861b407cabe830d0f761f343a1883c861b17fc30087d4859b03a404c878d0f5e0c348e195f703f20b341eb430da03e17fc300881723f90b3617e91fc813303a404c82cd061a1eac3ee87e7189652841d88bba8fcf0deca908acc8fbb03a43c6830d102a214404c94a101d11e5e1b38300861b0c3416642f3900a1f9a16ac2f314010b3604c80e929424cc204cc2cd013203a416a8853196e33a45dd836f0f2e2e0411583c50f562c1c66f937719ce1f7429e8ce08f2f214c3cb8ce301d21e3489c85d519b5214e1e082cd0f2e214a428c3c110a121061e083b717451e5e04c830d92e203a216ac797059b0264074878d02822afc3d782d50f7e537c09382cd10ae0c342ea83b718c10c361db8c6685ab05042dd82d50fa215742a0805b08a2133c269830d024e06f204cc0e9108226644eb88e701312126345845090834cc40748141109221041c894df03be432a42fc5d51ad9215e66d85d519c5215618c936890a752745ec485197b217545e8484990924cc2427c2c724c60b0a426c2c70586013c9314849908203a40a0955f234a0e441ca805b0f0a081c2ab88470b12170a089c05b0225211eab29482908b0504999484190824cc20b1c78102c51f563c687af291a1f543fc94b7037120f641e87f9251e038a420c0e90f1a05043d787bf0c024ccc3eac5570ab618840df81b909a601548df81a2888f239c0a0878d2272092c11c94e900290b360a0855b11ce54342238809072103a6166868901d11f0e0e983928b331ae434f8b2480774d84751837508161034ac68345007503a60748cdd0faa1f0a276c4ed1a6d005600a85988a13005428445a5802a1692344c0150d11165600a8594895b00542564313802a0c4a270c01509c1139e00a84e688bf005422f4263802a098a185c015061520fe00a93d6842f005410b4173802a05ca0cec0150339044600a8110823b005408e483d802a3d5241dc015268d20e600a9514839300540e4419f802a067a41ac01523cd20be00a8fbe90570054ae4425d802a097201fc015007d20a600a8c5c904f00544f14825802a34c2411c0151bb10e0600a8380903f0054b044819802a58c240bc0152b29204e00a90c28e73005439c419b802a066a408c0151e8d203e00a9074901b0054890422f802a08ba405c0152809202600a954e900f0054a9c4805802a5472401c0152a95028e00a80a290030054a8247ff802a3e323fdc01527850ce600a83388ff300547a2435d802a0d723fbc015227d1df600a877c81c700540714033802a00ca3fac015225d1fce00a91308acb3e747d185651ec91f0e07487c28fdf0f045ec47ed876e2bb23f5c64329ad03a60748789102a1f923d1cfe90e47559c1d240e98f4617ec07487a285df35f46a1872305de35b2074c0e9002a0b343f288150efe52bca90947f2a3a17043f3c0152a591f962e685d91a751f8e2ed85d9151d1f7e3c790468fbb18cc3cf95228fb7) (q (ReplayFast.packedGroup 6 0x84e33793f9042617dc13a8ac08cdf110c46145f78c6a1a6c9fc86632c3a084a11bc21f0f1618d42a380130d3619bc13a804f958208dc9fc85f7009e0b1a337c01300061cd41e183c70ef61aa22b1c66f0d4a525a2a8c543046d048e2a091968007048c2a886bd0d4a087c00183c90d55154610f869b00064d9c12385850792048c2b18c308247087c34d8341000618dc091827525de106ca514123843e000c09183c90aa21af43528003043e1aaeae78bdc8cdf30c43558bde8aa3087c00185850792048c2a885638d56573c5ef4551ab9e30c2294c34b23f90dee2948da10bb23702127c24f1b8617546c5424f8ba6368a121c78b00261a6c31b870b26ce0d0445a8243285a08dc415882f083e0dec19442498f42158c355824e82471e2c34d863504ea2b042a3870b024508de12482370065048e009869b2b9a50b412480328007161411d821f0b0a000c091866f00261ab41b985508cdf087c3c580130a7e16d419d823b0aaa18d422188288247161411d821f0e16048a335c5cd0bb23662091c21f0d5a1a6c79a823d0f160dcc00986350cc619aca5e822f0a1e20bc8b681230f4219ba356c58507925262354c6bf0d7a2c5a001c585000608ea231c6390c762192209c0dd01960d8a08bc783074a045c0ae80dd1139093e9d38c30847708ec3d086a9164e1ab46bc423b8d861af43558b588007087c31a80130d36000c38c823b0cc6093c86c88c2849f087c34d863500061c643318585049e1104464424f8f42104c2de869b043e000c38c866b0c6a586c127823b0f16004c01988290236048c00844138006087c34d86352c36093c38c878b0026118c001821f0d3618d4b0d824f0e32198c11d878b0f42004c209844110a119962ed8a3a8aa3154411e82510fea52f2001c66506e6000c10f878b297a215c28785752349215e10f869b0681206e0108b1c8ccb000c3d085c3043e18d4009869b0cca15448da946304ee48fc461855c8aa318d4009869b27f2112c22185508ccb1614001821f0c6a1a6c44a91b528c609dc129805b2c8e2322001c21f000618d4009857d845e4b82001c21f0c6a1e2c0098665103646d4001853f0426016c41442138f16004c42b40038cca087c34d800325de09dc129805b0681000e33291b51036087c31a878b00261a6c468866100b6084c41480030afa4d8a468c21f0c6a1a6cb2385851191199610f863500261a6c9fc8665088625b41be88c28ccb161410f86350d36199438b88c99192323235fcb070d7e33a2464c6c30d7a21bc59e48c38c6a112c43448c1813218aa459c3c9116511a629f85b508d122f61e783c9275522d63c586370a8d22ce1e68bbe913f4a54aa1870082af055c1d2489d8c7609ecb27489b8d3650b40098373048e453c33283930c722194ac34899a5c2469409d87f6912b087c34d936691270f3c51d466ba4423ec433548918fee18e4117469fa506102a2c2cff9043d1546a31827710d1118e86c853f1051104e2278fed0b8a2b04085846f0b0a160210fc69f043e118c44887a108261aac2a8469f8d6e1a7c10f8463079a339a448cd290d563392294c5d30baa36220aac69b0e26055400986052c5e20fc07185290ee919469d6865091070f0c6064749879e1d22424c031003a095a39dcdb50ba22aaa35ccdff1b6d02ee1e48ae0817302ec05c45998a7e162210fc21f08160d64231831b8636166418d873b1645118e424821f08c64d6c35c837325c2577c1d1487d83de103243cc7f50f0d21de1e484f290df174c2ec8b30895712ac56d46b9804a1adc35c886d87922b52012c7a1079e0092435c04b0ab521a63c687f510510e863c283a10b110ce600e833890cb050c432430b8f020c2c2ab47a386f61e8a231c849079a118a433c7810d1a16223b6c7130ed91a3e19d88668b0b1a3c2c2815924391196b09855688c71194231486788a24bca42bc3130ab5212610f88572c42212242bc69b06b23ccc74d850d24b121263d093310d6e0fda21dc5db27b9087e3d080090f42180c10f88570f42004c34d8275158221241e4843a843f1e8400487a1043e180a2b3d2a70745087e42b86b10d6e356c13a88570d621adc3d0869b043e167c6b3853d074617bc3c187910d2a1a4c22c871d0ace234450145a59886074c0ab85a490af1e8400488570f42180c13a83c92ab230aa432c13b0065215e42b87a10c061af413a83c92ab22f6a431c5db0b9a2ad23a4c3cd16251d1e3a4874701c5005609c801490c317542e98d8690bf172c5a3484986e646949cb884890af1e84004485380261dea428c8030b29212640092e08fab14940818035280628023b2d02f06ea0e3c11a82450f1e04743b28839039204ec3ea4765823a1e1a079c0f30ec9211698b83b30b4503ce0798845124a17741df8c60908b0efc53440f3807e1e3c40a80f29067151441c47e783f61f8e1ab84108fab0dd41c7824507b640bc08c814689db1f8c27640f3a05e0504079444789c2155a01fc03f088e00fc3ea8d6d0fbb172c6b447d59f22019a20bc713082d0a3e29f828e8f9b16d4979428f9f5e16d4147403f807e1f340334415862e178c2f78d5683130504422403f882a111c20a8c6f0fba062434d800900ce1f544eb81412abe0e441ca837906ee016c01f82071a864da445491fd10bd062620a8c6f0faa1f7420a8cc91aea) (ReplayFast.packedGroup 6 0x27664ec80c093b7297c1ca49d982f605c4afa49d780b2016c1ca478ba60e4b9a2e4c59d168504363c0878a81d7043407545219dc2148473285c91ba52756858916302860e524bfc5530c5310fc4bf45af8b5e16746eb44e38a8615542ab843f027618a427149d3a43648841ca49d18a5a02224bac0e1019e46144ba49cf9152415c1c789fb072927363c1842c8c831e0c31f86409397423490687ba939357b43df42f785ee3eca4e3c5db0b9a2ae2102c38f0722015c102468d8d1a0e9a4e2c4370a722b0a4e0c65f0d5a0e3a041c059010600bc0a3494192820e52335c66b1b7126fe6c885d115350fa62ea85cf07d1261e9f98a4e9287261c2ee8942937b29342e88b92937326e42ee85cf14fd26e666685d114f926664cc8cf30ba22a0a4dac9b514ba173452d49b58bb617445fc49b39482173451f4863950a174467d473b90c61cea4d8cb310bba290a4d7ca430ba22d12162c715058926b63c987951a190c2e18594329357003c5f142c5869e09d436b82c5061112fe25f84c51eb5269e111864e934b0ffc3ac49a3991e176c53d499faa4e507a4cdc32b0f790c1e048808d060d26162ed8984933317742e78a88932f265c67785d519f9265e2e985d919e9239647294f31bbd26562ec8b94930f29642e78a5c930b1734544444b818e034c1b2405f8bca093402f90332106112c4044983888220224c0c23b0fee1ffa4bfc629072125ee221844b12f523f647e839092c725bc4b1405d80ba3a524bdc809071d25de31a896c92e71714969496faabe239c221880c92d704fc09c882692cf579475149659402204401a49639d2a0504089955e91ef502c47b822716c50b5616a810286230c44ae5495f87922d8a477c23f11a71c541a78128900f003c6a9475386460a02337c161212e4e4406581d90ea50da63378a6b0b9e29c2181c4e10ec10796123836882530c0c18481e5299104860af8161024204a2231c819077e0f342e88c52803f3f4400f8463264514de4698a9c833b04ac29b855a80bf23840ce805f0f060102314c78511dd03ce3d080f286370c6c31447ff84761ffa1b4c80711ce0da22bac41f0ae9138647384e0847718e411d49598a82543210bc54f042d067e3c7819e89a31414268494586e6310a418c2871061098eb208262833b17940ce4381a9220e02406c80d10ad250e2e88be892830164937493da72256140af49398b5616cc66e492b8da64fe2403c8e7100d029e38d80a72c4924163c189051011249e88e87a492470cfc161491f8a1e245602c845483731fe40dc490b8f1e0104a744839886e31ca32cc78f0a7e3ebc19d813b10711906320865880bb0174aaf4879907621e2484d03b06ea40bc09d84e6920b11bc34c4765a0761d92480d29f113923f63c2950d11dd111e4738141088d23d64328801072923c6237889491df0ddc432812d101123b664185d319352396a798dbe8a871e142a1854109c5238e2a0886490df0d2c165475590de2ce42ea8b2c8d872fbc2ec8bfe86d305043aa855b04a21b0a17cc2f906d1236e0af93910a86155a46ac3bf18b5158e2b185dd1875234e2e58a9e88af58ec2ed93d4887710ec22b42df86da31120b7d3611d46066416f80e2815302a40b7477f96ee2dfa311c77f0c45234651282c886bb102c20681ef06b92326a048d870b9e36d2428c85107721c42461d4c5298522f61df83cd116b313c2ec8c4c9137226c63c85d91909227642b8245046a1cd244dc5d50ba631ca44ac78506f24b4a42bc38f072a04f44044735901203241c845f78e6a175c2fb485390a62ac42ec8aa690a7176c2ee8d8e90a34f342ed93d28843299c2ed8c4e875710841dc83ab190a175c536483f8bae175451e4819877e0f3453347f3871e0e440be8c408f870ddc3e1478ba98e1fca39aca6b0baa29ca388c71118e6177453647118bb6176453546c3847a1fd235fcfaf01861a3a35ec6bd1546173c55b46bd8bba17446cc46afa83218aa356c44306ee2192355c3bf07922eca273c78d09cd0b1691182c48d5339fc7ea8ec909263b52352c3cd283519be2ee85d118ed18161df86048cc7202432cc865072118161e48ad08bef177463c458595ee175c51c4563956a173c55044b18bae328a22bcd8b0bba2ab221dc5db0bb22a8a1d5c5db27cd0cce2ed8a44849337242e98dee843f176c53042138baa2ef2027c20f04f5000e0278213043e1614ae7800310a60922137c0cf06c90926124856284a70c94164423b8882591a109c5850476013e0278003043e1a6c1094237ab6e01143a184ba84271c2c109422f8236051a109c6af0961055631a92ef0836518a027c155045e087c02782370a7e1e2c009869b0c6a0c7c2a383330425090e21d93e314b5013e0aa804f043e08bc11bc2372b9e158a0aac21f045e08dc00187110c0a055422b889b2885013e10f822f0f16004c34d863504ea151c027422f8006090c10f878b00261efc13785f70cb208bc129837d041e45d42bd83aa8bef000c11d8671043e1c4434d889d0cc509be0018243047619c410f869b113a09ba121c2370006087c3c580130c6a1cd42a3949911224b8211bc21f048608da22bc0130d3658bc40c883f0a56115a124c3870786092435286bd19cd094e10f805b1b62094a11bc237070e22f211bc387043e1e2c009869b0c6a151c11b853f063e)))) (q (q (ReplayFast.packedGroup 6 0x190c25c84b70a620f4c26f80bd010e07ec07c42a3817a0d5c1a282ad046a091404381fb021a075c151822d0a86198c321842d05ba098c01d956885bb190c216846d01c615542e181f308190a8e8d292ff2b3a10320fdc23f10dd04363d48087817a075c3c781fb13ae0a8c16e810d25c20e3c1ca893d045a081c35684e308161b8c04382b506ae1a6439f84b32512076c1ac84150bed0b762a989da854707ec0eb810d072a154c8b041fb817a075c0fd8087021a027c371838f06ee0e540a192e1045a198c3c287e11f661c3c03d82c12ad2293c07541fb817a0a0c0eb83fd070e1e849bb8abb021a4b841c787e1072a458449e822d0f0a1e0c1bb81430b7614b4331840b2bce46e415a956904c607ec1eb42638fa629120fdc42d106a0ebc378884b073a13c418a83d11c45043652f80bd8f1e411c0eb80bd072a050c1c783770f061e1497087e111c21e3c08687a926ce00fc0fd88110aa63e144fe8329040e1c344fc889683f702f41c7878503ae155405e92e11f0a27f43f0810d0f524d9c01f838f06ee1e0c2e1892513de28541e987d303f6483423c8c910e0d07ee349840d03e607ec259410d872a075c08686ed2c82048e4e0809e821b075c1ca8143071e0ddc3c187e125c2458450a85bb0aa6027caf391b90dce27f4331810d0fa61a0c38382e314261032086c7830f0a03ae21686f10d3102f63c7904703ae098c05e805b1f0a27f435a881a817b02f40eb8263127a1e3c1a088990c063e144fe817d1092048c4928a272aba3ecc0a1886513be4d2c2f582a3021a0b740758ea3007d03ae51083d30ab203ac75b42dd8a9e45d2086ca270d2e0434378855513de0f4c1c44123868221242e1835902460b74774863d062e050c983934b054522663d480bd817a28fc37640bd84c602f40eb95a3144e18f48b086d10b7621244ba938b081a102c08492b4817b1c3c12680bc84c7075c1318f8510365904221889890372494a85426383ae206c13183411f0a279a131c3730dda1bac13194bc9037579c07c43898712206a50ac9cf081527761ce8835a012277441a49fda07600e24f4c3890b522ca21c4c5a90711279eaef955893bf48c4912494180422bba363d31f0d8e05b441ad31b1c95137e5cd803e87070574031412385ba0e0c0a1838d047a20d409184de906b465c3fa87c38746034c02744df8cc640ec2f6435986b2137a35ac23d0886198a354c0c701a60d8a2e4c3af051a27a475790dd08fa3ab22d7c9e909e115662d985c887372c8c5958b2500ca2c9a1c1c7ad06360c5c1ac8a20862f003c26f83170c0e448a1acc3830b5d0b76999855883af1e3c0eb82dd071e28941ca42dd9406075a12ec70f2765075e20582dd13fa0a0c1fe838706b20d2c1a281d725c21f0c4a0838f0fc20e5404f878306f255a4937801d00a20a8c12e8281058e1b8c3d091610b7e24944f3840d2b8e13b41d7884b09e21aa41cd883110723aea12ec22d06b24ddc2e08321007e555c04482b504ba2494afb42a38fa6518438341d785ba0d6412382bb13be170419081d7001228520ebc9df0b820b74528822d05760ab41228247068a0d5c1ac89fd081a075c49281f31496038c259869708da1ad20ebc5c103fe0a8c8c281d726c200fc44b8473005e051c00842a38a5a3cc415188350009277eaec82dc8d53277c35484c51cba3a7c74890e11d7529666a28d3b0bde34e2528c2dd055a27f41d44a4f8fa61a0c3834045813e20440224a4d889a204496841cd8a6213ec41a80d50399292e29895f7114213ec34b4a45a41a1c1a51ec52d05464cf216ec9d305b928be8938dab1b9e50846f942dd8f1e411c52282dd145e0c842e093671479291651782dd0dda250404f4a2f85ba1f0c97091610f520e3c3f08395128216fc3c1926f013e005c373840d03f607ccaf384b307be1f4c2058701aad21c1a1efc69920ae102a16eca2f06ea1e3c8178057028e04641ef960105b9001e003870094871f4c3418f98907320e463d4a2f945e28fe3858fb2945f28bc3d483210b8228f63018a14946b1c0438180930bd528c61e9803e945f10342058109240628bc37689fd146128be1268a2e946304243c785910f5e579c454870b256a1b9c31e86990fa61c1a517d2b52b6d28b68f783948943443488384a11d9d103e82b840e903b016411746b588e646c48c2431d9f1e207218ac315063a3aa220ac415073a0e647fe4415a0a2426a06cc6b501b10ebe1d78414945754242294a279152102a512c783009608ba511d06b02da4072510d10d1dd2555c24a9027223d287e017801d028d28769378394942b27f43004a13819a03740ff4a0f873a4072504c717088240f24c0c52d1eea2602502c65d1f6519863308fb29407143495849fd927a0dcc10249fb89ee139212ec25d103a1a624fcc0eb081507767c7917703b927de152829f052641b24f7c0eb0c4a1042278ce871d1211f4742441593de3a5a18bc415062e13c46b749f385f63eca41ec00f107927be748847d1d2527a614983af875e1254244909e875f0ebc85349df9d2e398c4ef8ea48d53385470d8e0f21c2385a1e9c6a907a5279e312840c93c705b41ce8e68909705c44ee90088737278c1cd847d1096392a1cdd00907363aea363c6c7201127967098e151062386a4f1d0c51cc63a5c4efd0e11d81277624a8483201d) (ReplayFast.packedGroup 6 0x113424744d180761d941ca95871256123e271803e840f00ec237834508e21d941a5878f057619fc268838f0f0a57fc87b41838c8225b41bc837711e905ce01c803b0eca102c3ef852d02e6081c1308247030600ea130c44d1461081e01d82bb03070e3c3c2837912e505ce01c822d081600ec320896d06f20ddc47a801d02e622a415d882482e700e4116803b0c8225b41bc837711ea007444a87650f1e102c3ef852d072a154c4958ddb007e0f4c15a8f2b0a1900e601c8a98821b3a241438e96817b171462384de80bf0e3c0c1837720ad00e620587df007202f41ca902f072217b4901878306f2169402f904108a20bec382405f817a40bc01c85ed072a1f7c1c883790b4a017a05ec7df00721bac205803b028604ec05e87d70d52209c086838d0d5a05ca086c6eb0fae1aa429f878f071e1fdc221919716da156205ec7df00721bac20589cf0a5a00ec301820706ea0ddc1c685ed007e21940c182610836075c18a90b31dca44242bb810d073a02f2103c7df0816050c09d80390f1e0e3c103845104723e3c7d644518942212423a42078fbe00e402fc40b0f1e4a1c2ab40398816273c3ef803b00720e541c8837908a2188c103805f0d521692103c391205e14b4301803f0c02275c24782068c0340ac2bb830d861a071a228c391072a00ec376805f04a21aa448280ffa56a04242064039881600ec3ef81430276242401c838d09ce25dc06380d100264a6437681ff01b100e60a180ff139e14b401d838f06ee00e437685a903062194228890f01264a640104039871e0ddc01d860108de21942f280388c0304ec01d853f25a6154c04f45a988de188a2d2d0830fed0986375813b0a7e4b4c2a9817304c1156637585570fee1c2c86c4557a6da542c130454386e6148610283a48a2f0dcc3c785c50b49143641d869889f3275c10344f19f5256140ad44cf899e138e2e2831489bf1bb40d344cf8a7e1d82261c5532b25128e1918e3c894303840678362893b19fc5b64497912e473c18ac3150546128c24b849d1d991226aab930726261e2a1f2cac50ba2378a043c3e5010e120c24a90ec87cb439475d848921c5071e0868e52835318f424f41a78a5a071a000ca1913ea120c0d3800107ca06a47bb41c7889a071a24fc8b1106600ca24dc9551f42120c7d24493922238da223c4c314163e7a1f2cf8109063e0a130c31b0dd214b41e980f302a231bc0fd82611af50e2631e896c864f1734565431585460c5424c84911dc90c56768849f2211059e0eb8ee51f56059c80d423b96a2172c5a441d783ae144c28c8b3483af2d3c28a8b30838f0a8c193415181e62ca2035c50d145900ee01d806b14060e5201dc06b007604f48f7921b0fc6458a035c03b02a201ac0eb88e712fe557a035c03b1f2200ec0a885bf0282557c74a896f294257cc7d9806b03ea0f94021406b82823eccaaf89d700d610420a8d16102a1067e80b90eb1c9d05463ef803b02a20c547c8819f08823964406419f8076054418a83d71f220d641c4805b04761f7c229802b005e107c0e391a5033e002477481810c02567483541c7927a00441c4838d02a21e3c01d8315038e0f5e47381410c510e2601d831504761f7c7c88395026e0e2472c87fe871305444eb803b0fa208ec97087e1062a114c01f841b112e133c7d943158076054418a866102a200ec18a823b26cd0b9629682e4862b113424791c102821f443e08556847724943ef803b02a208ec32d8fb284771bb4223844c82a300ec3ef8751062a0c841c48151234a573c09b8f9113020a8c11d9647191908ee31a811682a30c541c4803b0ea20c843ef8f91261624f44fe880d02a200bc11d824713020a8c2d482e482a3199c0a8863b0c7203221c4c315071228149704389862a0e241e889e887130c541c483d1848e027a1c4c315071202243ef8a430dd50b966ae8c6f03f60b921c4c03b1f221f7c296930906290c9e07982ee862b249401d87df062a07e48e5919b09f24f1c298431580761d4419087df0a5a0c541518c8c85df14b417743158fbe14b437686e32c42297c3ef86e30dda00ec116889d0c7e00c43f0803f01121f4c341868705820d2c38042a389420a8c24984951dd10a8e771849b223d07ee6be8d430a2e35b20ebcf910b7d03f60448c8c80f301e407e95f70c5d05ce0a8814302e5068631283d2821b406c24a900c817b2be421a8aee810f3af423e8ec08077075c01d89d513a60d5c916403b8f1e411c05e81d7010e04340fd82a313ae00ec47092e1071e1f841ca9367059608b41bb8207101200fcab48553068a0d5c21f8317112d00ee05e81d7054608d40d0803b08150b76300818702ea394a0d0c9d701261074331403b817a00ec05e8247021a075c04382a3055a0d141ab82dd127a08b411a89d70cc6106c21f83150012190c017803f24061c1c0d08317112e154c19387430e9d0c9e44b858b0e3a0cb48328389064e249c35e4389a22e27642904317abee073218ac78f26d21a5c52583910aa6225c01f872b1d450b7605e82ad2ab10a8e05e808703f604340eb834105464b841c787e1072a0b2c163822d0f0a0ddc01f8143068a0d5c331828105ba1f4c25c84b70a620f4a151c2a308150b7631e878f085a03c450883752bfe1c1a151c0bd046a09140438341021a075c3c783570546024c3e985430cc6)) (q (ReplayFast.packedGroup 6 0x59c1ba94a1205e560408985c5017a180c4b28f311da60b720b3c03901fe075c73881c702ce10420ebc8570472092c39a4167807207bc278803f01fe00ec018802f003a059c182896510464cf20b3c5450c061bb43c7852d017a05041c885a92b863adc0b341c781fe39c401c878f227202f43138e948343146463e40ff81fe00e40a8d30912de360a089c78f0dda1b8c419889c81ff102c3ef89fd01fe0684454803900761e3c0898391026e04f40a882571456065c10a81c722c21ea45b686e70a1a4ad40fa840c838f1bb426789e882a300e41c8813d026e22a4111803b0f1e227415d88330f52002462385c502a242d4079800f1aea35ec6378d81240e35f20a8cc470b8a069c38684b7147a4cf426a9173112d044e4fe80ff034222a401d878306ea0ddc1c6815104ae065c0898053040e0a3c26b81c7007e45842bb80210431071e4fe81a102a2065c1c6811306ee095c02984d711521e0c1ba820708b2088c196803b017a45843d4858b0aee1a6c0e381d710b2217444088ad0ca607cc8d58248851f03fc1ba838d13fa06840a88197022600e401d828f0f52133c01f428f81fe22a43c18375071a27f40d08151032e044c1bb825700a6081c4249203268a433a10ccb1d077631820ebc4a5094e01c40eb41c7838e21846df84331b3d071e10c82b3038d081e01c82070dce1a6495a81f5037d081e3d48a3082a30dd41bc80390076227415d87a902a1068601c81412abe52841c889d707ae0de417c804281ff27f401c803b0f1e3a541ca838f10ae04dc3c280ff034211ac1ae41a192e64b6c3d440ff80720e3c3c28395027a04dc4fe88570fc23a5401d878f02a21ea40d084a30dce03fc48241a180720e3c01d89fd1d2a1f8442b8395026e05441bb95690f064ddc1a281a108d6108c3a7874b0e0d07ce26b80211b3d071e21a84371b09068601c838f007627f43f0839506ae0d141bb95690f061e1420681ef1f52038c2c484ff0a0e1c1a0a8c785007e311c2e2897313f613e423786e30545049e7d48cb480bf16d43e6850f0d1d00e6205803b00be0dcc9708039081a07cc09380f90f9a23a4126890a824f0dcc08f91a525c21e3c4a2822f040a009c1d382ad250618d4433830d0bf2205a02fc7df00bd03be42586c680bf00e401d92ed00be03bc474823f049a289c3768603024e104475b81f302a213c40d0844d09a106862da85fb087a131444b412780be27cc077c40b13fa03bc09383910f061e1402f902f240600e401d840d021207cc1b184f1064a0e72093c03b00720e443f3834500be0de44008785081a07cc07184f108d632d2077c1a10942017c1c689fd007200ec2fd840d1f5204240f980ef06c6204c19295b725da1bb442487f3007e16d432c843d0d1e114409341a180be27f415d834500721f9c123828300ae22a401d92ed07fa10347d481f301c617e41478147005e04642299361240600fc0e381a10b0d071e45084710012081c0b881c680bf102c2478db100720e3c206878500760e547d48cb5091e23a43c7839b0f064bb4376860300be131440e84d1838a40340b88ed0898b16d43e6841b0d1d123e20587e1071e0ddcab4839b081a04241b18325071e1e0c01c803b072a10343c28fa9073b32d486787068737102c1a58345072a1f841c783772ad200e43f3822d0f061e1401d840d1f5207cc65a80e308e2410423592e30e0d00e6492803887131c342c785ea861b0dcc3f941fb85961a1c1604197894213920c1cb3f0ba62d42093c89712fe0f4a01cc03b0f1e00e497091a5023e0dcc09387ab0f5208bc10283a70d021a7a093c03b00720dcc08f91a525c21e3c0938f8f030607ec0cb85c5045e08148b541fb807600e497091a5023e049c0c183730f1e08bc102868c83070dcc3c78f8f0a7e04ec8ba83891f59049e01c811f234a00ec0fd87df0a5a00e40c192e10076049c8d286eb091e0dcc3c7853f02760e948ba8159061a5904448430d8dd64b84111800f061a284c0ff827b02123adc1cd430da5c20dcc1d192830811049e0c1803b0072047c8d287df03f60dcc296896d12ee1904376848f024d060e01c811f234a00ec0c181fb828e009c28b4183807246941b9803b12da04ec0c181fb018e03440ff41fb823e17aa0c1c03925c2060c15684108307556401cc03900761eac54c41738f4214b40c1810d00e20eec4f281731d763a444188e84821b043414f829320e1060e3d0852d038a075c87290891062428a0b9c4c51071048e1d788350b920e744a040ff81fe1ea206fced30b1100e654c80df007208b401d878f0a7e048c11a82450cc6106c213817306ea2db42aa4173881600e411680df0076048c11a82450cc6109c20d81730fbe091c00482bb0a5a1e3c01f831516da15dc1c6830c824705cc06f840b00720d1411687df071e060c27c809f0dc5037e54c8173081600e41a287df0a5a048c0c182231152091c00480df0722123c00780f303f635f46bd8c6f1aea360490390b2891f0f4c261889681bf00e4205834502e61f7c0918183046a08b41228663005e091c01d853f069614b43c7878306ea57fc01f83d31056037c38342079d4e3a6473290e11d8d037e3bd915320ca037c0ad859883070e3c16383770501048e11682bb0dc6048c1ca4173807208b420587df0a5a00ec3b2817308de060c10384d1048e) (q (ReplayFast.packedGroup 6 0x7b63198677209619320c8c4a30322164c0f6428f8f0a2732101c01d005e00c4003839d0072190c10186ff017a1c3c17180cd01ba02d40d19488840710741ce955f1b05047e25185d90b9a33cc66683e31b39001e01c839d000e108c08f929f113a106c26f411f873a00e4480839d000e108c0188427023e0cf4477828e823f001c01890d1073a047c213801d0846141401c878f26ee09bc3a591530536037438780b5007e080c7c7844f0581047e003841b07a21384003803121a2007408f823f109d047e270839d000e106caaf803121a2109400e80390a0a1e3c29680670b8a311c427848b00920c3c03584bf023e0e341f544e1800e1a0c37144238126108c44e4487a1de43e424390fc89bf1c34aba959f07db22741aec64302ff05fc07d4007924a001a03acffd02da414a003c0751552001a0f6c3f509461dfc0c885390c6619442a640fd9ffe05c4762400780ea1ea403a945d000e0e7436c80fd2b1a08fc0c48e95089903f603a86d904de51741ce80fd13ae1134af98b1f028207b4a5f40fd80ea1b64137803f0a5a001c1ce955f03be03f2137c0cd019e1d2a0efc78f2abe16fc0c4838f072208d4122813701fe04544ff889c81ff17ac37d86ef01a603fa0c4c7850f0610b408a889c80eb01d411f81890e5a234a0c4c075047e077c1ce8105031209bc6d8844c84df00e424b407580720e740ef807504de06247fc8067089a12241ae848084df00e40c4878f0ebe1b74623844d00ce0224248803f072a0e3c06680cb019e04dc3c295ff02b60fb203ac07504dd13461928364889f0e340df426f80720e740ef81890a5a019c24086bb089901d601c839d03be0624003878f0a5a019c12982bd007e0e541c780c7019a01d409b87850f060ddc44e82e3013e293421642538f1e0224226919513ae19542278db3083e091c04f41df80720e7494f889d03be08fc74a85c484330864195825284331d2c13788d083bf00e4017839d0b8a170c0a0955f09c2533c42385890a0e077c10c404787ea28cc2518437295a011a003c0070dfa2e2411f850109a2454c387812889a34ddc003839d0126227437e8b89083a08fcaaf80390b8a041424bc9d100cd001e1ce8093113a1e3c003842a83230644494449180ce10a604482bd0901001e1ce8093113a007400388950cde1bf420e955f0a0200e414a83ed0386019c7fe81af28be54c43a59153271e413a1f6c3ed0a5a14bc3af810709110fb601c80890902488c03582bf056e0af482784151e7a2dba003c0070c0e0e74049889d083a557c214802f0a0225cc16e93770e96037490e4007873a024c44e841d2abe001c2df419183220fb461f8cba814300345a9900121f643c487490ff01423d5a003c39d0126227420e955f085200bc01886f90b12056c06e86f112e60b749bb800680171a5c00582c88917125cafc82c88903120424584912212121488243e78902168c2d08dd1091612441f390e8890317a42409107090e440a248c49108fe444a264c9dd075d12fe004844d0bd2447c88690b5208212fc5078838891f0afc9f884c888e311c42478dca899f271c6dd85d1155d13164c28862894b28cc2d384a284c3073413044a3927e32e41f183e7187912761658753058d123e21984371b5111c621a84371b19027e04f870b10220ca219ac33502bd11ae65983b71a65116606e80cb045911463c081150fe90ba686090db05d23d5a21ec06b0d5d0f7e1e9842d10761b8a18ac067062a0224371846f02be00421eec1d909e10f5e23a8126830f28cc0bac1751ffa05c4761417582ea061c723439d8f1e00e43d7870d13320edc1b440959c3205c404a439babee14c407082e303990d8e2e885d71b250d76083803e86af1eaca124337920a0adc085430d819a0a0217cc2f9030205b472342f99f7a05c47354105807e488c082803a85bb2aa42e242ad86ea20240bf8172823f311c2e283910f0a40bc3c787f1007e456c15780cd209e1054aff811f16dd0a8e20a904f18950a3e38483370dfd092eab283da84933b0c24190ee845b0d94b19421982b618342cc4207a00205b482a41f388f2324413141c79d7205c47f9418b8e86540a0b9c78301f62022003c2e3000d048e55285d11b35047e27581691e3e3fc41748fe681ff190c51a91770e9503ee25b92d0817b190c38340619a6a062c1ee85e11bb900fe858916300960e5201dc70f061100e601d803922b601ac208403b80720e548f78411007241bc1ca403980723e4401f92e100722afc1b9811f0f1e018412692370076024cacf8d82807700fc08f8373007600e43c792e100c208e40eb86430b29018607c803f80723e4401c803b01fe1b1401f896f049a018438c930b0bca1df442b841b237225ca01fc0ff007200ec3c7803f234245843d491390a5a113405e8091011a024c06380d101a60354116903b0bda4a6440f816701f60c04091948d071a127207dc03b007e00e407f878f227214b48d0844d017a4a640b3822d018e034406a80d3103e02341fe8387250e03ea0b3c093011a00844dd40fb889a05ca05ec039007600fc8d080ff0f1e44e422687a903ae39c4018802f003a1b9c41d846f07be376c280840d03de205c205403f81fe00e401d878f017a005c01580c701aa08b481d88e701f61bb401f8453099d02f607f80390076075c018802f003a) (ReplayFast.packedGroup 6 0x4540dd878107ad00361ce801d071e09141c88137005600e40a082470446563400581130012019c0068047267a11348748067117a11c2023c4a5008d00761ce800b0f06045444e801d006e02241ce800b0f06045444e801d06f20ddc0038039072a3a5405e95e728ba46e48b082ad03e611340c486f10972047c0739143087a00fa073c7a90d361134af3801d08b2068c2bf80df010e18ac13481e30fca19ac9db8dbd1a9a1c7c07b40df8c4a53d205ec39d1d2a0de4044815f00161e0c08a889d06ee02f4504840501bd02f61ce800b0f06045444e801d06ee004400586e281431344116832b058102261ce800b0f06045444e801d006e0e7400392ed00161e0c08a889d003a0ddc3c780112c021b8a01bc38d047e004e1bc8043055a02d4a5f4011893a213c186803e801b002c01c820280170e74005903b113a00e40038375205e51c43f08245236652849bb80370f1e0034008933d0026109423680f10b82019c24591330c5d004e34b82af0b82019c22684888023002c1ba839d205e52840039377006e17041ed81b103321cfc308862d226606ba006c037073a002c1ba902f0fc252849bb82bd0b8206ba005c03926ee0e74006958d07220504008800b113a024404680c701a6004c95d8365011228cc17489368113004c046809101120ba449740899316128c2ec898c80eb019c19085c1090e44cc0ba400b8c7e00343c78f410c7e00441ce800d0722050409b80372b1a0e3c8d98245046a00e49bb800b055e1a5c3a082e300ce170452691330901002e31f8011073a00341c88141026e0e3c1228235236656349bb803900ea002c3f48067149a1222005c2c90016480c526849080eb0e74006839102824ddc01b85c080230e740068391028200dcac6838f23660cd401c9377057a0ac419085c1082a061c00888d911390046015839d000e00e400680372b1a0e3c8d98335057a4ddc1c881410b82018c0fb81f10f1e091409b823503ba019c259933d0736094a006c08906f20ddc0039377006e0e7401c815f00222274047808d01a20354473948d03760e343089641001a034c06381cb059e43441b282c2801b004c06a80d3018e024c04680170122039c93682cf2576063c22a800d01422d4c2cd862521f900461bc803702be02249bb8039017a0e5412380eb06320c842e08011057201ac03a40eb817a14440448007073a040407340bd803a00ac1bc803702be02241bb8783000e4ddc1ce803902820e3405e841b08da536419085c1109e434413987f900ea123c03140bd8112039c9b4832b071a0e740a0801d00560de401b83770f0600e400393770e7e1fe405e4075a09e288c03a8a3307ea1ac446a40bda6ce057c03385c100c6041401f81070fd229342404089806e0e7401c86d30db2019c05e889d002e031c06a88e7007e11cc2e0845301124aec29840bd803a1b64369837906ee1e0c01c8037073a03ac211841b0d0e1a0caaf85c12c7a4cf405e810b0e1e47241c682bd019a0e6c18a410b86ee1e0cb1e80bd0e1e0b8cab480cd007e07ea075c6d90da61e0c003839d01d614441ca861902030de400e802b0e7e1d0415687f9037206fc05ac0b50196068a075c37900721b643698783073a05040758699056e019c99e844d03be0a3c08084f52bee4abc7a840eb8d0a0e7436c803706f2057c0a0878f102a037e2e08321082a267a01bc39d0f1e00dc81d83750fc240bc44e8245026e20ca01bc007073a38d497680390f1e00dcac6838f072246cc11a8245026e037c075889d19b2023406380d303760d94093810b2a55049e06980d1018e024409387810d2a4aec157826081d700ac0d440df873a00dc1c88137071e091411a91b3000e38d401c80df012200ac0468093018e034406980d5101e114c0758683039503ae9768067057a049c3c0861924da1c340e681de81bf1e3c0d44037873a001c06f8377007203ac44e8219018e00fc01b810ba1a2072a075c39d000e037c49286bb08de042c71a878f089a3cac14740df81d60e7406f81cb1139037e0758039000e4bb4369839d1c6a1e0c3c2802b003a11bc47883370c320e5499e92ed00ce11340ef861f2bee037a075c6d3000e0e7401c86830d0a086400e802b25da019c1bc87851c6a1e3c96980eb02e632d42c4861f0bfa3ecc0d181bb2446134c26683de82e70de43c2878f2aca0f740ad81bb01ba02bcaff817284330ddc3c2889d002e023494c8cb5101d03ae22687830f0a03ac3d741df810e05be45e8a32800f0e74003903b294222740b7933d1b0506be12583db0362018a0d3c72b07b105be1ce8007207622741ba958d0c861f841228235294200e43c781a7035e05bc0ef820384de00fc10c41dfa8be127c2df416f8f1e20541ce80072942069c0d7852d0fc2091c22686d904de0ac415e82bb207622741ba8643205e092c01c83db07b205bc0d886fd0a0a03bc0ef8ddb052a0a8a0d3c78f102a001c1ce83752b1a1e3c01c94a10fc240ec44e8247049617146238203034e1cc4396800706ea0aa41ce94a1188e171401c902f049640ec1ed841502de06c41ad904f1169069e40a844d00ce069c29683e700920abc21283eb097d080e1ce800706ea52842e287e1048e40ec44e80390f1e0af482386e30d06408c40a841f092d001e1ce8039000e24020d7c2dd035d001e003933d0405))))) (q (q (q (ReplayFast.packedGroup 6 0x343c795cf016e017c4b6813b0286190c32285eb1f5a45dc068860d28a6509207ec373074653fc07e40ff81fe026c00380fd02020dcc10294ff074d040607f80a081fb026c07e40ff813602dc0a18007027603ac2f583730f1e03f411a84510f0d03f69708006816f4694003409b816e2a6405b809b001a0d5a05bc5fb0135028600684e8810f1134007858d0b7a14b4043409b9f0a02dc050803906e60e341bb83790136051c025816b08b2287c080878f0f0620740af800d27f645844e5800f0b7e042c3df85ff264e13241b440a1813602849788114814302dc04d837906e6057c1ca81150f52458415e809f8b8e1fc204dc0b706e60ddc01c878f01362aa48b085bb013e0e340a187af0e1e03f48b180a10f7903f606580cf0c11027e01c809b22c216ec10080b706e61ea41bc815f072a0af43f8409b8136003405b92bd06ee0e3404f814302d600461b983770dc6004204dc00d016e04941bc837302be0ddc01c851102d603f407f839527a2186ca2785c700121b8c04d836913720f8410340ff81fe08da083c6e3020d02deac680390f1e0e4405b812303a6287c8b6816b020224540b980fd0f0e18c408a87a922c2272c34d85bf01ea008c1d3825f05620adc15a800f0b7e1af42b181790a16187c3dd871d0eae22ec453888b0d7226fc3cf867882f305e44258e19137905e60778021013212ea0b9c3910246287c0808915001a4e449fd87a922c2272c2df800f0b8e0e3c15e816f81de049e30f87be82470e440a1813b0f1e048c8b0854f0b761e1c2f580d11599048e006811f824617742e78ab8822b00349fd4113801e171429684750901041e2e081068217266c14041078012003c226832108e2443204dcb87151a33dc68d8cc5031a026c796409f87a2027cac94101ab0e0f4207fc44307a103f617180dd01c21d1407e4013a91a004a07ec57f0f75011625d8704801b3e1400695cf001a59041e880450882203400683d1008a1124123801f1439011600682470fc2011204fc44310c9016631b870b2c821e3c406841d083e0ca2022c00d048e0f44b20897b001a091c1e880071b66465404f839300b2011440882e30e8a3e6204fc00d048e0f446d991950c6e1e3c3c289d7013d039e15883a281b309b41d140d781ea1ce201bc5eb02fe00ca006c7df006e0dcc91387a1006e035c2c580ff01ce03648d2813b028600e455f837312da00342f5870d018e558c07e80750bbe142c79288fa81d7034408a815d2a5d039e01b80ff01ae03640758235048a039c2fd956281b300e401b80ff157e000c1b98101046a09140738027018e03441d181fd02ba0ac415780d881cf0dcc3c780e7005e198a080c0d7006e03fc1b9878f1fb2050c09d89c301cd03fe01c80d7079a24e207ec9eb035503de2f5803308561bfc382874505c5035e01c803701ae2afc1e68f3b133103c62178e26816b193444288bf016a1e92075d2e1006d039e2f58787074609b43fa40d7806e0dcc91380d681cb3fa43f5872281af00dc1b9838f0446000c49280bd1436232205ecdb70b9a039205ac3cd135901e61e684c480cf18cc33c4037807202d401b94a1124a22f201bc007006e16cc0074037816a0dd400387e1046a00e401b903b048a40bc1ec892527a21e843c780bd0bf604ec43287f50f5e21e42f580090dc61bdc03380791eba20640d6904280cf154c033842c817b00e44928850816b00e43c78097102a1ebc45e81410606239c1c895f10085025e01c8462806f00e405a8037012e02f444d83b9132d02f601c929f07d9025e01c83ab006f02d404b81411d2a0c0c473839113ae00da002c70d0e7a00143e9838a816b1e3c04b94a1102a360a04bc3cd00721e3c40a9422811315542328f4c80ab064c1314043802601540214087945e11c48834083810605e40b68f6281073dfc0b48fbc80eb076c0fe862e801b1914006406b8b76020a033d091204e230423c404780ce011c1244067a1c63aec24690e680c705d431282f8808f126423f8ebc807f11244c1400d8bd603fc0488a34800f1e3c8238006801752fc05a8042800f00341ba902f073a092c0039471001600fc03582f8801700341ba878f07b200fc02391b9102a069c37b87a9000e0e740068375205e01ac125803928e2018ca5087e1048e11341ed81b3001608d41548137048a1e3c15d81dd00ce187c05f8075107a1ecc0e383ff2a62025c625407580ea1ecc6de407580ea060406b4075a0ba418c2418e7a80cf03bc0108726808f00348178375073a092ca3887e1048e528400586e3001217041908a22807f00341ba839d205e04dc3f08245207617ac44e878f29ad007628e851a801b00e40058007073a00741c78391044608d41238245025604dc0a0800d23724bb4386815f089a011c03a889d22ee11d404980c7007e019a035c03f00d644cc3574075801600e400e958d073a0e3c1c882470282001c00691b9026e4bb40af82230256011c11a864303e61e3c3d4870d089a4bb415e842b00cf458417c81b50c42189407e808700422962023c4a307ea070c21b8190801b0e7400e8391028204dc1c78245048e08d401c800b0f1e00340af8067113a45dc95d94e702de011a033c14100721e3c287842b09be22f49fd40478dc601d2006c39d003a0e4409b838f048a08d40058007001a22748bb808f011a) (ReplayFast.packedGroup 6 0x2f2438a834f0c660a6c15182450e3a071c5e78933226e22e445f85df110222349ec93db0cf2170412f83a9186e45bcace855b046e0b02151c00704d10a6e0038bc90c661e8499885b30006040411180b4852b521c9c64269a86a0f0ca1d424992a2172c4a740fb81f610fc25b82f509b5090e1e48242846b0f244da4219a9a20a3a0f2c09108cd066e1e6821881b30df406c40ab8e1a02ac0cd870d087e12dc26a4035a576001c5008035096a07f40f881e483fb02bc83b8269037507963fc834d05b60c120d1c70d09b21bfc96880a50a1103ce2298019034655e200ac2330482005422f40e38072038c35b864701e5044e06d880a81c7025c7c881e501c60f242ea823481c73cec04b8f9102464f9404b840d02462e5c355824903de07d40718113126622fc3e781fd08150a3e49988bf0f9e223445c88810f2218cc8268e2728ca46dc38f86790cee0d548fb839e83fb1c340f7832d0ce64e7c46381fc81c71c3446380e30e9d0a06a788bfa84e7135c0da855a84d304646f041fd896a07f211fc0312771066e11f819a81c71c34071963684c7294c130c5db174d094e2e88b0e812f025c1df83c9022909263d08844848f175c51b42458a4a1dc43b6423f85c20e0208ac11514a508de21789a6810f26bc2eb8086846b0efc5d2422d86de0b7a02fc3730f1e017a10dc76312f908661e48bc4842f16cc998420781ea038c3de4205879a224a101c73d04ea05aa0fec71d0dfd071e07a872f1e42071a0fdc63d1051071e33881c70f7507cea32847d20f907b6003951883cb0f24a5241df8c66516a0eec73d0109076e5f68bfc83b3261c2ec93e8835f191c0d741cd800e274a0e5c00712cd03ee32180fa81b7150406d41c78e2a0d0a0e1c139042d07063c4860a837f0dc45dc41b986da0dbc57441b38f1a381a0d7c439086a201a0d6c7a1080617745f941ab8b2e0f0ca4941a986c614da0d3c7950f26220c4d6409ba9260f1c04d41998f0225ac2ad41018202064e1e48942832307641d4418d831a1d520c7c37d04f506361e388c2831716acabd417f95ee05e62ea8aee82e72fc42ec8c0082470f3c30241158ba22eaa089c3c9277d04069708100820b1e8407b8007079a0f3c58d41018072040207bc72901ed03e609b83730f1e08e4064882f0b06567a07bc10506e6001c3c780f7210e4a543de8c3728f103de3ef878f102a1e3c703878f020a03e40c780f702f205041b9891f027a001c37281151092048c0c581128247001c09140f786e6001c3c794d3049a08f4385863701ee227c986411586e6001c3c787af102a1c3c385817d022a045e09e8566822b03b408a40f78e16590407b40f981f204140b9811706e61e3c3de87bf0b2215ec324417381f204141b98007022e05fc0c7820f009e034c0c3817302f2044650f8110830f0dcc0ab889082ff045c07c810506e625b429f821b02fe1ef207cc10506e603e42904117aab2041207cc78f020a0dcc0bc8117067203e40a1813b031e08e40c386628313024404680c701a61e5a0c3c0d1030d045e0bc810506e6001c0c783a3074a013c06e802281f305e40a1810506e6001c07c8567031d03e608280f9031208040c6817902760dcc3c781170672063c3fb83a301a20abc1c1411782f204ec0828373000e1e3c08b87870a82063c3e187f6831f4b840824117820a045c0bc418d8312170a08bc007022d06260bc813b020a03d40c3c15d0b21048e03e86e90636048a0bfc0070f1e1924aa14179a34a04120b9c0070fe505ae31e963c824b54fc1e694b48247003c2c685bd144104560e094be81c71d143a180e2821717542e98b90820b00e408240fd81fa0f3c57c40fd877a03f2083c00705ce258a082c0072a7e04061e780070d4903fe59b85d3168903f61df8af881d720fc4d840e7849a0e3a072c041071e08e433140df8b962bd205ec3cf2a1d026e2d8859f1681021e2e58a4080b326cc2e885db166d01265a885d7148d00360a184e6800f001cb10800c8087346c2e68d04802717446504007801a1ca400340119cb61efa006c925001a0dd43f080110026012400340138022026c006902f026e1f84123822306ea40ec44e94a10f1e548407287a91552056c15e8f8f22c21ea434d82a9089a003c4cf866b017a2324264904d0a16147c44087bb114a5622008c09b001a528408a400d9f0a00346c1809b0282004a006c09b001a4bb471a8114801b026c0068043002201640038f6906e6573c8d292e1027a04dc11a80eb0bd6021c5548da4810f113429682950b7e07cc21482ef01ce1eb202cc16b00b20044021800d25e2021a02cc0110086026c006803928ba091cae783d10b1a170c23583950a5a01649c882e5020a449c80b81711dc50046021800d0022001c1b992e127f6012607387a880231e3c8238043001a1ebc385801106e60e8c97082b10f52041a008c09b0f1e1ebc3878013026e04f4385904700864e4406f838f06ee03b408580490376171c8b080108093012484582c081bf026c006844d001e041c3d4916113960af407685c7016f037c077401387220e5412280128087026c74a81412abe239c0f2823f072257cc021409b813640bc3f08235048a0dd405b83d90f1e08bc37a87ae816f0dd481d878f02761fd436540a188ba07b204dc0a1013603f400340a18142026c00380ff06e6)) (q (ReplayFast.packedGroup 6 0x11ea002c7a1042e0f3405480030f4201d405a8bf307922f0479b88b91102001203ac78d002a0f344af87a1136e000c5e78295117222dc89a80ad00ea411c2b99535273650045e44075879a00544af8003052a22e40568bc10f4202ec5f988b710e644d403a8bcf08f654d429e94690ad21c740a7952f07521fa486640ad91021e844db8003045602b48268785244e2f2205dc3cd016b173c23d40ad91020614a1389ec800b1e8c00a8003000a1c341038bc90a4e03c48d440a983360f342e5847a81374a8ca0e40898cca2c2a03ac791279101362e584aa808b191c47b40158e1e005201ac23901f6198a00acfb3002a00d47c88235002a46b404d840a806b0054044834b036600d438d818c806b0054044834b0c8e044400a8089069606cc0c58045006a4d6c03a832d009a000c3bd9507031a24cc05788bf09fa1f3c40b875b03de142c0fe84dc808b022404d80450485026e38d82fb0201011600a80890696191c0888035002a4d6c044834b06a20134323877b2a0e026c02281010c7a13f405680a8808b14fc3c6823f11560bc418f8259025a011204dc035002a4d6c044834b00ea0cb40268003013624cc45f87cf0c7a4e7c38e85f10fa61a42054c53f0f1a151c1018828809b00549ad800301120cb41a58075009a1e4c0d9818b0f4a22fc3e7939f0e3a1c7c3de95068113102c00a4079848201e40e3845e80f31c6c07d404d879e02ea022c63d09fa0112025c5d714c5005601a80030f4226dc1978079002a012c13a9303016a0cec12088b3058a213421b85731c1244e4044404b802a01e43d089b700062f24981804d0ae6012c45985a7086e086a025c7930abe1e842fd87cd179e10bc38f828f1c4e0a5c43f848511120aaa00ac0790f420cbc4db80350336005413a80b504820b1c02585d31166058c09680a8816b09d4560884f100655c422f40a9802a1e844db803502c61e34981819b000609d42d689890ae61464197864717e614b421a911f22120c7caf9884d04d6069a00ac19b02d61e849818bc9033616b446288b91102131c5f9871b117e1f3c319832f136e000c13480af015215cc1a781030446005432740a98a3247449c3875a80f31e844db80350006191c03c8275260616cc05488b30b8210dc886884d04824e5441b863f0d2902a63d080a905a62fca00ac42f002902a601a87a1136e02a403c827502c6035c05a8223260616cc15786170f222f3a06bc84d058e21ac42740b585a606b203cc0a9179218cc98185b300f21e8419789b7006a000c38a834f082e1dd43b78bf30a56035c21a93cb179d01e698185b3179218cc05487a1065e26dc01a80030ae64ea405a88b9117e088c440888d0f9e01e435184c7085e07cc5f98bcf0e3603d41038805277902a63d089b7006a000c0cd81ab015209d44c485730b864c0c0e08519223e44e429640a9806a000c0f887a103362f240d5897d11722204319930312d22fcc2e188bf0f9e0cbc4db80db08ee445422e81dd0ae60d3c12280a9022608cc081424584022a1c83541dd8c6614648e8864b223e1d6c111842f065a0b2c899855c834f1e3422f8855105d01e61388922806b00d43c7903700f104460348306814f0dcc1c7823902224692042c373234a034401183a4806b01e401a87a126b626da03cc0350f42191c3764075879e0f2457140698052005c12c4035834e00d436b935b009b0d3c38a800700061e843238bc90c661e4c0268525048a1c7403480a70612040c03a92230b160b043d2825f298101a60038bc90f2618cc3d093310006088c8d688b30b4e10dcb1c87a4809b001c3d0871517e617648d688b2806b39c432387a10dc609d40d38069000e000c998832f0ae602240ee80a7010a2f3c14d88b30b4e24cc45f87cf00f20b5402681fd006a0b6c29187f885371e8419785b50676036c40183a2810b021407a874683bb001c3d08069034e0cbc9988275044608cc12081dd179e1e449a888b30b6a3ebc0898eb12ae20512044c0070f420cbc001864717e60a6c08085d9116611a42da87cd0a7e0cec044870f06164704af988110b0211842fc80a28537001c3d0933117e610d428a8647044608cc1208653110a220445f88a50eae1c740428bcf126617642c588b30d7e1c3c3fd85f0840705144ac41a79ce2001c0d381f182d6066a0e3c80302ad069e79d82a8802b03ec00a4069834e071c29481c700d2069c323829b05461e8414d85c1000e4cc42d9832f038e01a40d380030c8e1b8c2b981f1065a0cfc1018295117e1f3c1768034840703d417941f184ea001c057810321a607c40fb820285370b4c03441c78f42191c156834b0536071a156c069000e066c169816b8ba622ca034c1a7055a14a415680070f422fcc03485d9116501a617380070f424cc42d981a70c8e1b8c2b98275055e2f3c3c880690e3a1c3c0b542af800e1e8419780f528020824ac580a2855b0aa49ad82a906961e84323829b0dc50aa63d0800717e617540cd42a3869e1f5214dc27508122084a9d9382846f18f443483a30f0a11920d3ce71034d080e38782cf096605aa0e3d35b0dc5069e00380030f424cc42d981a70dae09d42b981ad0e36071c5e78295117e22dc3e791350f221e8499885b3000605ac38e87b7226e4e7c1ff83c92a69071e38d8202834f001c3d093310b66000c32386e3034e) (q (ReplayFast.packedGroup 6 0x1bc80f92ed0b7605144c88453257e01e6063801722c6034c013809125760c5c00a816680df0024013806f0f520a1403c406f80122aa49bb809101260354069874b0e061c344964055886a0a5a019c37f2ae1005624d8492801754eca554009802a1dec00a80050012002c01995e715764bb45549377000e3e4435c88530876115c0ec84ed0c661e6438f822b117602844df4033a7f6133c38691fd10fa231c1a28673100a12d40d191c28017001c01e878926ee2aa4af3881501fd002600a800912e2001479d80a48013001400a806f07fa0a0c004800b01622aec0d4400b8f52191c057807b10fa0b648b187ab01b21fd400395e704b62aec8b0937b0582002cab486730ab6015409c85eb006612e40e1400b852257cc00540af8f521eac09f80af0ab601ec61b40af8d16559c03cc07b075100263c6800900f22054a1240798f1a14fc07a944f022202bc03c825c822314fc506878d208e04441bf815682230e24080d433006d03d61be826d22ea0874110400980de1e343239047001103ce9c183a480131b8c00485c306b2181c030912280df01bc3c6881526ee02967c8811e80df09d41d1878526ee0294079878d00de07ec506944680df18f423784b700dd03ce9bb944e814b09d41d1837d0b8608dc06d944e80eb08ac050406f887e10b200ac185000e00543d592ed035900563238015030a001c037820701ea25c48b08075078226d43d195e703ee4ffc386812706ba03cc8d44075840e25c48b093b7098a1c3409380a50f46579c0fb91a906ba07a422981b7003203b2037c075030a005408086330f5245842df8647001e1a6c2c58007031610d4037811302223024609879f08ba14f40a6888f0ef219ec1b595d4829b45842c58875234e177c3df41118c660f04088887f05a647441158b8480df062c2178633000e14642e5814d2886301c5e1894d05a61e7c22e81eb16ce44b445288a7115e22b4440885b1116210c43d91d1095219ec15584070c3a0d540378721242648f20a6c633078250e468487a305a61e7c65e8b8306de08ac0a6819d054d062e31980071c4e21fc443887310ba062c0888c0918261e7c22e853d0ad6129a088c3c11a16344c3cf853d0f4604420c5c18d0b96301c1e08d08822733d41e08bea820306143d486d9000e062a03ac1850f521b6434d91610b162aa400381010c66044c4b881ab00e9044e00381851552044c2e594f71a31063622e879f1c4e21fc443887310ba4494253861502e215b200ac185002a4bb400387ab035901d668183c1180100560c28aa90f12001c00a91610f524ddc2c5869b034e06cc03a81c1038e2f540c68bc0838f17340e386a3086e2f5a0e3c87f020622240ef8bba838317641e081c1102a33c20e0c1330b1614e42e6810b086e1f2a03ac54b00ea0f040998ced1a2210dc29c810b82161a8a0d9c633035754941e0813319d2343c21b85390eee15320d3c5cd0355063608184370d45044e61183c11a45040669783c1186100560c28aa9000e0a0c00a91610f524ddc2dd869b031a069c0808799022626845df899d1a0633e438f845d03be028414e888d111608ac2f988cf114e48e43ab83110eb1044e1e08c0102262fda0d6c09b07820a02080cd070782301200ac18526ee2aa4003818b002a1f2c2e587ef19c500560d680150202344c6918d0b08ba17bc14e41018d420f046048113184500560d685cb002a0f0468481011a3100562798015183106b60d685cb184e0f0469341ada9f234720c5c18b0b9606ae68b83c1182d069e68083c117fd06363ec8cdc831734841e08c20830b0014003818b029f06140a7418b800a062a050c6a10141062e003878d28a2173c40a8bf2830b1734a28416b886a0bac26341638b9651420a7d4071a09040e43f8881226a2294081410b8216221a096c22b00c903fe1bd824f1b4e03fc032411383be223444588cf114e040a088c7c9197d042e438854c82071c7c4d29238820314642f3853481ff230c115810b132a2e62055c3e90351005628c8534800b005400280ff0c8e005c014825725c202ac08080048157191c00a8005002e00a407f825725c202ac00240ff81fe001400381018f420cbc80f83c911ba17444a740ff800a001c055c3c904910016002803901fe08d40028f91015503fe00280ab07923e4479d89428157001401c80ab01f70f2414040ab800a1dec05580b5879250ea055c0ab079216c4a5340ab81560f2405a85cb01af0f3c56e40b5879e2b6a055c0ad000602d41e480d728021c94055850b01e2172c49988b710e62f646108c2329660a3a078cc172236306206bc0ad016a0f24002878d01f6157c29f8a0d01e2172c06b93e51845035e00a8003051e035c61040f18a7e28342af80050f1a03c49f28c1881e30054001828f01e103ee05680b50792000c49988b710e61e44002878d002a21dc89b93e501f6308c604871f05ae308450680d681f7000c49988b710e644d43c8878d002a172c6038c1905ae086450680f1982e035e1ae81fa816b0f24a1f40ad8792510a054c0ff0b96173459c4075a7ee3012002c3cd000a001c1e7807504a6081203ac005000e2afc1e683cf2a662c2a002c3cd0f42001420185d108f5001600288b3079a01d2002c7a1015200147d78139067616d41e684ad01b602d45f94005879a001445980758b9a) (ReplayFast.packedGroup 6 0xb42e58d15287900b660f83c11a3d005600a9373000223948b0801526ee46742db80a10081005600a8edf22c21ea4000802d08221d9c0a685b711c900b600a802d00023b7c472402da2c216dc554840b069200b200ac015006a1e2422d8d8280bf02c4143829f1cd1005602080150225012614383ae80830054088403591d600568b080150b6e517400088e4802b1ea420582b501561032004cc1f078a2d2a002c81109b100063238009002a0004014801725c2095c1678015000200a400480d304f65562000c035002a000400480050c8e010455f92e1234a011407c93fa808300541b98521002a01041b98035234a1e3c19c80e4808300541b980090c8e1fcc00a83730012191c8d292e10746050c9534035802a00d49708223234a04f409b8009017200e41b9800101ee1e3c0028647208e1b2c07f86c10dca151408e809d03ae083c1b0921b1d6d00d605c8049002a0dcc0048647006a1fcc3c78faf027614fc19d86ca806b0dcc38780a725c2010401a805e817303cc00a83730012062c00a83730012191c97080570acd027658c8b5f013a2d6a024c0b900020054004800500922afc0c183cb1a4901260008009000a01241e5942e81ff34cc1e58b5c801b04ec00640f3a34a005205cc039002902162ed8c02802b021400a8005000200244db808f9f2229942e88c1a802b0f140048001136e001400a8f91148e17445a440858002001400a80690b9601de1e28c1a80d30f14612401580020024002823a80030054068802700020dcc03492ed0ff901a60348027002e46940a38039253d01a63d5808480030054004801701a6034401580270c8e000404792ed02ba45843d485bb08a6040c07f8157086e01a436a80b880d301a4063801700ee034c0c4836702ca3df407940ff811e458400a901f000216ec0c2408f802a005c04780010c8e002403480c700ee034c01487a901fe467413d80a50ed6024c32380170056114c04684d711e503fe00a86470f52002437382cf002a191c0478017022e031c06a87a900121b9c8b0802702960004034807701a21e2435480a50d0a1a0434387bd0c1a04fc1d080ff2a9a049a08bd161011e16fa081c3c51291023e00086470012005403480c7002e01dc06980290f52023c36a827b014a1d9c8d6408f8f56005406a9161018e191c004801700ee024c046808f0a66040c0dd81bd0522153c139892c8207035406380d101a626440138017028a07fc3f84001802a031c004801700ee0354068808d0056009c047864711fe0f04483916102064bb40ae901f0b76245c46b8149257e243423984531226000421b86210ac9040e00a8009123a172c48c4015822e00548b085bb0f1200243238103007206341e584c48207045c00a91610b76002408185cd02ce3e440c2c3c51369040e00a9161022e16ec0818f910309045e004801522c216ec02c87890c8e3e4408b818d9c0e011208bc1670b9a045a043c373010e46940c5c02304724b82081c3c5020506160c283c517f106161e2941081530f2c054416782ce0f141e58bc282cf059c5874015abce005208bc11715ad05b6b2286e6822f0f04585410387962efa06ccb0b086e2c1a04ec1032099021e1b98045013a0e4c0be804f8746013c1d280dd02b901161b98086802b0114004801522c216fc1b987890c8e036497091a5109204f406492a7042a55341d340d98c8e1fca043d2e1022e469200ac009002a01140438abf079650d2043cabf010d011606c804482cb0f2c1e28b62809b172c56d4045802a01140b283cb02ca002420c864702b20954026851908320d841e2807116c60cc484095e91d010596004815902ca172c0b3c3c115b505962e58b0e82b305641e583c51789056656e83c11621055e1e5804d878a2eea022c223002a4b840048647008a08941e5804c813b074c011c3a507460274011414da35a16fa057c0af1cce05c47dc413f8c8e0894277822705320a7c1148b670bc63ad2093c17b02d23902089c7ab0143103443e81f5014102e63c480b907510446205840d142646148c3843108260e941d4919d031d03fe7c482a51c5103d60ac83a881e741fc1528e84802b005406cc709237100b6016827b01570644005402d805a0df407940a5814a02aa050c40b001612849384015802a02063d580799576360a00ac0a110fa002c0509161002a1e2431e807910fa0204004840b09420e5c93881f51ea102c682282931ccd02be0b681811c8102ae4fb86cd1cf9029614c8287053e3a32050cabb015501ee061831880f300b400c802f0a8e21a42df40158f52237c004c0050c8e001c004808f002e009c00a895b065e3fa44c98079203e23e40a2812f00f60d2c168407b802e0244014808f2c16096c7c38f6f07aa3e2a03cc0050012059400ac009002a4ddc0038aa9005200ac01380171f5a45842dd8647002e00ac22980270296031c06980d101aa4bb44c8916301224aec18b807902ce05a441a40158f12381c00a406f85620ad40f2401580de2aa400480170052001c323844b04b6005413a86d905850056004806f253e001c0048027002e051455480d5018e00ac01486471f5a458c299807b001e028422992bf002902860048f3b125901ee06a80d3012602443a587030e1a02aa037caa90012035406980d1018e00ac0138017000e191c9bb916108ea)))) (q (q (ReplayFast.packedGroup 6 0x1e401e83b3000223b204dc09b015200041d688ec81530a0400380a88163000407e40ad90be2d2a048c00115ce0ec4580402f805e02441db83bb00722c32055c4370a2a0a5a053d1df14590286003806e81230eec1d88ad8805f00045798001078a0f2c5d4803918a10026004951708ee409c017815f033d02360468bdd0d3a2f6a046c6b30d4e30a2043c01b2c0901fe03f8087079200041d88c6e810f01fc046803900022e8c1df8be080ff023401c800100fe021c9bb80a0810f023401c800100fe1ea4043809101430a8456a409180721a6c36f8bdb007202445ee871f00022e8c04e88a30eb20cb40508bd923fa295c2ed897117a5028601c8bdd0e3e1d5c55d94a8812b1c6c094409380020f14166407f8f520234043803900020f141d88aed26ee1b7c635800f18d231c4738807f00c9023604680950002024c1d88c4a813b1c7c3ce9135111248e41cc8066812b2eec049c00110810246a2e89aa811b0004003808d03c22bb2046c3b70002001c0f08b068117050447e4087810e2f7c0038039164e0f2c674408780020ec4636407f974608ac5b8407d95fe0ec4572406f8002049200cc00103c6006490d8082803301fc03e80cb0032056a034c20b0f790186000942880a7084412d80072695013e0009472808f014c0bb8256808b1a0c90640438ee645d2020c0dd01960d9a01bc2fb06c100ce92b8b04805b0384935402b958e0edc56440278512037400b402581b22c4a011cf31039e1efa00bc10906cd00369bc87bc80172bac0a98b0c801311e423b80cf140d000e3d982f88003000cb2080030002002c00489a880170f041e58953000e2482004c0390002000c06a80c7012602340158027002e254c1e483c514522484554800925da1eac29989f10296114c26b8133088e2782004c003002e031c00083c914520f1449091630f52035406980d11322002c046809100de0ac415a80951269000e01680230006002431a857c801300040018007001200b40118373006e003401292ed11c900b6001802d0046061c970402d805a000c0038001006e00e4012916100861b14011800306e60e9c2b88033000e1e3c02088490625010e001802d006e1b14001800729fa0102016c0090006001c00088eb0049008e011804500060dcc01686cf297a15d41c8402d804601140018373006e00b4a5e8575068100b60018373004600dc1d186870d0a0184022827726e618d4004878f297a046c47180690642001c90d802d06c20dcc1d2959d1f8e413c027804700860414887808b0302120c83040698cbe4b82030c003004601141b98037074609dc9b9878f0b822afc0304045800601a4003804500020024af3802480ef07143644069800600dc2a1802300060dcc1d182770f1e018619c8864809f1e6c675402d849a4b82011c02d00060dcc00391a5004608f49704041a5c2000a01bd1a5000500b600a8002804b1d245ab83cb1a5500561b98007010e469409d804f25c1002601c8003800200b400187a900820052001c02d00c200240018001002a1c640008edd00290026004802d0da200044b880250b9a00da030c0031b6200b40018001002a05b43d44009a07200b400080090b960092024c0490b5d009660a83c5168d00560128014805b00b4020cdb1000500b6000802d07f2579c001402d9ce2000e01680030f42010405d8bf2808300b400180011eb20fda001c0031f2200b40c980031f2200b479d8234805b40e4016804100020054001800112e23e4401b8333078a087a020c00107f500de59d83c517f900b601b802d28ba053c001802d12e200dc7ac93b4805b00dc020800100c217340164061a9f633fa020c001006e000c4b883f2806f000c7c8803728ba133ca2e8f3b023d00de0018f91000600dc000873a806f00044b883e4802b01845ab4003800600dc03483cf10d9000e0018069006e0f245ec400380061dec00a400380823fe40014015806e0054998400380d200dc04e804100ee01a4001803701422f7c5ee871f0b62446c30a913681430f24034409d87922f8a034c037002a01a46b64077806e0054050933080d300dc00a87dc806f01a403b80370792035a01bc07700d2066c9f2807700d200dc1e48c2280ef01dc7fc8069006e172c1e48c1880ef01a400083c90b963052034c001002a00dc2fa8ff9289500de01b83cf006e005403480370b96005403b4061878a30b201bc01500c200dc5a883c915b900de01b80fb006e02b40308037013a029c05a853f0e2e111450b8a0d2972066409c8100813b00dc07d80ab006e00542e1809d015902ae01b8061014f0004a8d403780c200540008df1014e00f4055853f288e513c5068717088a285ca5c8139006d029e0308015000237c42e1803d013a513a030c01500c2172c5a483c915b5018603085cb014e0f3423d40a7802a058a030c77b0082146400a80a10b9601849ce85ad183a1d340784061802a0f242e58ded0b9602840308de50a321a9c38f8757114a20b405340ab8c6e50ca053c5d50b9600f4a228d9b142e11140cc8717025619a4a1982230516334a030c5cb0a320d1c03080351bc90286369863528d609d434a8505081619cc07a81550681027606d84c10aa25862020c001287a00541e48001289500d638f92a0805b345460a4015802a00b40ac85cb02cd00b6a2e80150002) (q (ReplayFast.packedGroup 6 0x45842e3806b012646e40dd84d300461b22013c00701ee0034012921b007201a400a8361014a024c8b087e10b8e4bb44e487a90f1e4dcc4e58027023603b47ac806d237204f432d80b680db1e3c01280f7004e00349769373139645842e38007243627244b8881d02dd009e07b800d25da4dcc4e591610b8e001c012921b13921ea432a816e804b0e5407b800d22c2171c97689c90f5246443f840118d0647cc3dd400d800203dc3d4800d016a1b44007803900da027c00a800701361464008803d004a241c2eb8a3b0282022c29680c0804b001c1db89030bae28e42ea808b0161008e01283b715e210dc57c4011813e03dc3d4800d0da2003c0038015000200e404d851900d202d4008857906c227cc0864011802a000407b87a9001a00e403680b500d2027c368800f000e026c28c802700e20eec1e581690bae299c01e814100220a34715401181ee01dc2db809f0f520034368800f0a32000405a806d002a008c0084027804e00fa034c06901ed02d6003919124360e52013c007265a15e40138e4d03023f1204dc11707760f2c62d400d81ee1ea400a8007001a1b9a01fc03f051a0a4c722403f9c860a947e9401f823204d40d880b880233acc0b88fee801b0544000803900da03dc3d48007001a01dc00a878f0022073400f9179000e02941b085e526160e5401f84c2803f1e0c0e68201000e1e3c3f8838d013619a438b80ea802303dc3d48039000e00040068077002a039c1b080b50b7e272c0088393003e486c2a9852d014a04fc049401181ee1e3c11e82510cae1e1c00887f4816b03dc09c8076813f000404f4069800e01a43d4409f813e001c01c947a813f0f2c00383b700022bda03bd16101ed00560e6801480db03dc307916080d7113403b401580d6041c01e806b0f8a03dc3d486db020e1134036850b233a4584089878f25da00544e5875d01f605143dd406b81ee1ea436d9161013e02d4094806b01ee027c8b08039007a154c0a740b581ee1ea436d809f22c200e42dc85b7089a1c4c05a409f80da142c07b9161022600e404f8001029504fe00091610c1e04fa04fc0f7233a458401c89cb07e215dc23a85b90b6e287c132406b939201ac04f40b5a55a03dc8b080b50002053e3078264829b000407b91610297183c07785c70401050e41c81af0866321a09dc13b1d5a0a4c847413b851a1e9a036c06d01ee1ea43c791ea80db03dc3d486db233a45840898039000e04ec3df90910002003410681430b6e0734264806d01ea3b3421987c51071050e0e680f70226458409d919d0f7e4244000820d0072050c0a2c62101dd050e2df8107027f0804077413b8f7e000407b87a90db645840038fb1041a04ec22692ad0e2602d4060413b81ee45840038fb10aa60302071c0e319524ddc652813b194e25e4032877b195504ee0718aa9195104e62db803c806b1e6401a41318d66043c91c412b876e2c22094d19d0029049e000953c824b1a840b5412380020a82090c001290101b6036884a823f1a9ca70411d82e2278a08bc117162e0edc08e4117822e04760008afc822f0ec401c8ae281a31b449fc409381a200e40498ad482273b7c00741118222044c141809282270ec4000807f15da1b740444111822604445ed4113800231a4003803916460ed4672411180020ec4634410f8c661c7c46588cd119e220444587cf0d4641f423e87568213042456e80010226309405e86df01022f6460f811d0b1604446108633175a045c61186a7181211740a9811f1396183c090842f0522192c7b3888702f6043a090c113184a401421a8abb17d5047e5ec81111842302422e8c1f022e308c61384f30539047608991611849042600081088223044c61293770221045e0898c2502221b8405e411180020442089c0012949044656e810987762eb2027c04f00f9041601695f8811f522ca9e808f07762e82081c6b30e3e077c6e3875682031acc39940f181e21e8403040ff96f22b44563822b15f1023e1e5953c80fb0184047807c81fb018403ec03900f9023e00393af000e023c03040fba722536c09040bd811202143d483b1077e0eec612800716a102260428001011202f43d48ca8817b00041e480bd000e2eb207ccafd000e2eca07ac001189e0f2c57840f380020a8457640f18002038ca8c40e58a260682070c00118be0f041e58bb7000e2c02058c001189a0f041e58ba5000e2bba050cba9000e2bca01ac51900690226042803d0bae172c04487a9012f172c0008ca0811300043d083c900c20384071808903da02c2044c00112de2eaa03ec00102462ed4000812300f90216044803901ca025c3d483b1014203840428f3b0f52025c07283b1014250c407040e5812e02843d4801381c2000400940978142000404b40e181c20ec41df83bb14ca001c52340e1800229e41e483cf14a6001c51c40db8bb6320206bc001158e0f145b040c7826204bc5d340898142018413380d7000e031c1db83bb0111031e06b80070002031c1e5842081af035c00080d90782098a06cc0010841035e1d883b714aa176c5df40a18f520282068c0010fda2c1a067c1691c6502867c8806181420182065cc5b0e3e3162063ca390177176c578406fa2c201ba05cc149028e015c3f040b59f663782054d1dd259a02ca04dc7830aa6207203cc56f0fb500f604d80390502) (ReplayFast.packedGroup 6 0x1b7c0138001128e000406d81a500021e7c4d185db0e221f1c38f807516e5011e4b880d8805b004400a802d006f175c090402d80220054009800f000200f4016802f8bae2bda016c6891e7600b2012c08901e61b8403f40158022004c0128015005e00040078789102a05fa017c789005e1a2440a802d81121b8436f869b000200f43d58037195a00b4657403780fe00040238037195631e46498049886a040201bc00100fe011c072803718fe040c63a4037800210d409280371931011e6538c97024a31f2017c0890dc201fc36f83c10002048462b802f18a22aec3d588b4805f049455d80b0802b004c3c480110782022400092ed005e1b8436f807f002a316c62b8c51102a16746268045886a131ca80811e802b0224009802f0dc201fc36f92ed004a00048b085bb0d123e4453a8a7714f629bc00a8a6c805f003c0008044804b004c008800f00020094017804580a63e4451c402f8782022400086df005e011404483c10dc201fc976869b0002011c61c8c5106de25c439b8c4e808f022437086df00fe011c976869b000245842c585bb0092312464c8c8f06de1cda024c0011392012409984370a76042a024c089000229b429491fd03f22dcc15f82bb045602ba023d2ed0d3600048b08cad045a325c2dd86330f3e0122017c0890dc201fc36f92ed07821a6c0008799008e18cc0179161045a325c2dd8049938a322a023c001008b315c7c88a74805f1c7c3cc92ed000204c408787b503aa00bc61c895d12c231441f781df00ea040cae584ca805f4bb40008e711f22292403a8a6e804b004c00883c10112000402286df004a315465180e31ce2255a012c08900260114370807f0dbe00bc3368011078200040128c5b18ae317c065851928b201cc62882310079009604486e10dbe39c4000807f008e00f42e587ab193e0004a2c80250059011e2ea8abb18fd0116007800101be2bda017c00f000200bc57b803f8026003c0008abb02f100be00883c1000200bc09085cb18a500be738800101d1004e00883c9002600441e480611f22025c027401180020454000803f00c2458400881090b7600ba008c03f00c200042e98011174d00fe007800115a2022434d83fd007e1e8437086d90dbe03e45d18bb1175e01145db81310f321c7c03288311f22102c0338109065a222c28c88a70eb50116000893b0ef500fe03e903901e100be5d385cd1755004600089710212172c5d5400f8506014c00793410ac21042007c283077603cc1e2828300a6003c01f81f9021203f48b0858b07760224000802f237201145d28011175e10d41c295e701ad004614180010da21b6c32e80110a5a0432022c283157603f201fc40d00a500be28c8513176650345d2400f80a610341dd80f3001e0eec1e280fd22c200040388057230a042401785b7008a00fc9d08bb30a3238da01fc001077603f40299161001e0f14044807100ae461401785b7008a284c36a827f009238ac1a9828d1c5900be03883bb01120f1407e805300020bfc5d48047005e1b541a98011176211e401f845d019d015e02b8a5280930eec00083c514a603f48b0804900af16ec130404980e2003c00083c5077624ec04480fd22c2284c8c280470b6e01147158287051a38a4716825508621b6c017404780e20eec04483c501fa000417f8ba9005e1b5436d8bb101fe095422e84791d0d00be1e28109077600049d082b31765003e1dd808901fa458400080870292154c01787ab0b76011c5099185024642ec13c800f014a01243b5819680a70004047404781fa591403f814901fa16ec0008a13230a021c13c8db1115659143e3852d0b6e003c2a991e9009203f40a485b70b76154c8f48053008d00be90d80870b76015c02c802f0125016600083cb078a0eec0848a531742079c8dc840f08220bec02f402f80ae486c2db8001272216ec01785530186049c8dc87c72c8a104417e852d01de47cc3e994610f7602fc01080910bde2cba02bc5b700024e4490d8553010e16ec85d80af00ae00041e283bb0212294c07f81e701a209f402f4057800216ec2c283b1048e0422029c789230a461c00787af2bce104c3b3876907a5011e2058126808b031c536813314a5010e32f916680831eac5f240378e3e00b44c786a2805b044464a94591945009e2ed8c86804b04b45ba40238baa042200ac437020100469b8840a801f01ec239400d800203dc00689710f521e3c012802300ae0e34008800f045e0f6432b82f700a5003e008903b29da009c0128023071a03dc3c7800d25da25c40218007243601a44e487a9002a1ec48dc81370192197441788490dce003c47482090ff201ac09d83bb02850046012802301ee1e3c00692ed12e2010c3d49161000e171c00891b9026e1974076804703750046012802300ae003407b800724364bb44e489710f52458400a878f143e08bc0a38657255a1b9c00780110cfa563c0774027804600e400a80070f1e00dc3d74023801a03dc0038025243600e497689710f5200543f0802311d206240138105005a01043de8045064a36c4051800f089a0532013c00d01ee008c47491610b8e001c012921b00d24bb44e48971014a24c4035402380721f840038025243601a400a8361014a009c974800d000e03dc4b880250f1e046c0768059001a001c07b8025243625c497689c90072))) (q (ReplayFast.packedGroup 6 0x29c7de40118006001401c8175003a0be410081410b7d001600180390002004c002802300810016008801325da001c0028391032a006a002c011002a004c11c92ed000e4e4401385bb039a0be403188e9016600140078016802b004400992ed000e05f40af8015003700748ef8082802b004c003919f002a009a00bc1c51d7605c47fa401580224bb40098011000e16ec0be88490a92011a009c7e1001a001c01c8001007e00449768001002a1f840068039039a001c007803300c6007400987d3002e106c054802109ae04ac5774017807211cc06a8857013100560af939106f20e4a009c0110036001c01c8001039a1f8400680250f5245842dd800f0daa00cc00e80170026074c937805100760052009c011039a00043f0800d0072001c01287a922c216ec007801d00361b54019801700260e3c8dc81b50f0600ec01a86990de63ce400f401b8022004c0038039000207343f0800d004a003c97680d3019a03740b08033003a07440e484b30d31004e0088007007200040e687e1001a45842dd800f25da5794015801301ba0584019801d00920c0479c801f0069004e0038279009a12bc00d80290062007442b801280570c8c02784af05f1009600891b90f52001c38587df0dcd007e0038326802b0744003835f05c63ce40154003800600e4000800d000e00fa001c01100061ea2009c7810a9e014a001c039004e40bc1ba838f0002010c12581cd002a1b2401c80070002003c0098aeb039a0054001840105f1004e1ba838f205e010c000824b039a00543648003030200040e581cd023a0dd41258012802b004401c801f294225c410040139236390a001c00f06ea00e400081cb001a00bc71f811d01c2004c0128e6f00964d1400a8e7b0a06000c73b4013802200040e58e6906ea003400383871ce6004c737802d15f619d402a8e7b01421d7c13784fb0b7214ca016c0110002001c3688af9005a00dc5788f3b15dd00be017805702e23f040098fc48087154c021403d807a1eac008402588fa009202bc4830049015622e8024804f001c037401fa05e007c9b04005889a016c956871b0009005601380148027009c0094043804e010a029c027045d013e0139338809b009c71e404b804e3e3a024c0270189011e0139174808b003c57b83b71621004600880fc8083009c3d7403380660be201fc00f006500de21a8024806b002401c8001000e003c58783b715e900be24a8024805b10dc01240278f1e0022012c00f0022024a011c65d0109005603c8472801f0eec004828301fa0054007828322c216ec01c85cd01e9003e00780150b9600041e58c54802b003c00083cb0776314a009c4f700f20c72008c0070011003e01c8009801e00441d883bf00fa2aa400a800900220ec41db80130ba63cec5df4015801200441d883b70426004e007801107620efc03e945d00fe002400883b1077e01f40079377002a30c40098c0f1856049455d8bf0802b00441d883bf00fa003c9bb8009002a30a40118c2f00fe00d42f18c14804700441d883bf00fa003c9bb801518520024000807f0026272c4e48c0b02a6008a00ac00900220ec41df807d0c260204007801107620efc03e801526ee00044e589c9004a252c3bd402580220ec41df807d00fe00240a98023001e00441d883bf00fa4ddca20800880471464309845d201e2aec29640158046005403f800900220ec41df807d001e4ddc28c85d3004e1eac0128c331822049455d8bf4804b4ddc012804a804f2ffc60280258e3e0274a6a402380220ec41df807d001e4ddc046401580220ec41df807d1576003c9bb80090c2601fca54852d0ba6005401185d50081008e6068c1100aa2f9a00ac01107620efc03e8abb001e4ddc00486130002157c0a980fb002a403c22e802317dd0056846949f2031003e00883b1001e01340044013801200441d883bf00fa184c040400980220ec4004800f077e01f408491610b762b5c2e68ada801302f400883b1077e01f408492ed0f120edc00086e10db201fc00980151782167422e815300122efc2ec8815177900262dd88db0012404200ac01500220ec41df8abb00f9005600883b1077e01f408491610b7602f400986e100fe1b7c97681db02e60054344802517ee2f9c0558c10804b00945f280491809009621b85d902022fd200ac01107620efc03e81090b76162c00980bd0dc201fc34d92ed02e600545fb85d917cd005600a804517c9005639b85d9037d004e05e801107620efc03e86d922c204242dd8abb0d8500460078001011200440098015004a2bdc36c8ca4804b004c00880890002172c012803e802b0044009800f000202248b085bb002a173457a8001011245842dd80150b9a009636c8c9c802b2bc436c8c888023004c01280110026009c4b88015006e004c0138971002a069400085f7005a00bc3238013004e25c43368001008e038c111895706960252023c5d7002900b601786330022004c0138971005a003c00081b915ee1eac57984bd15e900be009802712e200540448001005e1b7c258402f8026009c4b88015001e00040174027805a00540098011001e000401e80bb01121b7c000802707820694023812f01121a6c00086330bb630f4153822b1ce22dca016c0110782004c0168971002a06940078001004a011c34480bb12e24bb404480010dc2) (q (ReplayFast.packedGroup 1 0x1401e893d0072003c0018005001a001c022801100160edc5798b010112174c3dc869b01ea232c2eb8881147201744b780ac8023000c00380110032) (ReplayFast.packedGroup 0 0x90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36199 : (runProg 6 (evenMask 217) (s36199,get4 s36199 0) p36199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h94 h95 h100 h109 h117 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36199 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R Z7263 u95 95),(R u1 Z4 1)⟩,⟨(R Z807 u76 76),Z4602,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u28 Z1612 28),Z5379,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2437,Z6006,Z2437,Z2437⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3776,Z7517,(R (R Z193 u76 76) u100 100)⟩,⟨Z969,(R Z4979 u100 100),Z969,Z969⟩,⟨Z1821,Z5464,Z1821,Z1821⟩,⟨Z2643,Z6795,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z364 71),Z4130,Z7798,(R u71 Z364 71)⟩,⟨(R Z1123 u94 94),Z5101,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),Z5612,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6894,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4352,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u121 Z1279 121),(R Z5235 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2236 u123 123),(R Z5707 u100 100),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 Z2961 121),Z7074,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3531,Z7294,(R u65 Z25 65)⟩,⟨Z859,Z4674,Z859,Z859⟩,⟨(R u65 Z1695 65),Z5398,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,Z6726,Z2487,Z2487⟩⟩,⟨⟨Z270,Z3825,Z7606,Z270⟩,⟨(R u28 Z985 28),Z5006,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1837,(R Z5486 u109 109),Z1837,Z1837⟩,⟨Z2669,Z6822,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z427 65),Z4168,Z7846,(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R (R Z5130 u100 100) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2055,Z5633,Z2055,Z2055⟩,⟨Z2831,Z6919,Z2831,Z2831⟩⟩,⟨⟨(R Z650 u109 109),Z4431,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1381,Z5314,Z1381,Z1381⟩,⟨Z2253,Z5733,Z2253,Z2253⟩,⟨Z3071,Z7147,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,Z7385,(R u1 Z41 1)⟩,⟨Z902,(R Z4913 u109 109),Z902,Z902⟩,⟨Z1744,Z5425,Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6750,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3866,(R Z7658 u95 95),(R u7 Z315 7)⟩,⟨(R Z1017 u92 92),Z5040,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1928,Z5515,Z1928,Z1928⟩,⟨Z2685,(R Z6851 u95 95),Z2685,Z2685⟩⟩,⟨⟨Z485,(R Z4266 u100 100),Z485,Z485⟩,⟨Z1210,Z5158,Z1210,Z1210⟩,⟨(R u121 Z2117 121),(R Z5660 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2864 117),Z6965,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z705,(R Z4478 u100 100),Z705,Z705⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5343,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5769,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3318,Z7195,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,Z7470,(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z4946,Z926,Z926⟩,⟨Z1787,(R Z5443 u100 100),Z1787,Z1787⟩,⟨Z2605,Z6773,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z332 71),Z4068,Z7720,(R u71 Z332 71)⟩,⟨(R u117 Z1067 117),Z5083,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1981 7),(R (R Z5590 u100 100) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2710,Z6872,Z2710,Z2710⟩⟩,⟨⟨(R Z544 u76 76),Z4319,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1230,Z5193,Z1230,Z1230⟩,⟨Z2194,(R (R Z5680 u100 100) u109 109),Z2194,Z2194⟩,⟨Z2911,Z7038,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z749 71),Z4532,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1554,(R Z5361 u100 100),Z1554,Z1554⟩,⟨Z2402,(R Z5821 u109 109),Z2402,Z2402⟩,⟨Z3382,Z7226,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7267,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z4624 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z5383,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R Z2449 u109 109),Z6622,(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3784,Z7541,(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R Z4983 u109 109),Z973,Z973⟩,⟨Z1825,Z5468,Z1825,Z1825⟩,⟨Z2651,Z6801,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z368 71),(R Z4142 u100 100),Z7810,(R u71 Z368 71)⟩,⟨(R Z1128 u94 94),Z5116,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2024,(R Z5617 u109 109),Z2024,Z2024⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6898,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z599,Z4364,Z599,Z599⟩,⟨(R u28 Z1302 28),Z5246,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2241 u123 123),Z5712,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7084,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,Z7300,(R u65 Z29 65)⟩,⟨Z879,Z4688,Z879,Z879⟩,⟨(R u65 Z1703 65),Z5403,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6734,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z290,Z3829,Z7618,Z290⟩,⟨Z989,Z5014,Z989,Z989⟩,⟨Z1843,Z5492,Z1843,Z1843⟩,⟨Z2673,Z6828,Z2673,Z2673⟩⟩,⟨⟨Z436,Z4180,Z436,Z436⟩,⟨(R u71 Z1171 71),(R Z5136 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2072,Z5638,Z2072,Z2072⟩,⟨Z2850,Z6925,Z2850,Z2850⟩⟩,⟨⟨Z654,Z4448,Z654,Z654⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z5318,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨(R u12 Z2257 12),Z5741,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R (R Z3119 u92 92) u123 123) u128 128),Z7162,(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,Z7417,(R u65 Z62 65)⟩,⟨Z906,Z4922,Z906,Z906⟩,⟨Z1757,Z5430,Z1757,Z1757⟩,⟨Z2576,Z6756,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z319 71),Z3881,Z7668,(R u71 Z319 71)⟩,⟨(R Z1021 u92 92),Z5060,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1953,(R Z5530 u100 100),Z1953,Z1953⟩,⟨Z2689,Z6856,Z2689,Z2689⟩⟩,⟨⟨(R Z489 u76 76),Z4276,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1217,(R Z5170 u109 109),Z1217,Z1217⟩,⟨(R Z2131 u109 109),(R (R Z5664 u100 100) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2869,Z6980,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z714 7),(R Z4487 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5347,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2310,Z5776,Z2310,Z2310⟩,⟨Z3325,Z7199,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3690,Z7476,(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,(R Z4954 u100 100),Z942,Z942⟩,⟨Z1791,(R Z5448 u100 100),Z1791,Z1791⟩,⟨Z2611,Z6780,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z336 7),Z4082,(R Z7774 u95 95),(R u7 Z336 7)⟩,⟨Z1079,Z5088,Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R Z5595 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2716 u100 100),Z6879,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z4324 u100 100),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1234,Z5201,Z1234,Z1234⟩,⟨Z2212,(R (R Z5685 u100 100) u109 109),Z2212,Z2212⟩,⟨Z2920,Z7047,Z2920,Z2920⟩⟩,⟨⟨Z773,Z4548,Z773,Z773⟩,⟨Z1563,(R Z5365 u109 109),Z1563,Z1563⟩,⟨Z2408,(R Z5835 u109 109),Z2408,Z2408⟩,⟨Z3388,Z7235,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,Z7274,(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z4644 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5389,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2453 u109 109),Z6716,(R Z2453 u109 109),(R Z2453 u109 109)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3793,Z7582,(R u71 (R u65 Z232 65) 71)⟩,⟨Z977,(R Z4992 u100 100),Z977,Z977⟩,⟨Z1829,(R Z5473 u109 109),Z1829,Z1829⟩,⟨(R Z2660 u123 123),Z6810,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u1 Z389 1),Z4150,Z7823,(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),Z5120,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2038,Z5624,Z2038,Z2038⟩,⟨(R u126 Z2809 126),Z6902,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z621,Z4396,Z621,Z621⟩,⟨(R (R Z1337 u92 92) u94 94),Z5258,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2245,(R Z5717 u109 109),Z2245,Z2245⟩,⟨(R u57 Z3019 57),Z7112,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3585,Z7329,(R u65 Z33 65)⟩,⟨Z888,Z4722,Z888,Z888⟩,⟨Z1720,Z5409,Z1720,Z1720⟩,⟨Z2507,Z6740,Z2507,Z2507⟩⟩,⟨⟨Z294,Z3833,Z7624,Z294⟩,⟨Z1000,Z5020,Z1000,Z1000⟩,⟨(R Z1894 u53 53),Z5502,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2677,Z6833,Z2677,Z2677⟩⟩,⟨⟨(R u12 Z453 12),Z4216,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1195,Z5141,Z1195,Z1195⟩,⟨(R Z2079 u100 100),Z5646,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u117 Z2854 117),(R Z6937 u95 95),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z679,Z4460,Z679,Z679⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5322,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u12 Z2261 12),Z5759,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3211,Z7180,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R Z7455 u95 95),(R u65 Z66 65)⟩,⟨Z910,Z4930,Z910,Z910⟩,⟨(R Z1761 u100 100),Z5434,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6761,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),Z3885,Z7676,(R u71 Z324 71)⟩,⟨Z1028,Z5073,Z1028,Z1028⟩,⟨Z1963,Z5558,Z1963,Z1963⟩,⟨Z2694,Z6861,Z2694,Z2694⟩⟩,⟨⟨(R u12 Z500 12),Z4288,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1222,Z5176,Z1222,Z1222⟩,⟨Z2171,(R Z5670 u100 100),Z2171,Z2171⟩,⟨Z2885,Z6988,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z722 7),(R Z4502 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1416 28),(R Z5352 u100 100),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5788,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3351,Z7209,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3713,Z7496,(R u12 Z161 12)⟩,⟨Z948,(R Z4958 u109 109),Z948,Z948⟩,⟨Z1808,(R Z5453 u100 100),Z1808,Z1808⟩,⟨Z2620,Z6787,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z340 7),Z4096,(R Z7780 u95 95),(R u7 Z340 7)⟩,⟨Z1103,Z5092,Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z5599,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2748 117),Z6885,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4332,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u57 Z1248 57),(R Z5210 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,(R Z5693 u100 100),Z2219,Z2219⟩,⟨(R Z2928 u128 128),Z7055,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z788,Z4568,Z788,Z788⟩,⟨Z1569,Z5370,Z1569,Z1569⟩,⟨Z2415,Z5841,Z2415,Z2415⟩,⟨Z3427,Z7244,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,Z7284,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4654,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),(R Z5394 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z6720,Z2463,Z2463⟩⟩,⟨⟨Z264,Z3821,(R Z7600 u95 95),Z264⟩,⟨(R u28 Z981 28),Z5002,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1833,Z5480,Z1833,Z1833⟩,⟨(R Z2665 u123 123),Z6816,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4160 u109 109),Z7838,(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z5125,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2047,(R Z5629 u109 109),Z2047,Z2047⟩,⟨(R u126 Z2816 126),Z6909,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z628,(R Z4424 u100 100),Z628,Z628⟩,⟨(R u28 Z1346 28),Z5270,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u12 Z2249 12),(R Z5729 u109 109),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u57 Z3029 57),(R Z7139 u95 95),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3609,(R Z7364 u95 95),(R u1 Z37 1)⟩,⟨Z895,Z4906,Z895,Z895⟩,⟨Z1729,Z5418,Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z6744,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3859,Z7637,(R u7 Z304 7)⟩,⟨Z1008,(R Z5034 u109 109),Z1008,Z1008⟩,⟨(R u117 Z1909 117),Z5511,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2681,Z6838,Z2681,Z2681⟩⟩,⟨⟨Z473,Z4254,Z473,Z473⟩,⟨Z1205,Z5150,Z1205,Z1205⟩,⟨(R u57 Z2086 57),(R Z5654 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2859,(R Z6950 u95 95),Z2859,Z2859⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4470 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u28 Z1401 28),Z5329,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2274,(R Z5765 u109 109),Z2274,Z2274⟩,⟨(R (R Z3234 u61 61) u64 64),Z7188,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,Z7464,(R u65 Z70 65)⟩,⟨Z914,Z4941,Z914,Z914⟩,⟨Z1765,Z5438,Z1765,Z1765⟩,⟨Z2596,Z6765,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z328 71),Z4056,(R Z7701 u95 95),(R u71 Z328 71)⟩,⟨(R Z1049 u53 53),Z5079,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1974 u110 110),Z5586,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2701,Z6867,Z2701,Z2701⟩⟩,⟨⟨Z538,Z4306,Z538,Z538⟩,⟨Z1226,Z5184,Z1226,Z1226⟩,⟨Z2186,(R Z5674 u100 100),Z2186,Z2186⟩,⟨(R (R Z2900 u54 54) u64 64),Z7022,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4516,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5356 u100 100),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5809,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3373,Z7221,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3756,Z7508,(R (R Z189 u76 76) u100 100)⟩,⟨Z964,Z4964,Z964,Z964⟩,⟨(R Z1816 u100 100),Z5457,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2635,Z6791,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z344 7),Z4116,(R Z7787 u95 95),(R u7 Z344 7)⟩,⟨Z1114,Z5096,Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z5608,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2757 117),Z6889,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4344,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u121 Z1271 121),Z5216,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2226,(R Z5699 u100 100),Z2226,Z2226⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7061,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z800,Z4582,Z800,Z800⟩,⟨Z1578,(R Z5374 u109 109),Z1578,Z1578⟩,⟨Z2432,Z5855,Z2432,Z2432⟩,⟨Z3443,(R Z7259 u95 95),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7264 u95 95),(R u1 Z5 1)⟩,⟨(R Z809 u76 76),Z4610,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1614,Z5380,Z1614,Z1614⟩,⟨Z2444,Z6030,Z2444,Z2444⟩⟩,⟨⟨Z194,Z3778,Z7518,Z194⟩,⟨Z970,Z4980,Z970,Z970⟩,⟨Z1822,(R Z5465 u109 109),Z1822,Z1822⟩,⟨Z2645,(R Z6797 u95 95),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z365 71),Z4132,Z7799,(R u71 Z365 71)⟩,⟨(R Z1124 u94 94),Z5102,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2021 71),Z5614,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6895,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u12 Z564 12),Z4358,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u121 Z1280 121),(R Z5239 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2238 u123 123),(R Z5709 u109 109),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 Z2962 121),Z7075,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3545,Z7295,(R u65 Z26 65)⟩,⟨Z864,Z4682,Z864,Z864⟩,⟨(R u65 Z1698 65),Z5400,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,Z6731,Z2489,Z2489⟩⟩,⟨⟨Z287,Z3826,Z7607,Z287⟩,⟨Z986,Z5009,Z986,Z986⟩,⟨Z1838,Z5488,Z1838,Z1838⟩,⟨Z2670,Z6823,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z428 65),Z4177,Z7849,(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),(R Z5132 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,Z5635,Z2058,Z2058⟩,⟨Z2842,Z6920,Z2842,Z2842⟩⟩,⟨⟨(R Z651 u109 109),Z4434,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z5315 u100 100),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨Z2254,Z5735,Z2254,Z2254⟩,⟨(R u28 Z3091 28),Z7149,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7393,(R u1 Z42 1)⟩,⟨Z903,Z4914,Z903,Z903⟩,⟨Z1746,Z5426,Z1746,Z1746⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6751,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3868,Z7661,(R u7 Z316 7)⟩,⟨(R Z1018 u92 92),Z5041,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1931,Z5516,Z1931,Z1931⟩,⟨Z2686,(R Z6852 u95 95),Z2686,Z2686⟩⟩,⟨⟨Z486,(R Z4268 u100 100),Z486,Z486⟩,⟨Z1212,Z5163,Z1212,Z1212⟩,⟨(R u121 Z2119 121),(R Z5661 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2865 117),(R Z6973 u95 95),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4480 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1407 28),(R Z5344 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5771,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3319,Z7196,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3665,Z7473,(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,Z4947,Z938,Z938⟩,⟨Z1788,(R Z5444 u100 100),Z1788,Z1788⟩,⟨Z2607,Z6774,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z333 71),(R Z4074 u100 100),(R Z7769 u95 95),(R u71 Z333 71)⟩,⟨Z1070,Z5085,Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R Z5591 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2713 u100 100),Z6874,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z545,Z4320,Z545,Z545⟩,⟨Z1231,Z5195,Z1231,Z1231⟩,⟨Z2198,(R (R Z5681 u100 100) u109 109),Z2198,Z2198⟩,⟨Z2914,(R Z7044 u95 95),Z2914,Z2914⟩⟩,⟨⟨Z758,Z4535,Z758,Z758⟩,⟨Z1557,(R Z5362 u100 100),Z1557,Z1557⟩,⟨Z2404,(R Z5826 u109 109),Z2404,Z2404⟩,⟨Z3384,Z7227,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3500,Z7268,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z4628 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z5384,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R Z2450 u109 109),Z6694,(R Z2450 u109 109),(R Z2450 u109 109)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3787,Z7552,(R u7 (R u1 Z207 1) 7)⟩,⟨Z974,Z4984,Z974,Z974⟩,⟨Z1826,Z5470,Z1826,Z1826⟩,⟨Z2652,Z6804,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z369 71),(R Z4143 u100 100),Z7812,(R u71 Z369 71)⟩,⟨Z1129,Z5117,Z1129,Z1129⟩,⟨Z2030,Z5618,Z2030,Z2030⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6899,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z605,Z4368,Z605,Z605⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5248 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2242,Z5714,Z2242,Z2242⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7086 u95 95),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3551,Z7301,(R u65 Z30 65)⟩,⟨Z882,Z4698,Z882,Z882⟩,⟨(R u65 Z1704 65),Z5405,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6735,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z291,Z3830,Z7619,Z291⟩,⟨(R u28 Z990 28),Z5015,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1844,Z5493,Z1844,Z1844⟩,⟨Z2674,(R Z6830 u95 95),Z2674,Z2674⟩⟩,⟨⟨Z440,Z4182,Z440,Z440⟩,⟨(R u71 Z1174 71),(R Z5137 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2076,Z5641,Z2076,Z2076⟩,⟨(R Z2851 u53 53),Z6926,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z657,Z4450,Z657,Z657⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5319 u109 109),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u12 Z2258 12),Z5750,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z7165,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,Z7428,(R u65 Z63 65)⟩,⟨Z907,(R Z4925 u100 100),Z907,Z907⟩,⟨Z1758,(R Z5431 u100 100),Z1758,Z1758⟩,⟨(R (R Z2581 u54 54) u58 58),Z6757,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z3882,Z7673,(R u71 Z320 71)⟩,⟨(R Z1022 u92 92),Z5063,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1954,(R Z5531 u100 100),Z1954,Z1954⟩,⟨Z2690,Z6857,Z2690,Z2690⟩⟩,⟨⟨(R Z490 u76 76),Z4280,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1219,Z5172,Z1219,Z1219⟩,⟨Z2136,(R Z5665 u100 100),Z2136,Z2136⟩,⟨Z2876,(R Z6983 u95 95),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z716 7),(R Z4488 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5349,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5777,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3326,Z7200,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3691,Z7484,(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,Z4955,Z943,Z943⟩,⟨Z1802,(R Z5449 u100 100),Z1802,Z1802⟩,⟨Z2612,(R Z6784 u95 95),Z2612,Z2612⟩⟩,⟨⟨(R u7 Z337 7),Z4084,(R Z7776 u95 95),(R u7 Z337 7)⟩,⟨Z1082,Z5089,Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z5596 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2717 u100 100),Z6880,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u12 Z551 12),Z4326,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1235,Z5207,Z1235,Z1235⟩,⟨Z2213,(R (R Z5686 u100 100) u109 109),Z2213,Z2213⟩,⟨Z2923,Z7048,Z2923,Z2923⟩⟩,⟨⟨(R u12 Z777 12),(R Z4560 u109 109),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1565,Z5366,Z1565,Z1565⟩,⟨Z2409,(R Z5836 u109 109),Z2409,Z2409⟩,⟨Z3390,(R Z7239 u95 95),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,Z7278,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z4645 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,(R Z5390 u109 109),Z1659,Z1659⟩,⟨Z2454,Z6717,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3799,Z7586,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z978 28),(R (R Z4994 u100 100) u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1830,Z5474,Z1830,Z1830⟩,⟨(R Z2661 u123 123),Z6811,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u1 Z392 1),Z4152,Z7825,(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),Z5121,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,(R Z5625 u109 109),Z2041,Z2041⟩,⟨(R u126 Z2812 126),Z6903,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z623,Z4416,Z623,Z623⟩,⟨(R Z1339 u94 94),(R Z5260 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u12 Z2246 12),(R Z5725 u109 109),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u57 Z3020 57),Z7114,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7337,(R u65 Z34 65)⟩,⟨Z891,Z4724,Z891,Z891⟩,⟨Z1723,Z5411,Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z6741,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z295,Z3840,Z7625,Z295⟩,⟨Z1002,(R Z5029 u109 109),Z1002,Z1002⟩,⟨(R Z1897 u53 53),Z5506,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2678,Z6834,Z2678,Z2678⟩⟩,⟨⟨(R u12 Z456 12),(R Z4224 u109 109),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1197,Z5142,Z1197,Z1197⟩,⟨(R Z2081 u100 100),Z5650,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u117 Z2855 117),Z6938,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z683,Z4462,Z683,Z683⟩,⟨(R u28 Z1398 28),Z5324,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u12 Z2262 12),(R Z5761 u109 109),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3231,Z7182,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R Z7457 u95 95),(R u65 Z67 65)⟩,⟨Z911,Z4937,Z911,Z911⟩,⟨(R Z1762 u100 100),(R Z5435 u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6762,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3927 u100 100),Z7677,(R u71 Z325 71)⟩,⟨Z1044,Z5075,Z1044,Z1044⟩,⟨Z1969,(R Z5564 u109 109),Z1969,Z1969⟩,⟨Z2696,Z6863,Z2696,Z2696⟩⟩,⟨⟨(R u12 Z503 12),Z4292,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1223,Z5178,Z1223,Z1223⟩,⟨Z2177,(R Z5671 u100 100),Z2177,Z2177⟩,⟨Z2888,Z6990,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z723 7),(R Z4504 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1447,(R Z5353 u100 100),Z1447,Z1447⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5794 u109 109),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3353,Z7216,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z164,Z3716,Z7499,Z164⟩,⟨Z950,Z4959,Z950,Z950⟩,⟨(R Z1813 u100 100),Z5454,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2623,Z6788,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z341 7),Z4100,(R Z7782 u95 95),(R u7 Z341 7)⟩,⟨Z1106,Z5093,Z1106,Z1106⟩,⟨(R u7 Z1997 7),(R Z5600 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2749 117),Z6886,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u12 Z555 12),Z4334,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u121 Z1265 121),Z5212,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2220,(R Z5695 u100 100),Z2220,Z2220⟩,⟨(R Z2929 u128 128),Z7056,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z794,Z4571,Z794,Z794⟩,⟨Z1574,Z5371,Z1574,Z1574⟩,⟨Z2420,Z5850,Z2420,Z2420⟩,⟨Z3428,Z7247,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,Z7285,(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z4666,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),(R Z5395 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R Z6722 u95 95),Z2472,Z2472⟩⟩,⟨⟨Z267,Z3822,(R Z7601 u95 95),Z267⟩,⟨Z982,Z5003,Z982,Z982⟩,⟨Z1834,(R Z5481 u109 109),Z1834,Z1834⟩,⟨Z2666,Z6818,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z421 65),Z4162,Z7840,(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),Z5126,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,(R Z5630 u109 109),Z2052,Z2052⟩,⟨(R u126 Z2818 126),Z6911,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z631,Z4426,Z631,Z631⟩,⟨(R u28 Z1347 28),Z5275,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2250,(R Z5730 u109 109),Z2250,Z2250⟩,⟨(R u57 Z3030 57),(R Z7143 u95 95),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3610,Z7377,(R u1 Z38 1)⟩,⟨Z897,Z4908,Z897,Z897⟩,⟨Z1734,(R Z5419 u100 100),Z1734,Z1734⟩,⟨(R u121 Z2542 121),Z6746,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3860,Z7639,(R u7 Z305 7)⟩,⟨Z1009,Z5036,Z1009,Z1009⟩,⟨(R Z1919 u109 109),Z5512,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2682,(R Z6848 u95 95),Z2682,Z2682⟩⟩,⟨⟨Z476,Z4256,Z476,Z476⟩,⟨Z1206,Z5151,Z1206,Z1206⟩,⟨(R u57 Z2089 57),(R (R Z5655 u100 100) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2860,Z6953,Z2860,Z2860⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4472 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5340 u100 100),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2280,(R Z5766 u109 109),Z2280,Z2280⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7190,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,Z7465,(R u65 Z71 65)⟩,⟨Z915,Z4942,Z915,Z915⟩,⟨Z1768,Z5440,Z1768,Z1768⟩,⟨Z2598,(R Z6770 u95 95),Z2598,Z2598⟩⟩,⟨⟨(R u71 Z329 71),Z4058,(R Z7703 u95 95),(R u71 Z329 71)⟩,⟨(R u117 Z1053 117),(R Z5080 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1975 u110 110),(R Z5587 u100 100),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2703,Z6869,Z2703,Z2703⟩⟩,⟨⟨(R Z540 u76 76),Z4308,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1227,Z5185,Z1227,Z1227⟩,⟨(R Z2187 u110 110),(R Z5677 u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7023,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4520,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5357 u100 100),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5810,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3375,Z7222,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3762,Z7510,(R Z190 u100 100)⟩,⟨Z966,Z4965,Z966,Z966⟩,⟨Z1817,Z5458,Z1817,Z1817⟩,⟨Z2637,Z6792,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z361 71),Z4120,(R Z7789 u95 95),(R u71 Z361 71)⟩,⟨Z1115,Z5097,Z1115,Z1115⟩,⟨(R u71 Z2013 71),(R Z5609 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2758 117),Z6890,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4346,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u121 Z1274 121),Z5221,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2228,(R Z5700 u100 100),Z2228,Z2228⟩,⟨(R u121 Z2951 121),Z7062,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z804,(R Z4592 u109 109),Z804,Z804⟩,⟨Z1579,Z5375,Z1579,Z1579⟩,⟨Z2433,Z5860,Z2433,Z2433⟩,⟨Z3445,(R Z7260 u95 95),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,Z7265,(R u1 Z6 1)⟩,⟨(R Z810 u76 76),Z4614,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u28 Z1623 28),Z5381,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2446,Z6426,Z2446,Z2446⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3780,Z7520,(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,Z4981,Z971,Z971⟩,⟨Z1823,Z5466,Z1823,Z1823⟩,⟨Z2646,Z6798,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z366 71),Z4138,Z7801,(R u71 Z366 71)⟩,⟨(R Z1126 u94 94),Z5114,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),Z5615,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6896,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4360,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1282,Z5240,Z1282,Z1282⟩,⟨(R Z2239 u123 123),Z5710,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 Z2963 121),Z7076,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3546,(R Z7298 u95 95),(R u65 Z27 65)⟩,⟨Z875,Z4684,Z875,Z875⟩,⟨(R u65 Z1700 65),Z5401,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2498,Z6732,Z2498,Z2498⟩⟩,⟨⟨Z288,Z3827,Z7612,Z288⟩,⟨(R u28 Z987 28),Z5010,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1839,Z5489,Z1839,Z1839⟩,⟨Z2671,Z6824,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z430 65),Z4178,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),(R Z5133 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2070,Z5636,Z2070,Z2070⟩,⟨(R Z2848 u53 53),(R Z6923 u95 95),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z652,Z4441,Z652,Z652⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z5316,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨(R u12 Z2255 12),Z5736,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7153,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7398,(R u1 Z43 1)⟩,⟨Z904,Z4915,Z904,Z904⟩,⟨Z1755,Z5428,Z1755,Z1755⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6753,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3875,Z7662,(R u7 Z317 7)⟩,⟨Z1019,Z5045,Z1019,Z1019⟩,⟨Z1937,Z5519,Z1937,Z1937⟩,⟨Z2687,(R Z6853 u95 95),Z2687,Z2687⟩⟩,⟨⟨(R Z487 u76 76),Z4272,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1213,(R Z5165 u109 109),Z1213,Z1213⟩,⟨(R u121 Z2123 121),(R Z5662 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2866 117),Z6976,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4484 u100 100) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5345,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5772,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3321,Z7197,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3670,Z7474,(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,Z4950,Z940,Z940⟩,⟨Z1789,(R (R Z5446 u100 100) u109 109),Z1789,Z1789⟩,⟨Z2608,Z6777,Z2608,Z2608⟩⟩,⟨⟨Z334,(R Z4076 u100 100),(R Z7771 u95 95),Z334⟩,⟨Z1076,Z5086,Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R Z5592 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2714,Z6876,Z2714,Z2714⟩⟩,⟨⟨(R u12 Z547 12),(R Z4322 u100 100),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1232,(R Z5196 u100 100),Z1232,Z1232⟩,⟨Z2207,(R (R Z5682 u100 100) u109 109),Z2207,Z2207⟩,⟨Z2916,Z7045,Z2916,Z2916⟩⟩,⟨⟨(R u12 Z770 12),Z4541,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1559,Z5363,Z1559,Z1559⟩,⟨Z2406,(R Z5830 u109 109),Z2406,Z2406⟩,⟨Z3385,Z7232,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,Z7270,(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z4631 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z5385,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R Z2451 u109 109),Z6713,(R Z2451 u109 109),(R Z2451 u109 109)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3789,Z7572,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z975 28),Z4989,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1827,Z5471,Z1827,Z1827⟩,⟨Z2655,Z6807,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z370 71),(R Z4144 u100 100),Z7813,(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),Z5118,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2033,Z5620,Z2033,Z2033⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6900,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z609,Z4380,Z609,Z609⟩,⟨Z1322,(R (R Z5250 u100 100) u109 109),Z1322,Z1322⟩,⟨Z2243,Z5715,Z2243,Z2243⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7089,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,Z7314,(R u65 Z31 65)⟩,⟨Z885,Z4702,Z885,Z885⟩,⟨Z1706,Z5406,Z1706,Z1706⟩,⟨(R Z2505 u128 128),Z6737,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z292,Z3831,Z7620,Z292⟩,⟨Z997,Z5018,Z997,Z997⟩,⟨Z1871,Z5496,Z1871,Z1871⟩,⟨Z2675,Z6831,Z2675,Z2675⟩⟩,⟨⟨(R u12 Z441 12),Z4184,(R u12 Z441 12),(R u12 Z441 12)⟩,⟨Z1182,Z5138,Z1182,Z1182⟩,⟨(R Z2077 u100 100),Z5642,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u117 Z2852 117),Z6930,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u46 Z661 46),Z4457,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u28 Z1395 28),Z5320,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2259,(R Z5753 u109 109),Z2259,Z2259⟩,⟨(R (R Z3123 u92 92) u128 128),Z7173,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,Z7438,(R u65 Z64 65)⟩,⟨Z908,Z4926,Z908,Z908⟩,⟨(R Z1759 u100 100),Z5432,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6759,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3883,Z7674,(R u71 Z321 71)⟩,⟨Z1023,(R Z5065 u109 109),Z1023,Z1023⟩,⟨Z1960,(R Z5534 u109 109),Z1960,Z1960⟩,⟨Z2691,Z6858,Z2691,Z2691⟩⟩,⟨⟨(R Z492 u76 76),(R Z4283 u109 109),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1220,Z5173,Z1220,Z1220⟩,⟨(R Z2160 u58 58),(R Z5667 u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2878,Z6986,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z719 7),(R Z4492 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5350,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5781,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3328,Z7203,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3694,Z7490,Z141⟩,⟨Z945,Z4956,Z945,Z945⟩,⟨Z1803,(R Z5451 u100 100),Z1803,Z1803⟩,⟨Z2613,Z6785,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),Z4088,(R Z7777 u95 95),(R u7 Z338 7)⟩,⟨Z1088,(R Z5090 u100 100),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R Z5597 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2718 u100 100),Z6881,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4328,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u57 Z1239 57),Z5208,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2214,(R Z5691 u100 100),Z2214,Z2214⟩,⟨(R Z2925 u128 128),Z7049,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z782,Z4562,Z782,Z782⟩,⟨Z1566,Z5367,Z1566,Z1566⟩,⟨Z2412,(R Z5837 u109 109),Z2412,Z2412⟩,⟨Z3415,Z7242,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,Z7280,(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z4648 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),(R Z5391 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2456 46),Z6718,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨Z247,Z3800,(R Z7598 u95 95),Z247⟩,⟨(R u28 Z979 28),(R Z4995 u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1831,Z5475,Z1831,Z1831⟩,⟨(R Z2663 u123 123),Z6812,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u1 Z398 1),Z4154,Z7828,(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z5122,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2042,(R Z5626 u109 109),Z2042,Z2042⟩,⟨(R u126 Z2813 126),Z6905,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z625,(R Z4422 u100 100),Z625,Z625⟩,⟨(R (R Z1340 u92 92) u94 94),Z5261,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2247,(R Z5726 u109 109),Z2247,Z2247⟩,⟨(R u57 Z3021 57),Z7122,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨Z35,Z3606,(R Z7344 u95 95),Z35⟩,⟨Z892,Z4732,Z892,Z892⟩,⟨Z1724,Z5415,Z1724,Z1724⟩,⟨(R u121 Z2535 121),Z6742,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z296,Z3854,Z7628,Z296⟩,⟨Z1003,(R Z5030 u109 109),Z1003,Z1003⟩,⟨(R u117 Z1900 117),Z5508,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2679,Z6836,Z2679,Z2679⟩⟩,⟨⟨Z465,Z4232,Z465,Z465⟩,⟨Z1203,Z5145,Z1203,Z1203⟩,⟨(R Z2082 u100 100),Z5652,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2856,Z6939,Z2856,Z2856⟩⟩,⟨⟨Z689,Z4464,Z689,Z689⟩,⟨(R u28 Z1399 28),Z5325,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2269,(R Z5762 u109 109),Z2269,Z2269⟩,⟨(R (R Z3232 u61 61) u64 64),Z7183,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R Z7459 u95 95),(R u65 Z68 65)⟩,⟨Z912,Z4939,Z912,Z912⟩,⟨Z1763,Z5436,Z1763,Z1763⟩,⟨Z2589,Z6763,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z326 71),(R Z3942 u109 109),(R Z7698 u95 95),(R u71 Z326 71)⟩,⟨(R Z1046 u53 53),(R Z5076 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1971 u110 110),Z5576,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2697,Z6864,Z2697,Z2697⟩⟩,⟨⟨Z519,Z4294,Z519,Z519⟩,⟨Z1224,Z5180,Z1224,Z1224⟩,⟨(R Z2183 u110 110),(R (R Z5672 u100 100) u109 109),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2897,(R Z7003 u95 95),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z725 7),(R Z4506 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1461,(R Z5354 u100 100),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5795 u109 109),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3357,Z7219,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z179,Z3722,(R Z7503 u95 95),Z179⟩,⟨Z952,Z4960,Z952,Z952⟩,⟨(R Z1814 u100 100),Z5455,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2632,Z6789,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z342 7),Z4104,(R Z7783 u95 95),(R u7 Z342 7)⟩,⟨Z1108,(R Z5094 u109 109),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z5601,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2752 117),Z6887,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z4340 u109 109),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u121 Z1268 121),Z5213,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,(R Z5696 u100 100),Z2222,Z2222⟩,⟨(R Z2930 u128 128),(R Z7059 u95 95),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z798,Z4578,Z798,Z798⟩,⟨Z1575,Z5372,Z1575,Z1575⟩,⟨Z2425,Z5852,Z2425,Z2425⟩,⟨Z3430,(R Z7257 u95 95),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,Z7288,(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z4668,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R Z5396 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2479 u64 64),Z6723,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z268,Z3823,(R Z7602 u95 95),Z268⟩,⟨Z983,(R Z5004 u109 109),Z983,Z983⟩,⟨Z1835,(R Z5483 u109 109),Z1835,Z1835⟩,⟨Z2667,(R Z6820 u95 95),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z422 65),Z4164,Z7841,(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R Z5127 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2053,(R Z5631 u109 109),Z2053,Z2053⟩,⟨Z2825,Z6912,Z2825,Z2825⟩⟩,⟨⟨Z646,Z4429,Z646,Z646⟩,⟨(R u28 Z1349 28),Z5283,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u12 Z2251 12),(R Z5731 u109 109),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u57 Z3031 57),Z7145,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3611,Z7383,(R u1 Z39 1)⟩,⟨Z899,Z4910,Z899,Z899⟩,⟨Z1735,Z5421,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6748,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3861,Z7641,(R u7 Z306 7)⟩,⟨Z1012,Z5037,Z1012,Z1012⟩,⟨Z1924,(R Z5513 u109 109),Z1924,Z1924⟩,⟨Z2683,(R Z6849 u95 95),Z2683,Z2683⟩⟩,⟨⟨Z483,Z4262,Z483,Z483⟩,⟨Z1207,Z5154,Z1207,Z1207⟩,⟨(R u57 Z2095 57),(R Z5656 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2862 117),Z6955,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4474 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u28 Z1403 28),Z5341,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2289 u100 100),(R Z5767 u109 109),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),(R Z7193 u95 95),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3658,Z7467,(R u7 (R u1 Z89 1) 7)⟩,⟨Z916,(R Z4944 u109 109),Z916,Z916⟩,⟨Z1773,Z5441,Z1773,Z1773⟩,⟨Z2599,Z6771,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z330 71),Z4060,Z7707,(R u71 Z330 71)⟩,⟨(R u117 Z1058 117),Z5081,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1976 u110 110),(R Z5588 u100 100),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2705,Z6870,Z2705,Z2705⟩⟩,⟨⟨(R Z541 u76 76),Z4317,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1228,Z5190,Z1228,Z1228⟩,⟨(R Z2188 u110 110),(R Z5678 u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2905,Z7032,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z742 71),(R Z4524 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5358 u100 100),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5816,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3378,Z7223,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3763,(R Z7513 u95 95),(R (R Z191 u76 76) u100 100)⟩,⟨Z967,Z4968,Z967,Z967⟩,⟨Z1819,Z5461,Z1819,Z1819⟩,⟨Z2640,Z6793,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z362 71),Z4126,(R Z7792 u95 95),(R u71 Z362 71)⟩,⟨Z1118,Z5099,Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z5610,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2761 117),(R Z6892 u95 95),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u12 Z561 12),Z4348,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u121 Z1276 121),Z5222,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,(R Z5705 u100 100),Z2230,Z2230⟩,⟨(R u121 Z2952 121),Z7070,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z805 u76 76),Z4594,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1606,Z5376,Z1606,Z1606⟩,⟨Z2434,Z5866,Z2434,Z2434⟩,⟨Z3446,(R Z7261 u95 95),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,Z7266,(R u1 Z7 1)⟩,⟨Z811,Z4620,Z811,Z811⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5382 u109 109),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2448 u109 109),Z6470,(R Z2448 u109 109),(R Z2448 u109 109)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3782,(R Z7533 u95 95),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z972 28),Z4982,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1824,Z5467,Z1824,Z1824⟩,⟨Z2649,Z6799,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z367 71),Z4140,Z7808,(R u71 Z367 71)⟩,⟨(R Z1127 u94 94),(R Z5115 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),Z5616,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6897,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4362,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1288,Z5245,Z1288,Z1288⟩,⟨(R Z2240 u123 123),Z5711,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7083,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,Z7299,(R u65 Z28 65)⟩,⟨Z877,Z4686,Z877,Z877⟩,⟨(R u65 Z1701 65),Z5402,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6733,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨Z289,Z3828,Z7613,Z289⟩,⟨(R u28 Z988 28),Z5011,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1842,Z5491,Z1842,Z1842⟩,⟨Z2672,Z6827,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z431 65),Z4179,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),(R Z5135 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,Z5637,Z2071,Z2071⟩,⟨(R Z2849 u53 53),Z6924,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z653,Z4446,Z653,Z653⟩,⟨(R (R Z1391 u92 92) u123 123),Z5317,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2256,Z5737,Z2256,Z2256⟩,⟨(R (R Z3118 u123 123) u128 128),Z7158,(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7405,(R u1 Z45 1)⟩,⟨Z905,Z4919,Z905,Z905⟩,⟨Z1756,Z5429,Z1756,Z1756⟩,⟨Z2560,(R Z6755 u95 95),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z318 71),Z3880,Z7667,(R u71 Z318 71)⟩,⟨(R Z1020 u92 92),Z5058,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1951,(R (R Z5524 u100 100) u109 109),Z1951,Z1951⟩,⟨Z2688,(R Z6854 u95 95),Z2688,Z2688⟩⟩,⟨⟨(R Z488 u76 76),Z4274,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1215,(R Z5166 u109 109),Z1215,Z1215⟩,⟨(R u121 Z2125 121),(R Z5663 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2868,Z6978,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z713 7),(R Z4486 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1409 28),Z5346,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u46 Z2297 46),Z5773,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3322,Z7198,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3689,Z7475,(R u71 (R u65 Z125 65) 71)⟩,⟨Z941,Z4953,Z941,Z941⟩,⟨Z1790,(R Z5447 u100 100),Z1790,Z1790⟩,⟨Z2610,Z6779,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z335 7),Z4080,(R Z7772 u95 95),(R u7 Z335 7)⟩,⟨Z1077,Z5087,Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R Z5593 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2715 u100 100),Z6878,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4323 u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1233,(R Z5200 u109 109),Z1233,Z1233⟩,⟨Z2210,(R (R Z5684 u100 100) u109 109),Z2210,Z2210⟩,⟨Z2917,Z7046,Z2917,Z2917⟩⟩,⟨⟨(R u12 Z771 12),Z4546,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1560,Z5364,Z1560,Z1560⟩,⟨Z2407,(R Z5831 u109 109),Z2407,Z2407⟩,⟨Z3386,Z7234,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,Z7273,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4640 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5387,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2452,Z6715,Z2452,Z2452⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3791,Z7580,(R u71 (R u65 Z231 65) 71)⟩,⟨Z976,(R Z4991 u100 100),Z976,Z976⟩,⟨Z1828,Z5472,Z1828,Z1828⟩,⟨Z2658,(R Z6809 u95 95),Z2658,Z2658⟩⟩,⟨⟨Z387,Z4148,Z7814,Z387⟩,⟨(R u7 Z1135 7),(R Z5119 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2036,Z5622,Z2036,Z2036⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6901,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z620,(R Z4392 u109 109),Z620,Z620⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5251 u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2244,Z5716,Z2244,Z2244⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7101,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,Z7326,(R u65 Z32 65)⟩,⟨Z887,Z4704,Z887,Z887⟩,⟨Z1712,Z5407,Z1712,Z1712⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6739 u95 95),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z293,Z3832,Z7621,Z293⟩,⟨Z999,Z5019,Z999,Z999⟩,⟨Z1893,Z5498,Z1893,Z1893⟩,⟨Z2676,Z6832,Z2676,Z2676⟩⟩,⟨⟨(R u12 Z452 12),Z4196,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1193,(R Z5140 u109 109),Z1193,Z1193⟩,⟨(R Z2078 u100 100),Z5644,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u117 Z2853 117),Z6934,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z663,Z4458,Z663,Z663⟩,⟨(R u28 Z1396 28),Z5321,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u12 Z2260 12),Z5754,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7174,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,Z7440,(R u65 Z65 65)⟩,⟨Z909,Z4927,Z909,Z909⟩,⟨(R Z1760 u100 100),Z5433,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2584 u58 58),Z6760,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3884,Z7675,(R u71 Z322 71)⟩,⟨Z1025,Z5066,Z1025,Z1025⟩,⟨Z1962,Z5550,Z1962,Z1962⟩,⟨Z2693,Z6859,Z2693,Z2693⟩⟩,⟨⟨Z493,(R Z4284 u109 109),Z493,Z493⟩,⟨Z1221,Z5175,Z1221,Z1221⟩,⟨Z2166,(R Z5669 u100 100),Z2166,Z2166⟩,⟨Z2884,Z6987,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z720 7),(R Z4494 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5351,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5786,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3335,Z7204,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3696,Z7495,(R u12 Z159 12)⟩,⟨Z947,Z4957,Z947,Z947⟩,⟨Z1805,(R Z5452 u100 100),Z1805,Z1805⟩,⟨Z2619,Z6786,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z339 7),(R Z4092 u109 109),(R Z7778 u95 95),(R u7 Z339 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5091,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5598,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2746 117),Z6884,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u12 Z553 12),Z4330,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u57 Z1242 57),Z5209,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,(R Z5692 u100 100),Z2217,Z2217⟩,⟨(R Z2926 u128 128),Z7054,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z787,Z4564,Z787,Z787⟩,⟨Z1568,Z5368,Z1568,Z1568⟩,⟨Z2413,Z5840,Z2413,Z2413⟩,⟨Z3425,Z7243,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,Z7283,(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z4650,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),(R Z5392 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,Z6719,Z2459,Z2459⟩⟩,⟨⟨Z261,Z3818,(R Z7599 u95 95),Z261⟩,⟨Z980,(R Z5000 u100 100),Z980,Z980⟩,⟨Z1832,Z5478,Z1832,Z1832⟩,⟨(R Z2664 u123 123),Z6813,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u65 Z415 65),Z4156,Z7830,(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z5124,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,(R Z5627 u109 109),Z2044,Z2044⟩,⟨(R u126 Z2815 126),Z6906,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z626,(R Z4423 u100 100),Z626,Z626⟩,⟨Z1341,Z5268,Z1341,Z1341⟩,⟨Z2248,(R Z5727 u109 109),Z2248,Z2248⟩,⟨(R u57 Z3022 57),Z7124,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3608,Z7347,(R u1 Z36 1)⟩,⟨Z894,Z4905,Z894,Z894⟩,⟨Z1726,Z5417,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6743,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z298,Z3858,(R Z7634 u95 95),Z298⟩,⟨Z1006,(R Z5033 u109 109),Z1006,Z1006⟩,⟨(R u117 Z1903 117),(R Z5509 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2680,Z6837,Z2680,Z2680⟩⟩,⟨⟨Z472,Z4248,Z472,Z472⟩,⟨Z1204,(R Z5149 u109 109),Z1204,Z1204⟩,⟨Z2083,(R Z5653 u100 100),Z2083,Z2083⟩,⟨Z2858,Z6940,Z2858,Z2858⟩⟩,⟨⟨(R Z699 u94 94),Z4468,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5326,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2271,(R Z5763 u109 109),Z2271,Z2271⟩,⟨(R (R Z3233 u61 61) u64 64),Z7185,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,Z7462,(R u65 Z69 65)⟩,⟨Z913,(R Z4940 u100 100),Z913,Z913⟩,⟨(R Z1764 u100 100),Z5437,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2590,Z6764,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z327 71),Z4052,(R Z7699 u95 95),(R u71 Z327 71)⟩,⟨(R Z1047 u53 53),Z5078,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1972 u110 110),Z5580,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2699,Z6865,Z2699,Z2699⟩⟩,⟨⟨Z535,Z4304,Z535,Z535⟩,⟨Z1225,Z5181,Z1225,Z1225⟩,⟨(R Z2185 u110 110),(R Z5673 u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7007 u95 95),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4508 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5355 u100 100) u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5800,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3359,Z7220,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3754,Z7506,(R Z188 u76 76)⟩,⟨Z958,Z4963,Z958,Z958⟩,⟨(R Z1815 u100 100),(R Z5456 u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2634,Z6790,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z343 7),Z4112,(R Z7784 u95 95),(R u7 Z343 7)⟩,⟨Z1109,Z5095,Z1109,Z1109⟩,⟨(R u71 Z2010 71),Z5606,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2755 117),Z6888,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u12 Z557 12),Z4342,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u121 Z1270 121),Z5215,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,(R Z5697 u100 100),Z2224,Z2224⟩,⟨(R u57 Z2946 57),Z7060,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z799,Z4580,Z799,Z799⟩,⟨Z1577,Z5373,Z1577,Z1577⟩,⟨Z2426,Z5854,Z2426,Z2426⟩,⟨Z3441,(R Z7258 u95 95),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,Z7293,(R u65 Z24 65)⟩,⟨(R u65 Z856 65),Z4672,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),Z5397,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,Z6725,Z2485,Z2485⟩⟩,⟨⟨Z269,Z3824,Z7605,Z269⟩,⟨(R u28 Z984 28),Z5005,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1836,(R Z5485 u109 109),Z1836,Z1836⟩,⟨Z2668,Z6821,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z424 65),Z4166,Z7844,(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),(R Z5128 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2054,Z5632,Z2054,Z2054⟩,⟨Z2830,Z6913,Z2830,Z2830⟩⟩,⟨⟨(R Z647 u109 109),Z4430,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1358,Z5292,Z1358,Z1358⟩,⟨(R u12 Z2252 12),Z5732,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u57 Z3032 57),Z7146,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,Z7384,(R u1 Z40 1)⟩,⟨Z901,Z4911,Z901,Z901⟩,⟨Z1743,Z5422,Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z6749,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3862,(R Z7654 u95 95),(R u7 Z309 7)⟩,⟨Z1015,Z5039,Z1015,Z1015⟩,⟨Z1925,Z5514,Z1925,Z1925⟩,⟨Z2684,(R Z6850 u95 95),Z2684,Z2684⟩⟩,⟨⟨Z484,Z4264,Z484,Z484⟩,⟨Z1209,Z5155,Z1209,Z1209⟩,⟨(R u121 Z2112 121),(R Z5657 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2863 117),Z6957,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4476 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5342,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5768,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),Z7194,(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,Z7468,(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z4945,Z917,Z917⟩,⟨Z1776,Z5442,Z1776,Z1776⟩,⟨Z2602,Z6772,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z331 71),Z4064,Z7713,(R u71 Z331 71)⟩,⟨(R u117 Z1064 117),Z5082,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,(R Z5589 u100 100),Z1977,Z1977⟩,⟨Z2707,Z6871,Z2707,Z2707⟩⟩,⟨⟨(R Z543 u76 76),Z4318,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1229,Z5192,Z1229,Z1229⟩,⟨Z2189,(R Z5679 u100 100),Z2189,Z2189⟩,⟨Z2910,Z7037,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z746 71),Z4528,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5360 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2401,(R Z5817 u109 109),Z2401,Z2401⟩,⟨Z3380,Z7225,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3775,Z7514,(R (R Z192 u76 76) u100 100)⟩,⟨Z968,(R Z4971 u109 109),Z968,Z968⟩,⟨Z1820,Z5463,Z1820,Z1820⟩,⟨Z2642,Z6794,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z363 71),Z4128,(R Z7794 u95 95),(R u71 Z363 71)⟩,⟨Z1121,Z5100,Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z5611,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6893,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4350,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u121 Z1277 121),Z5234,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,(R Z5706 u100 100),Z2233,Z2233⟩,⟨(R u121 Z2953 121),(R Z7073 u95 95),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z806 u76 76),Z4596,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u28 Z1611 28),Z5377,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2435,Z5868,Z2435,Z2435⟩,⟨Z3447,(R Z7262 u95 95),Z3447,Z3447⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36199 ok36199)
