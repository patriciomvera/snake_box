import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s27327 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112155286749195) (lf 7453340380972290916390) (lf 90117)) (node (lf 53328528777241) (lf 837755301054070812) (lf 53328528777241) (lf 53328528777241)) (node (lf 12101532530700077023300) (lf 125351037042742) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1720444884832075870) (lf 792708308187611144) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 756683911430455428) (lf 119856096395354) (lf 1071965570348154950) (lf 756683911430455428)) (node (lf 57727649128485) (lf 92363809013800) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192777) (lf 8634085135074296856634) (lf 62128917192777) (lf 62128917192777)) (node (lf 3424565) (lf 7305631306099873546252) (lf 3424565) (lf 3424565))) (node (node (lf 11879587985) (lf 7822194189957278826520) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 981879282806997036) (lf 16040468655) (lf 16040468655)) (node (lf 1008928926708908190) (lf 1008922871206690900) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457381) (lf 882786897804951572) (lf 3457381) (lf 3457381))) (node (node (lf 10805780629) (lf 1008889885857857560) (lf 10805780629) (lf 10805780629)) (node (lf 4228341815) (lf 98961818452020) (lf 4228341815) (lf 4228341815)) (node (lf 7584194667) (lf 855777395541000234) (lf 7584194667) (lf 7584194667)) (node (lf 1026904286984699928) (lf 7674728324857902694426) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 1138823) (lf 131950724382774) (lf 7231979454286396899370) (lf 1138823)) (node (lf 3422855203) (lf 8412670146501176623132) (lf 3422855203) (lf 3422855203)) (node (lf 8634058124478226456714) (lf 1008922871206674486) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3162383) (lf 8781541966586139164680) (lf 3162383) (lf 3162383))) (node (node (lf 81000833945388945089052676) (lf 1053967666459263076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768365985928) (lf 1008898681950765096) (lf 96768365985928) (lf 96768365985928)) (node (lf 5839167571) (lf 1008922871206674504) (lf 5839167571) (lf 5839167571)) (node (lf 3195205) (lf 765688909446594572) (lf 3195205) (lf 3195205))) (node (node (lf 46731190509573) (lf 8264952076524132401176) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030833297) (lf 1053936877918814252) (lf 132503030833297) (lf 132503030833297)) (node (lf 1876069) (lf 119853613269078) (lf 1876069) (lf 1876069)) (node (lf 3260783) (lf 7453232285785140805654) (lf 3260783) (lf 3260783))) (node (node (lf 120409073868947) (lf 1026904284770107416) (lf 120409073868947) (lf 120409073868947)) (node (lf 401441) (lf 8265096207105371308084) (lf 401441) (lf 401441)) (node (lf 69826438324327) (lf 6272523563778688778248) (lf 69826438324327) (lf 69826438324327)) (node (lf 774711497837576203) (lf 7010528447911373914144) (lf 774711497837576203) (lf 774711497837576203)))) (node (node (node (lf 2483200005) (lf 112159246352456) (lf 7674728344649111994430) (lf 2483200005)) (node (lf 99517145063557) (lf 1008892085283848220) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724033677) (lf 1053962166686400566) (lf 114912724033677) (lf 114912724033677)) (node (lf 3244315) (lf 7453151215494289850380) (lf 3244315) (lf 3244315))) (node (node (lf 1187979) (lf 6641530511643681980440) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 92365822541864) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745049) (lf 119855223881800) (lf 1745049) (lf 1745049)) (node (lf 3457357) (lf 8191291194421656813580) (lf 3457357) (lf 3457357))) (node (node (lf 7822122132367603810436) (lf 1080947480969265176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691405351) (lf 8634058105779951190060) (lf 3691405351) (lf 3691405351)) (node (lf 61029808136231) (lf 119855223980122) (lf 61029808136231) (lf 61029808136231)) (node (lf 3187075) (lf 882787997316579350) (lf 3187075) (lf 3187075))) (node (node (lf 10537361557) (lf 8855193845887406506012) (lf 10537361557) (lf 10537361557)) (node (lf 125908377182403) (lf 8855419039062914973748) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856913489) (lf 7453160220494521352200) (lf 62129856913489) (lf 62129856913489)) (node (lf 94567328563244) (lf 7674737335355692335136) (lf 94567328563244) (lf 94567328563244)))) (node (node (node (lf 581639) (lf 1080976070084001868) (lf 8191246189211708604484) (lf 581639)) (node (lf 783718705347707014) (lf 8043555127638289121320) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7449862223) (lf 131949851967542) (lf 7449862223) (lf 7449862223)) (node (lf 3309863) (lf 5903651734897633214476) (lf 3309863) (lf 3309863))) (node (node (lf 1140957193) (lf 756688305114120216) (lf 1140957193) (lf 1140957193)) (node (lf 11611185293) (lf 8855491090059883266088) (lf 11611185293) (lf 11611185293)) (node (lf 1826911) (lf 8412670172889455689804) (lf 1826911) (lf 1826911)) (node (lf 3359067) (lf 693635713455046676) (lf 3359067) (lf 3359067))) (node (node (lf 86871553228934) (lf 7822338305145354944536) (lf 86871553228934) (lf 86871553228934)) (node (lf 11585104751532957909018) (lf 954862082686631988) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13282160193960348811304) (lf 1080989263351119972) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 9060286475) (lf 7010510430214329516058) (lf 9060286475) (lf 9060286475))) (node (node (lf 6375596055) (lf 7822230220953321111580) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 1080962875072053300) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007715) (lf 7010501413119470108680) (lf 1007715) (lf 1007715)) (node (lf 98965375336500) (lf 7305766427282834440228) (lf 98965375336500) (lf 98965375336500))))) (node (node (node (node (lf 155659) (lf 119852807667723) (lf 7453376409769309945894) (lf 155659)) (node (lf 87046200935750735069642768) (lf 981870486714122268) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 8456306742) (lf 1663051) (lf 1663051)) (node (lf 3187075) (lf 7674701293364533772296) (lf 3187075) (lf 3187075))) (node (node (lf 106507) (lf 119855223881739) (lf 999913473465630800) (lf 106507)) (node (lf 3288670217) (lf 981877083783741480) (lf 3288670217) (lf 3288670217)) (node (lf 123709085573325) (lf 102263037935674) (lf 123709085573325) (lf 123709085573325)) (node (lf 3359035) (lf 7010501415318493364236) (lf 3359035) (lf 3359035))) (node (node (lf 1204243) (lf 8412490000317058220056) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 1053936877918666796) (lf 12819226791) (lf 12819226791)) (node (lf 53332689952801) (lf 1008922873220038740) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408231) (lf 5903651740395191353366) (lf 3408231) (lf 3408231))) (node (node (lf 1269787) (lf 1080947480969527320) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 98962892193844) (lf 69823216705591) (lf 69823216705591)) (node (lf 7584194661) (lf 96765278486576) (lf 7584194661) (lf 7584194661)) (node (lf 83572212875288) (lf 891797395594592282) (lf 83572212875288) (lf 83572212875288)))) (node (node (node (lf 1204363) (lf 102263910105146) (lf 8191210146121038413866) (lf 1204363)) (node (lf 11476983971) (lf 954848891365916700) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 1080980466318344246) (lf 44535388921925) (lf 44535388921925)) (node (lf 3293455) (lf 936823496263729160) (lf 3293455) (lf 3293455))) (node (node (lf 6346382602072256233604) (lf 128652189450342) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 92367433039912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531287650685304900) (lf 1080980466318344264) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3260743) (lf 7231979437793722482700) (lf 3260743) (lf 3260743))) (node (node (lf 83418980840614172431630340) (lf 8855247886883911794712) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1080961229026328720) (lf 8633995055385167888428) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 107598678058756990325784612) (lf 1080987063388209238) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375473) (lf 7010528442413815775254) (lf 3375473) (lf 3375473))) (node (node (lf 8043618171440365453450) (lf 1053925882802782232) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 8855392017465150701620) (lf 5033746499) (lf 5033746499)) (node (lf 110621361578709332567834702) (lf 7674476113383164837896) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 92368305307688) (lf 8191147090228696973344) (lf 92368305307688) (lf 92368305307688)))) (node (node (node (lf 10000343173) (lf 123154362794056) (lf 7674737351848366751806) (lf 10000343173)) (node (lf 125906229436549) (lf 8634103132980131954716) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713499443340) (lf 123152148201526) (lf 112713499443340) (lf 112713499443340)) (node (lf 3440925) (lf 8781316788803793485836) (lf 3440925) (lf 3440925))) (node (node (lf 1695889) (lf 7526974227183351070744) (lf 1695889) (lf 1695889)) (node (lf 11068532859376786292772) (lf 8855419032465845207080) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232909840411) (lf 1080987063388209224) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244369) (lf 5682272796012252938260) (lf 3244369) (lf 3244369))) (node (node (lf 7822230220957885309060) (lf 837753100420202520) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691307031) (lf 8855446056262632734764) (lf 3691307031) (lf 3691307031)) (node (lf 62129454243941) (lf 8634103170363527299168) (lf 62129454243941) (lf 62129454243941)) (node (lf 3416479) (lf 8781541974282720559126) (lf 3416479) (lf 3416479))) (node (node (lf 10805813389) (lf 774704902646890524) (lf 10805813389) (lf 10805813389)) (node (lf 125908377182341) (lf 8634085131775761973300) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454063665) (lf 5903651732698609958920) (lf 62129454063665) (lf 62129454063665)) (node (lf 1008900880973791243) (lf 936836690403262496) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 1630343) (lf 119855827861590) (lf 8191291225207982391364) (lf 1630343)) (node (lf 1384489) (lf 774711503340535848) (lf 1384489) (lf 1384489)) (node (lf 16040730831) (lf 102263037689914) (lf 16040730831) (lf 16040730831)) (node (lf 3244331) (lf 7010456379322219577356) (lf 3244331) (lf 3244331))) (node (node (lf 3288473609) (lf 8043537104443686584344) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 7822230229749414133804) (lf 3288719399) (lf 3288719399)) (node (lf 53332690001951) (lf 954875279644983372) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277151) (lf 7010483405318030360596) (lf 3277151) (lf 3277151))) (node (node (lf 18143619768329) (lf 8412634115505134338072) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819325083) (lf 1026919677798301748) (lf 12819325083) (lf 12819325083)) (node (lf 61030076801067) (lf 720652914045222924) (lf 61030076801067) (lf 61030076801067)) (node (lf 810731499300257803) (lf 7010528444612839030810) (lf 810731499300257803) (lf 810731499300257803))) (node (node (lf 12819112095) (lf 810733703289798684) (lf 12819112095) (lf 12819112095)) (node (lf 13826056326) (lf 981886979388424246) (lf 13826056326) (lf 13826056326)) (node (lf 811059) (lf 6494001586253917896712) (lf 811059) (lf 811059)) (node (lf 98962892029963) (lf 7674737337554715590692) (lf 98962892029963) (lf 98962892029963))))) (node (node (node (node (lf 548883) (lf 125353386082358) (lf 909818391173873702) (lf 548883)) (node (lf 8264866511433774596240) (lf 1053928081825792028) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 129206509478091) (lf 1008918473160097846) (lf 129206509478091) (lf 129206509478091)) (node (lf 3178761) (lf 7305793433487435923464) (lf 3178761) (lf 3178761))) (node (node (lf 1155211) (lf 123152148201483) (lf 1155211) (lf 1155211)) (node (lf 97318121824421) (lf 1080956277062287400) (lf 97318121824421) (lf 97318121824421)) (node (lf 132505178579089) (lf 981896874993221704) (lf 132505178579089) (lf 132505178579089)) (node (lf 3506491) (lf 7305658327697637818380) (lf 3506491) (lf 3506491))) (node (node (lf 10134659219) (lf 774702707247513624) (lf 10134659219) (lf 10134659219)) (node (lf 3288719405) (lf 837764097147093036) (lf 3288719405) (lf 3288719405)) (node (lf 193520556703776) (lf 1026937271729553492) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309929) (lf 7010483406417541988374) (lf 3309929) (lf 3309929))) (node (node (lf 85232590957989897410068490) (lf 981868288496320536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819316910) (lf 918833285802065972) (lf 12819316910) (lf 12819316910)) (node (lf 7315693613) (lf 999913474338046032) (lf 7315693613) (lf 7315693613)) (node (lf 837755296490422283) (lf 936833391868379162) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 1597587) (lf 1008908580441292858) (lf 8781541985277836836906) (lf 1597587)) (node (lf 55528894341157) (lf 1053928081825906716) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 125351037157430) (lf 44535388872717) (lf 44535388872717)) (node (lf 3227925) (lf 5903624713299868942348) (lf 3227925) (lf 3227925))) (node (node (lf 7527046286980775231620) (lf 9329164390) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129205167055019) (lf 8043735271623384268840) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295802005) (lf 125351037157448) (lf 14295802005) (lf 14295802005)) (node (lf 3457353) (lf 8191210129628363997196) (lf 3457353) (lf 3457353))) (node (node (lf 117110136283283) (lf 918817891968008216) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 954857685848326188) (lf 3959857203) (lf 3959857203)) (node (lf 1876132) (lf 128649974825046) (lf 1876132) (lf 1876132)) (node (lf 3482023) (lf 7453340372176197894166) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236557) (lf 1053925884144992280) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 1026919677798563892) (lf 1613893) (lf 1613893)) (node (lf 132507192090831) (lf 7010429355525432049672) (lf 132507192090831) (lf 132507192090831)) (node (lf 92368305569832) (lf 7305766425083811184672) (lf 92368305569832) (lf 92368305569832)))) (node (node (node (lf 11074117765) (lf 9060728904) (lf 8191264200311683235902) (lf 11074117765)) (node (lf 56628540153895) (lf 1080949679992913948) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 125351171489846) (lf 5436465223) (lf 5436465223)) (node (lf 3178785) (lf 6272568601973985820684) (lf 3178785) (lf 3178785))) (node (node (lf 1302663) (lf 8412417942723020161048) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 8634085125178692206632) (lf 97318390292645) (lf 97318390292645)) (node (lf 12765696389844702937114) (lf 1080989262411497544) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3424597) (lf 7674521155976508391444) (lf 3424597) (lf 3424597))) (node (node (lf 84022336846697872777953286) (lf 83568655663128) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 450585) (lf 1026915281496997932) (lf 450585) (lf 450585)) (node (lf 62129454243881) (lf 123153758863456) (lf 62129454243881) (lf 62129454243881)) (node (lf 3539325) (lf 6125039693076896153626) (lf 3539325) (lf 3539325))) (node (node (lf 2214846491) (lf 8264916049926136627228) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276495052932) (lf 8634103146174271488052) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13577312604388730732592) (lf 693629116385280008) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 94567329153068) (lf 7010510435711887654948) (lf 94567329153068) (lf 94567329153068)))) (node (node (node (lf 79790579942186610048679940) (lf 125353386082390) (lf 8191264204709729747014) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 7822230227550390878248) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972615) (lf 8855355991966666555450) (lf 14966972615) (lf 14966972615)) (node (lf 3457325) (lf 8191048000041778364428) (lf 3457325) (lf 3457325))) (node (node (lf 5436219409) (lf 8633832914803465977880) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 810742497772208172) (lf 4228243499) (lf 4228243499)) (node (lf 69825364418591) (lf 1026932872072429644) (lf 69825364418591) (lf 69825364418591)) (node (lf 3440993) (lf 720657311219318804) (lf 3440993) (lf 3440993))) (node (node (lf 2214797333) (lf 954846689658306584) (lf 2214797333) (lf 2214797333)) (node (lf 1532085) (lf 98964502659124) (lf 1532085) (lf 1532085)) (node (lf 109412288176133265261412394) (lf 855766400827375638) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 837753102903230488) (lf 8781415875692177211418) (lf 837753102903230488) (lf 837753102903230488))) (node (node (lf 14966579355) (lf 85767678771228) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 1053944574500094006) (lf 40136939708425) (lf 40136939708425)) (node (lf 958549) (lf 7674593206973476683784) (lf 958549) (lf 958549)) (node (lf 1080962875944468532) (lf 7305676356389798494246) (lf 1080962875944468532) (lf 1080962875944468532))))) (node (node (node (node (lf 1138821) (lf 6845546507) (lf 999890383721447462) (lf 1138821)) (node (lf 1008894837687255184) (lf 918820092736274460) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 120410416439491) (lf 1080976068271767606) (lf 120410416439491) (lf 120410416439491)) (node (lf 3293449) (lf 882780300735184904) (lf 3293449) (lf 3293449))) (node (node (lf 1155085) (lf 1080987065200279648) (lf 1155085) (lf 1155085)) (node (lf 792726454291169416) (lf 8855274917277769089064) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1080978823360118928) (lf 1080976068271767624) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3350935) (lf 7010528436916257636364) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 7527082313574408159256) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 981879282807144492) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709957996704) (lf 8855491114249139077204) (lf 123709957996704) (lf 123709957996704)) (node (lf 3441003) (lf 6272631657866327261206) (lf 3441003) (lf 3441003))) (node (node (lf 120409073885339) (lf 1008889886260592664) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015844126878) (lf 8633995059783214399540) (lf 105015844126878) (lf 105015844126878)) (node (lf 69826572574827) (lf 130849736343656) (lf 69826572574827) (lf 69826572574827)) (node (lf 1026906486276390940) (lf 7010510433512864399392) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1409359877) (lf 1053944576715079738) (lf 891809490222497840) (lf 1409359877)) (node (lf 125905424130211) (lf 8412697168098940895260) (lf 125905424130211) (lf 125905424130211)) (node (lf 12249124497688531337228) (lf 8456421430) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 3277079) (lf 6493920523659648335884) (lf 3277079) (lf 3277079))) (node (node (lf 647185) (lf 131949851967499) (lf 647185) (lf 647185)) (node (lf 8633913990596238000266) (lf 8855392010868080934952) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1540282755446358086) (lf 1008926169741606984) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 3260747) (lf 7674737324360576057356) (lf 3260747) (lf 3260747))) (node (node (lf 117110136316053) (lf 1008889885857595416) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557072917) (lf 1026915279752052780) (lf 3557072917) (lf 3557072917)) (node (lf 57731273482311) (lf 1008926170144309338) (lf 57731273482311) (lf 57731273482311)) (node (lf 3424627) (lf 8781505945485701529622) (lf 3424627) (lf 3424627))) (node (node (lf 1279039888305635340) (lf 7822176177757792567324) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55531042086981) (lf 98964502921268) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080995317913600174) (lf 6124994647185017716744) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 92368305897512) (lf 8781505950983259668512) (lf 92368305897512) (lf 92368305897512)))) (node (node (node (lf 13221798021) (lf 1026932874287022156) (lf 999903577860980798) (lf 13221798021)) (node (lf 88859811120685952419553286) (lf 774711498508697640) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 128649974825014) (lf 6375989323) (lf 6375989323)) (node (lf 3162407) (lf 7305586270103599759372) (lf 3162407) (lf 3162407))) (node (node (lf 1695903) (lf 702645113209454616) (lf 1695903) (lf 1695903)) (node (lf 11611234445) (lf 8855464068462118993960) (lf 11611234445) (lf 11611234445)) (node (lf 14899962010) (lf 8456552520) (lf 14899962010) (lf 14899962010)) (node (lf 3359063) (lf 7010456383720266088468) (lf 3359063) (lf 3359063))) (node (node (lf 711652314142883974) (lf 83569729404952) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1405152774043533336) (lf 1053936879261270060) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 62129453998121) (lf 1080989262411513956) (lf 62129453998121) (lf 62129453998121)) (node (lf 3441023) (lf 7305631313796454940698) (lf 3441023) (lf 3441023))) (node (node (lf 2080595991) (lf 774704906270769180) (lf 2080595991) (lf 2080595991)) (node (lf 56630687883331) (lf 1080962874132447284) (lf 56630687883331) (lf 56630687883331)) (node (lf 132507124760752) (lf 7674566185375712411656) (lf 132507124760752) (lf 132507124760752)) (node (lf 837768496066019380) (lf 765702103586127908) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 79791760605869320014209030) (lf 9060728918) (lf 936857581124190278) (lf 79791760605869320014209030)) (node (lf 2751782921) (lf 810740298748952616) (lf 2751782921) (lf 2751782921)) (node (lf 62127843434569) (lf 954865384040333370) (lf 62127843434569) (lf 62127843434569)) (node (lf 3211569) (lf 6272613637970259607564) (lf 3211569) (lf 3211569))) (node (node (lf 14026940557) (lf 774702702415675416) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 94562832269356) (lf 7449600047) (lf 7449600047)) (node (lf 123710025195679) (lf 1053954470105104460) (lf 123710025195679) (lf 123710025195679)) (node (lf 3539297) (lf 7305766418486741418004) (lf 3539297) (lf 3539297))) (node (node (lf 88520954929289) (lf 8634031073187070640152) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482909) (lf 8633913994989921583156) (lf 1482909) (lf 1482909)) (node (lf 15973834922) (lf 936836691275677728) (lf 15973834922) (lf 15973834922)) (node (lf 981868290979348504) (lf 7453340374375221149722) (lf 981868290979348504) (lf 981868290979348504))) (node (node (lf 8191210140627843104918) (lf 85768752513052) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874309) (lf 116553870278710) (lf 57729796874309) (lf 57729796874309)) (node (lf 1007707) (lf 7010528434717234380808) (lf 1007707) (lf 1007707)) (node (lf 102258474139659) (lf 8191147093527231856678) (lf 102258474139659) (lf 102258474139659)))))) (node (node (node (node (node (lf 155653) (lf 116557292929078) (lf 8191210143922015158310) (lf 155653)) (node (lf 53328528777233) (lf 918820090991411228) (lf 53328528777233) (lf 53328528777233)) (node (lf 12101424440460528091144) (lf 6845694006) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1720444884832075838) (lf 7231979435594699227144) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 756688309476966532) (lf 1053962168901124186) (lf 936859780147445834) (lf 756688309476966532)) (node (lf 2751766537) (lf 918826688061030440) (lf 2751766537) (lf 2751766537)) (node (lf 62127843385361) (lf 1008908579568877626) (lf 62127843385361) (lf 62127843385361)) (node (lf 3506485) (lf 7674566187574735667212) (lf 3506485) (lf 3506485))) (node (node (lf 14027071633) (lf 774702704563159064) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 1008900880973873196) (lf 11745452199) (lf 11745452199)) (node (lf 123160269275294) (lf 116556688965716) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506533) (lf 7674737328758622568468) (lf 3506533) (lf 3506533))) (node (node (lf 10268876937) (lf 1026904284635775000) (lf 10268876937) (lf 10268876937)) (node (lf 8523341883) (lf 981883680853655604) (lf 8523341883) (lf 8523341883)) (node (lf 7315742821) (lf 936845487368699952) (lf 7315742821) (lf 7315742821)) (node (lf 83571944243224) (lf 882790196339834906) (lf 83571944243224) (lf 83571944243224)))) (node (node (node (lf 1204359) (lf 9060728886) (lf 7305766430581369323562) (lf 1204359)) (node (lf 2886000675) (lf 954848889755303964) (lf 2886000675) (lf 2886000675)) (node (lf 8634058123378647646346) (lf 1026937269984591926) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3211535) (lf 7674755336560062316552) (lf 3211535) (lf 3211535))) (node (node (lf 81000834017446539126980612) (lf 125352782102539) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 1026913080728682536) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1026937269984591944) (lf 6107603027) (lf 6107603027)) (node (lf 3162439) (lf 7010555458514021908492) (lf 3162439) (lf 3162439))) (node (node (lf 46732801187861) (lf 8412526029114077249560) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030800529) (lf 1080958476085690412) (lf 132503030800529) (lf 132503030800529)) (node (lf 57731139018789) (lf 1080983764853276758) (lf 57731139018789) (lf 57731139018789)) (node (lf 3285391) (lf 8191102048734865047574) (lf 3285391) (lf 3285391))) (node (node (lf 6862900449933387776138) (lf 8634103130781108699160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926021586976) (lf 8412670159695316156468) (lf 175926021586976) (lf 175926021586976)) (node (lf 69826438324303) (lf 7231754255613330292744) (lf 69826438324303) (lf 69826438324303)) (node (lf 810740295393411083) (lf 7010555469509138186272) (lf 810740295393411083) (lf 810740295393411083)))) (node (node (node (lf 4630683653) (lf 116557561364552) (lf 8191237178713918963774) (lf 4630683653)) (node (lf 125906229469349) (lf 8634085118581622439964) (lf 125906229469349) (lf 125906229469349)) (node (lf 114362968260804) (lf 1080983764853276726) (lf 114362968260804) (lf 114362968260804)) (node (lf 3277083) (lf 7674512144379207122956) (lf 3277083) (lf 3277083))) (node (node (lf 1187975) (lf 702645108377616408) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 92367433154600) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843353) (lf 1026943867054456904) (lf 1843353) (lf 1843353)) (node (lf 3490125) (lf 999876090070286348) (lf 3490125) (lf 3490125))) (node (node (lf 7822230220957885309074) (lf 83571339870232) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691405335) (lf 8412724198492798189612) (lf 3691405335) (lf 3691405335)) (node (lf 13208364209916567371846) (lf 1053962168028708954) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3219847) (lf 7674737329858134196246) (lf 3219847) (lf 3219847))) (node (node (lf 10537361549) (lf 756690507761254428) (lf 10537361549) (lf 10537361549)) (node (lf 125908377247941) (lf 981883683269722164) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856913457) (lf 7674521149379438624776) (lf 62129856913457) (lf 62129856913457)) (node (lf 918828887084204043) (lf 8191246169420499304480) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 1122439) (lf 112158642372619) (lf 891820485338775620) (lf 1122439)) (node (lf 92370185240710) (lf 8264916056523206393896) (lf 92370185240710) (lf 92370185240710)) (node (lf 14027448523) (lf 918836583665827898) (lf 14027448523) (lf 14027448523)) (node (lf 3326247) (lf 6125012663782550487052) (lf 3326247) (lf 3326247))) (node (node (lf 2214731789) (lf 7527028270378879615000) (lf 2214731789) (lf 2214731789)) (node (lf 792728653582860428) (lf 1053934680238014504) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332690034775) (lf 954875278034370636) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391835) (lf 6125039689778361270292) (lf 3391835) (lf 3391835))) (node (node (lf 1253401) (lf 918817892639277080) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957843482) (lf 98961818304564) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13282160193960214593576) (lf 1080992560946430054) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 702645114081869848) (lf 7305658335394219212826) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 6375858207) (lf 8043591149838238384156) (lf 6375858207) (lf 6375858207)) (node (lf 113263053914246) (lf 102259413696566) (lf 113263053914246) (lf 113263053914246)) (node (lf 1007699) (lf 7305649318299359805448) (lf 1007699) (lf 1007699)) (node (lf 981883683873701940) (lf 8191210142822503530532) (lf 981883683873701940) (lf 981883683873701940))))) (node (node (node (node (lf 286731) (lf 119856096297014) (lf 7674737338654227218470) (lf 286731)) (node (lf 88521357631641) (lf 1008892084880998428) (lf 88521357631641) (lf 88521357631641)) (node (lf 58829979623499) (lf 954875276826345526) (lf 58829979623499) (lf 58829979623499)) (node (lf 3195139) (lf 8191210127429340741640) (lf 3195139) (lf 3195139))) (node (node (lf 221195) (lf 1026943867054456843) (lf 1071971067906293840) (lf 221195)) (node (lf 7046832169) (lf 1008898681950617640) (lf 7046832169) (lf 7046832169)) (node (lf 132505178595533) (lf 1053944575842664506) (lf 132505178595533) (lf 132505178595533)) (node (lf 3391803) (lf 738667311682322444) (lf 3391803) (lf 3391803))) (node (node (lf 1543675923) (lf 774702705636900888) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 1080958476085542956) (lf 16040452263) (lf 16040452263)) (node (lf 193520556818512) (lf 1026937270118940756) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424615) (lf 7010456384819777716246) (lf 3424615) (lf 3424615))) (node (node (lf 50031738724379) (lf 83571340132376) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705567) (lf 1053941275965325364) (lf 69823216705567) (lf 69823216705567)) (node (lf 7584194637) (lf 936853183950094398) (lf 7584194637) (lf 7584194637)) (node (lf 756690501989793803) (lf 8781541976481743814682) (lf 756690501989793803) (lf 756690501989793803)))) (node (node (node (lf 1335435) (lf 102260353220619) (lf 855777394668585002) (lf 1335435)) (node (lf 93469629776035) (lf 981870486714236956) (lf 93469629776035) (lf 93469629776035)) (node (lf 44535388921869) (lf 116556688949302) (lf 44535388921869) (lf 44535388921869)) (node (lf 3326223) (lf 999873891047030792) (lf 3326223) (lf 3326223))) (node (node (lf 7526974222789667537028) (lf 131950724382822) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884532267569981440010) (lf 8412634124301227360296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1531287650685304852) (lf 116556688949320) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3293511) (lf 7305766414088694906892) (lf 3293511) (lf 3293511))) (node (node (lf 86321931657363) (lf 810731504266543128) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080961229026295952) (lf 8855355984270085161004) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 107598678076771388835266596) (lf 125351171489878) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408241) (lf 7010555464011580047382) (lf 3408241) (lf 3408241))) (node (node (lf 8043618172539877081226) (lf 1080947480969658392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 954862085505450036) (lf 13356277955) (lf 13356277955)) (node (lf 110620845065368920025317422) (lf 5534689829625983565832) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 837761893560287243) (lf 792721502327144480) (lf 837761893560287243) (lf 837761893560287243)))) (node (node (node (lf 11074084997) (lf 125353386082376) (lf 8191246185913173721150) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 8855464061865049227292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114362968211596) (lf 1053965465221333046) (lf 114362968211596) (lf 114362968211596)) (node (lf 3473693) (lf 5682272791614206427148) (lf 3473693) (lf 3473693))) (node (node (lf 1302667) (lf 7822122132363240767512) (lf 1302667) (lf 1302667)) (node (lf 11068532859376786292748) (lf 981877086199955496) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 50033349713947) (lf 123153758814280) (lf 50033349713947) (lf 50033349713947)) (node (lf 3342673) (lf 5903633724897170210836) (lf 3342673) (lf 3342673))) (node (node (lf 1237015) (lf 837753102030815256) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1026915279886385196) (lf 34638307581975) (lf 34638307581975)) (node (lf 57731273498697) (lf 8855464099248444571744) (lf 57731273498697) (lf 57731273498697)) (node (lf 3441021) (lf 7674755344256643710998) (lf 3441021) (lf 3441021))) (node (node (lf 10537312397) (lf 7527046286976412385308) (lf 10537312397) (lf 10537312397)) (node (lf 1026937276964839618) (lf 8855446060660679245876) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13577312605488510992464) (lf 7231817306008113594376) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 94564845453323) (lf 8781587015776552484896) (lf 94564845453323) (lf 94564845453323)))) (node (node (node (lf 1122313) (lf 119852807929867) (lf 936856481612562500) (lf 1122313)) (node (lf 26940786663461) (lf 810740295527727144) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 7822338323837052616762) (lf 13893198023) (lf 13893198023)) (node (lf 3260715) (lf 7231817308207136849932) (lf 3260715) (lf 3260715))) (node (node (lf 5435957257) (lf 8264898033328603856920) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 810742496698466348) (lf 4228259887) (lf 4228259887)) (node (lf 69825498701855) (lf 112157031841868) (lf 69825498701855) (lf 69825498701855)) (node (lf 3318163) (lf 7231844334202947633172) (lf 3318163) (lf 3318163))) (node (node (lf 2214797335) (lf 918817893713018904) (lf 2214797335) (lf 2214797335)) (node (lf 12550758555) (lf 98962892046388) (lf 12550758555) (lf 12550758555)) (node (lf 61030076604459) (lf 855760903269236748) (lf 61030076604459) (lf 61030076604459)) (node (lf 83571943850008) (lf 7305676349792728727578) (lf 83571943850008) (lf 83571943850008))) (node (node (lf 14966595743) (lf 837755296490635292) (lf 14966595743) (lf 14966595743)) (node (lf 113263053914246) (lf 1008908577555300406) (lf 113263053914246) (lf 113263053914246)) (node (lf 679987) (lf 7010510420318724866056) (lf 679987) (lf 679987)) (node (lf 98965375467572) (lf 891802893152731172) (lf 98965375467572) (lf 98965375467572))))) (node (node (node (node (lf 548899) (lf 125351036895243) (lf 8781559997477323096102) (lf 548899)) (node (lf 1008894837821505688) (lf 1080949679992668188) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 120410282221763) (lf 1026932871938015286) (lf 120410282221763) (lf 120410282221763)) (node (lf 3211529) (lf 7453367386077380771848) (lf 3211529) (lf 3211529))) (node (node (lf 1269899) (lf 123154631278688) (lf 1269899) (lf 1269899)) (node (lf 92919941079177) (lf 92367432892456) (lf 92919941079177) (lf 92919941079177)) (node (lf 132506252353681) (lf 1008918473160097864) (lf 132506252353681) (lf 132506252353681)) (node (lf 3522875) (lf 8191102043237306908684) (lf 3522875) (lf 3522875))) (node (node (lf 10403094675) (lf 810731499434704920) (lf 10403094675) (lf 10403094675)) (node (lf 3288703017) (lf 918828887084433452) (lf 3288703017) (lf 3288703017)) (node (lf 15101321425) (lf 1053958868151615572) (lf 15101321425) (lf 15101321425)) (node (lf 3342697) (lf 7305631311597431685142) (lf 3342697) (lf 3342697))) (node (node (lf 120407194837147) (lf 8855419023669752184856) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819316894) (lf 8265060178308352278580) (lf 12819316894) (lf 12819316894)) (node (lf 7315497005) (lf 114357464531024) (lf 7315497005) (lf 7315497005)) (node (lf 85770967253020) (lf 8781650062872800903194) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 1597603) (lf 1026922978950807610) (lf 7305766433879904206896) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 1080949679992782876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124497688531386436) (lf 6845808694) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 3162391) (lf 6051198665889813790732) (lf 3162391) (lf 3162391))) (node (node (lf 139275) (lf 1080992562758418538) (lf 139275) (lf 139275)) (node (lf 6862972516324592599178) (lf 8265096200508301541416) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295793812) (lf 6845808712) (lf 14295793812) (lf 14295793812)) (node (lf 3490121) (lf 855760901994168332) (lf 3490121) (lf 3490121))) (node (node (lf 99516339658901) (lf 954846689523843096) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959873587) (lf 8634031084182186917932) (lf 3959873587) (lf 3959873587)) (node (lf 15369535652) (lf 8456552534) (lf 15369535652) (lf 15369535652)) (node (lf 3506545) (lf 7674701301061115166742) (lf 3506545) (lf 3506545))) (node (node (lf 15944730714125) (lf 1080947481909264408) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 98962892308532) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507192090799) (lf 7305577260705321746440) (lf 132507192090799) (lf 132507192090799)) (node (lf 981877087072370728) (lf 7674701306558673305632) (lf 981877087072370728) (lf 981877087072370728)))) (node (node (node (lf 13221601413) (lf 8456306699) (lf 909831585313407038) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 85770363519004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 1053967664244621366) (lf 6376005711) (lf 6376005711)) (node (lf 3211553) (lf 6493929530858903093260) (lf 3211553) (lf 3211553))) (node (node (lf 1433735) (lf 702645111598841880) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 8855446054063609479208) (lf 11879686315) (lf 11879686315)) (node (lf 12765696388194831515674) (lf 125352782102600) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3473749) (lf 675621314945531924) (lf 3473749) (lf 3473749))) (node (node (lf 84023517438318590189256710) (lf 981868287690866712) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434217) (lf 1053936877919060012) (lf 434217) (lf 434217)) (node (lf 57731273269289) (lf 1053965466563592288) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359103) (lf 6272613645666841002010) (lf 3359103) (lf 3359103))) (node (node (lf 2214846487) (lf 8412490002516081475612) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964839556) (lf 8855464075059188760628) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 132507191877809) (lf 7010483398720960593928) (lf 132507191877809) (lf 132507191877809)) (node (lf 98965106638900) (lf 8191102056431446442020) (lf 98965106638900) (lf 98965106638900)))) (node (node (node (lf 79791760533807327459983364) (lf 9060532310) (lf 909835983359918150) (lf 79791760533807327459983364)) (node (lf 3288670247) (lf 810740297675210792) (lf 3288670247) (lf 3288670247)) (node (lf 16040714439) (lf 918836587021303866) (lf 16040714439) (lf 16040714439)) (node (lf 3506477) (lf 693631315408535564) (lf 3506477) (lf 3506477))) (node (node (lf 9731940489) (lf 8855193843688383250456) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 8633886968994110799916) (lf 7449468971) (lf 7449468971)) (node (lf 105784551419033653416149022) (lf 8634103159368411021388) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473761) (lf 7231862348601457147924) (lf 3473761) (lf 3473761))) (node (node (lf 1677893641) (lf 8043735262827291246616) (lf 1677893641) (lf 1677893641)) (node (lf 1532077) (lf 837768491569725492) (lf 1532077) (lf 1532077)) (node (lf 109412288167125515646877738) (lf 936831193717538838) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 83571943997464) (lf 7674638252865355120666) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 12819095703) (lf 981870486713974812) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874311) (lf 1080966172666970166) (lf 57729796874311) (lf 57729796874311)) (node (lf 958517) (lf 8191102041038283653128) (lf 958517) (lf 958517)) (node (lf 98965107228724) (lf 8781415882289246978086) (lf 98965107228724) (lf 98965107228724))))) (node (node (node (node (lf 1204357) (lf 9328967734) (lf 8781650069469870669862) (lf 1204357)) (node (lf 1335331) (lf 8633995046589074866204) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 112158642372662) (lf 129207314768067) (lf 129207314768067)) (node (lf 3326217) (lf 7674737322161552801800) (lf 3326217) (lf 3326217))) (node (node (lf 42333143965709) (lf 123154363039840) (lf 42333143965709) (lf 42333143965709)) (node (lf 96768366002340) (lf 837761898123837480) (lf 96768366002340) (lf 96768366002340)) (node (lf 8855446076609906966672) (lf 112158642372680) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3408193) (lf 7305676342096147333132) (lf 3408193) (lf 3408193))) (node (node (lf 29139004497941) (lf 7822230218754297856024) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849709) (lf 1008900880974020652) (lf 132503030849709) (lf 132503030849709)) (node (lf 6913040483) (lf 1053958869493825620) (lf 6913040483) (lf 6913040483)) (node (lf 3457387) (lf 6493992586751244533782) (lf 3457387) (lf 3457387))) (node (node (lf 102815008776339) (lf 8634085116382599184408) (lf 102815008776339) (lf 102815008776339)) (node (lf 516145) (lf 918833288486420532) (lf 516145) (lf 516145)) (node (lf 69826572574823) (lf 5460866824533992112136) (lf 69826572574823) (lf 69826572574823)) (node (lf 85770967498780) (lf 7305658338692754096160) (lf 85770967498780) (lf 85770967498780)))) (node (node (node (lf 2483101701) (lf 1080966172666970123) (lf 999895881279586352) (lf 2483101701)) (node (lf 125906229436579) (lf 8634058096983858167836) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912724082885) (lf 1008926169741606966) (lf 114912724082885) (lf 114912724082885)) (node (lf 3293463) (lf 7010429357724455305228) (lf 3293463) (lf 3293463))) (node (node (lf 385055) (lf 131950724497520) (lf 385055) (lf 385055)) (node (lf 8633913991695749628042) (lf 954855488435683368) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1540282755446358038) (lf 119853613269064) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 3342667) (lf 8191246158425383026700) (lf 3342667) (lf 3342667))) (node (node (lf 117110136348821) (lf 1026904284635512856) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363716796102272647188) (lf 94564845797420) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 61029942616135) (lf 8855446081551400173658) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506547) (lf 7305793441184017317910) (lf 3506547) (lf 3506547))) (node (node (lf 1279038238836817932) (lf 756690505076899868) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681079912863791333380) (lf 8265123228703135580212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957436039342) (lf 7010438362724686807048) (lf 131957436039342) (lf 131957436039342)) (node (lf 810742494416699403) (lf 7305793446681575456800) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 73735) (lf 1026932874555457612) (lf 8781650082664010203198) (lf 73735)) (node (lf 88859811120685952352403462) (lf 774711499716657192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 131948912361526) (lf 7449731147) (lf 7449731147)) (node (lf 3211559) (lf 7453160222693544607756) (lf 3211559) (lf 3211559))) (node (node (lf 1695919) (lf 6346436649659320827928) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 1026913082473742376) (lf 11879686309) (lf 11879686309)) (node (lf 122060489179290) (lf 1080992560946430024) (lf 122060489179290) (lf 122060489179290)) (node (lf 3408215) (lf 7231817312605183361044) (lf 3408215) (lf 3408215))) (node (node (lf 711652314142883974) (lf 1053925882802536472) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1531963) (lf 837768490630168628) (lf 1531963) (lf 1531963)) (node (lf 13282160193960349040680) (lf 125352782119012) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473791) (lf 7674566195271317061658) (lf 3473791) (lf 3473791))) (node (node (lf 4228112411) (lf 810733698457960476) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 98964503052340) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507124760752) (lf 8191075019440519381000) (lf 132507124760752) (lf 132507124760752)) (node (lf 98965106786356) (lf 7010555471708161441828) (lf 98965106786356) (lf 98965106786356)))) (node (node (node (lf 92919001391241) (lf 8456421387) (lf 8781587036667273412678) (lf 92919001391241)) (node (lf 7046766631) (lf 8855247895680004816936) (lf 7046766631) (lf 7046766631)) (node (lf 53331750395977) (lf 102263037804602) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244337) (lf 6493974566855176880140) (lf 3244337) (lf 3244337))) (node (node (lf 10805715081) (lf 6862963498122637312024) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 918828887084285996) (lf 11879702699) (lf 11879702699)) (node (lf 123160269373646) (lf 1053954471447314508) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375461) (lf 8191210134026410508308) (lf 3375461) (lf 3375461))) (node (node (lf 10805780631) (lf 8855392002071987912728) (lf 10805780631) (lf 10805780631)) (node (lf 1417373) (lf 837768495193604148) (lf 1417373) (lf 1417373)) (node (lf 130857655943338) (lf 999887086058979360) (lf 130857655943338) (lf 130857655943338)) (node (lf 1008889888475185176) (lf 8191210137324945391642) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 1318945) (lf 1053928081825644572) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 5771952182) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007675) (lf 7305676339897124077576) (lf 1007675) (lf 1007675)) (node (lf 102263909990454) (lf 792724800862027814) (lf 102263909990454) (lf 102263909990454)))))) (node (node (node (node (node (lf 286725) (lf 116553870131211) (lf 855775195645329446) (lf 286725)) (node (lf 6509830173) (lf 954848888547246108) (lf 6509830173) (lf 6509830173)) (node (lf 12101532526851584983048) (lf 128649974579254) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1720444884831944766) (lf 7305766411889671651336) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 756688309946753158) (lf 1080983766665396314) (lf 8781650089261079969866) (lf 756688309946753158)) (node (lf 7046766629) (lf 954855485616865320) (lf 7046766629) (lf 7046766629)) (node (lf 101553901283135817486237712) (lf 8855464078357723643962) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3522869) (lf 8191075021639542636556) (lf 3522869) (lf 3522869))) (node (node (lf 14027202705) (lf 8043555118842196099096) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 1026915279751790636) (lf 12819226795) (lf 12819226795)) (node (lf 122610177917086) (lf 8265123246295321624660) (lf 122610177917086) (lf 122610177917086)) (node (lf 3539301) (lf 891794097059708948) (lf 3539301) (lf 3539301))) (node (node (lf 10805780617) (lf 83569729519640) (lf 10805780617) (lf 10805780617)) (node (lf 8523341879) (lf 1008905279020531764) (lf 8523341879) (lf 8523341879)) (node (lf 7315742797) (lf 936845487771353136) (lf 7315742797) (lf 7315742797)) (node (lf 83569729011723) (lf 7674737332057157451802) (lf 83569729011723) (lf 83569729011723)))) (node (node (node (lf 1335431) (lf 8456159243) (lf 7453340383171314171946) (lf 1335431)) (node (lf 11208532131) (lf 8634031075386093895708) (lf 11208532131) (lf 11208532131)) (node (lf 8634058124478159274122) (lf 116555078336566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3244303) (lf 909801898499457032) (lf 3244303) (lf 3244303))) (node (node (lf 112710479126669) (lf 125353654730852) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831877675) (lf 92365822427176) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 116555078336584) (lf 6107619411) (lf 6107619411)) (node (lf 3211591) (lf 7674638245168773726220) (lf 3211591) (lf 3211591))) (node (node (lf 83417800140907063963435012) (lf 810731502655930392) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 797232803100295312) (lf 8412634126500250615852) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 107598678076773038304280644) (lf 1026943867054456918) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309935) (lf 747680008495218710) (lf 3309935) (lf 3309935))) (node (node (lf 8043492070650799079562) (lf 8855464059666025971736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 954862083894837300) (lf 1597507) (lf 1597507)) (node (lf 69826438291535) (lf 7305541231908302716936) (lf 69826438291535) (lf 69826438291535)) (node (lf 92368036872232) (lf 7305703374689027883040) (lf 92368036872232) (lf 92368036872232)))) (node (node (node (lf 4630814725) (lf 9060401224) (lf 882809987549134910) (lf 4630814725)) (node (lf 125905424130181) (lf 1008892086894460956) (lf 125905424130181) (lf 125905424130181)) (node (lf 936861435992506508) (lf 119855223881782) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3375389) (lf 8191020978444014092300) (lf 3375389) (lf 3375389))) (node (node (lf 1302673) (lf 6862891440528599253016) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 8412697174696010661928) (lf 26941055082509) (lf 26941055082509)) (node (lf 15034122392) (lf 123152148201544) (lf 15034122392) (lf 15034122392)) (node (lf 3178833) (lf 8781650055176219508748) (lf 3178833) (lf 3178833))) (node (node (lf 7822230218758660702340) (lf 837753098406936600) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228309031) (lf 1008900881376870444) (lf 4228309031) (lf 4228309031)) (node (lf 13208337187768711561254) (lf 1080983765792981082) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 3375485) (lf 8191246163922941165590) (lf 3375485) (lf 3375485))) (node (node (lf 88521223348365) (lf 6641602571436743295004) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289221) (lf 8412724202890844700724) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856716849) (lf 8191029983444245594120) (lf 62129856716849) (lf 62129856716849)) (node (lf 981879282806915083) (lf 891800694129475616) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 1237127) (lf 1026937272333533268) (lf 7674755369545411149892) (lf 1237127)) (node (lf 95668787273862) (lf 8412490009113151242280) (lf 95668787273862) (lf 95668787273862)) (node (lf 14027448519) (lf 102261427077178) (lf 14027448519) (lf 14027448519)) (node (lf 3162411) (lf 6272586616372495335436) (lf 3162411) (lf 3162411))) (node (node (lf 3288473613) (lf 7822176175558769311768) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 810742494550982700) (lf 1433647) (lf 1433647)) (node (lf 69825498701915) (lf 8634031101774372962380) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440987) (lf 6272613642368306118676) (lf 3440987) (lf 3440987))) (node (node (lf 18143619768341) (lf 8043699234030272217112) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104749883086422042) (lf 981883680853508148) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1925227) (lf 666609718516678668) (lf 1925227) (lf 1925227)) (node (lf 756688309341978648) (lf 7674593216869081333786) (lf 756688309341978648) (lf 756688309341978648))) (node (node (lf 10805829787) (lf 810733701679185948) (lf 10805829787) (lf 10805829787)) (node (lf 113263053914246) (lf 954865381221548086) (lf 113263053914246) (lf 113263053914246)) (node (lf 1007667) (lf 738665112659066888) (lf 1007667) (lf 1007667)) (node (lf 981883684142137396) (lf 855774096133701668) (lf 981883684142137396) (lf 981883684142137396))))) (node (node (node (node (lf 548875) (lf 123154362794038) (lf 8191246172719034187814) (lf 548875)) (node (lf 88521223381137) (lf 1026906483658915868) (lf 88521223381137) (lf 88521223381137)) (node (lf 99740291233317385788735498) (lf 112155958018102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3318163) (lf 855758702970912776) (lf 3318163) (lf 3318163))) (node (node (lf 352267) (lf 1026943869671735392) (lf 1071978764487688286) (lf 352267)) (node (lf 57727649128457) (lf 1026913080728535080) (lf 57727649128457) (lf 57727649128457)) (node (lf 132506252353743) (lf 954875276826345544) (lf 132506252353743) (lf 132506252353743)) (node (lf 3440955) (lf 6272640659568023879692) (lf 3440955) (lf 3440955))) (node (node (lf 1812111379) (lf 8633850929201975492632) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 94566456148012) (lf 16040583343) (lf 16040583343)) (node (lf 193520556818464) (lf 8634103163766457532500) (lf 193520556818464) (lf 193520556818464)) (node (lf 3457383) (lf 7305604289999667413014) (lf 3457383) (lf 3457383))) (node (node (lf 85231410240267290920763402) (lf 8265123213309972791320) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251522628260181950494) (lf 1080962874132201524) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7584194605) (lf 936857581996605510) (lf 7584194605) (lf 7584194605)) (node (lf 810733698323546123) (lf 8781559990880253329434) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 1597579) (lf 981886979388424203) (lf 8781505956480817807402) (lf 1597579)) (node (lf 1351717) (lf 1008892084881113116) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 119852807929910) (lf 42336231399437) (lf 42336231399437)) (node (lf 3178773) (lf 5534689831825006821388) (lf 3178773) (lf 3178773))) (node (node (lf 7527046280383705464964) (lf 9060728934) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129205167038635) (lf 8855355982071061905448) (lf 129205167038635) (lf 129205167038635)) (node (lf 12544308434414017740820) (lf 119852807929928) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3342663) (lf 7453340366678639755276) (lf 3342663) (lf 3342663))) (node (node (lf 99516071190675) (lf 837753097467379736) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080961228892078224) (lf 918828890439909420) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 107598678076773038304034852) (lf 1053967664244621398) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3441009) (lf 7231979443291280621590) (lf 3441009) (lf 3441009))) (node (node (lf 1286173) (lf 83571340263448) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 981883680853770292) (lf 13624713411) (lf 13624713411)) (node (lf 110621361578709332299202606) (lf 5682263782215928414216) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 837761898996252712) (lf 8781442900588476366880) (lf 837761898996252712) (lf 837761898996252712)))) (node (node (node (lf 13221568645) (lf 9060532296) (lf 891817186803892286) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 1026906485403975708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695823) (lf 1080987063388209206) (lf 1695823) (lf 1695823)) (node (lf 3490077) (lf 5903633720499123699724) (lf 3490077) (lf 3490077))) (node (node (lf 1433739) (lf 702645110525100056) (lf 1433739) (lf 1433739)) (node (lf 11068532857727317475340) (lf 8412724196293774934056) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12765696389844703002698) (lf 125351171489864) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3375445) (lf 7010438369321756573716) (lf 3375445) (lf 3375445))) (node (node (lf 47832447000599) (lf 918817891968155672) (lf 47832447000599) (lf 47832447000599)) (node (lf 450613) (lf 8634103141776224976940) (lf 450613) (lf 450613)) (node (lf 57731273498665) (lf 1026943868799320160) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473789) (lf 936831192845123606) (lf 3473789) (lf 3473789))) (node (node (lf 720662262378037388) (lf 7822194192156302082076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 954875284410613892) (lf 1008905281033994292) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13577312605488510992432) (lf 7305604282303086018568) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 94567328956460) (lf 999887085186564128) (lf 94567328956460) (lf 94567328956460)))) (node (node (node (lf 40133852209157) (lf 123154362794070) (lf 999906876395864132) (lf 40133852209157)) (node (lf 2751782949) (lf 810740296735686696) (lf 2751782949) (lf 2751782949)) (node (lf 14966972619) (lf 918836584336949306) (lf 14966972619) (lf 14966972619)) (node (lf 3375405) (lf 7305604284502109274124) (lf 3375405) (lf 3375405))) (node (node (lf 3288604689) (lf 8412471985918548705304) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 8264952087519248678956) (lf 7449485359) (lf 7449485359)) (node (lf 69825364451415) (lf 112158642454604) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375457) (lf 7305631310497920057364) (lf 3375457) (lf 3375457))) (node (node (lf 1677910025) (lf 8855355973274968883224) (lf 1677910025) (lf 1677910025)) (node (lf 105015911211163) (lf 1053941275965177908) (lf 105015911211163) (lf 105015911211163)) (node (lf 109412288176133265261609034) (lf 720658412006014998) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 83566507786251) (lf 7674611231267590848538) (lf 83566507786251) (lf 83566507786251))) (node (node (lf 10671579287) (lf 85766739247132) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 1026922976333217846) (lf 44535120453701) (lf 44535120453701)) (node (lf 13651140117477859147826) (lf 7305658325498614562824) (lf 13651140117477859147826) (lf 13651140117477859147826)) (node (lf 1053941278180196404) (lf 999889284209819684) (lf 1053941278180196404) (lf 1053941278180196404))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353654517814) (lf 936839988938145830) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 85770363273244) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 129206375243971) (lf 112157031759926) (lf 129206375243971) (lf 129206375243971)) (node (lf 3227913) (lf 7674728314962298044424) (lf 3227913) (lf 3227913))) (node (node (lf 1400971) (lf 1053965465221333003) (lf 1400971) (lf 1400971)) (node (lf 97318121824393) (lf 8264979106917989695528) (lf 97318121824393) (lf 97318121824393)) (node (lf 1080987069898670284) (lf 1026932871938015304) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3277119) (lf 747674510937079820) (lf 3277119) (lf 3277119))) (node (node (lf 10403111059) (lf 6862999526919656341528) (lf 10403111059) (lf 10403111059)) (node (lf 7583703085) (lf 954857684640268332) (lf 7583703085) (lf 7583703085)) (node (lf 15101321377) (lf 1080980466318491732) (lf 15101321377) (lf 15101321377)) (node (lf 3359083) (lf 8191075027137100775446) (lf 3359083) (lf 3359083))) (node (node (lf 102814874558611) (lf 981868290106933272) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844126878) (lf 8412634130898297126964) (lf 105015844126878) (lf 105015844126878)) (node (lf 1957999) (lf 1071971068376105040) (lf 1957999) (lf 1957999)) (node (lf 85767678558219) (lf 7010501426313609642016) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 7158066364012550996100) (lf 102261426962443) (lf 8191210149419573297200) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 85770363387932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124497688531386380) (lf 128649974693942) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 3211543) (lf 6124985642184786214924) (lf 3211543) (lf 3211543))) (node (node (lf 253969) (lf 128651317035019) (lf 253969) (lf 253969)) (node (lf 8633859947400709554314) (lf 8412670153098246389800) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232641470535) (lf 128649974693960) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195211) (lf 8781505939988143390732) (lf 3195211) (lf 3195211))) (node (node (lf 99516071190661) (lf 83568655515672) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 8855392013067104190508) (lf 1482805) (lf 1482805)) (node (lf 15369535652) (lf 131949851967574) (lf 15369535652) (lf 15369535652)) (node (lf 3359091) (lf 8191210135125922136086) (lf 3359091) (lf 3359091))) (node (node (lf 18143888187405) (lf 756690502929416220) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505183301) (lf 1053941275965440052) (lf 55530505183301) (lf 55530505183301)) (node (lf 131957436268750) (lf 7674512142180183867400) (lf 131957436268750) (lf 131957436268750)) (node (lf 1008898681950502923) (lf 8191210140623480274976) (lf 1008898681950502923) (lf 1008898681950502923)))) (node (node (node (lf 11074183301) (lf 954875280248963148) (lf 8191291221909447508030) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 1053928083168247836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 1080989262411497526) (lf 7449747535) (lf 7449747535)) (node (lf 3244321) (lf 7010438364923710062604) (lf 3244321) (lf 3244321))) (node (node (lf 1695879) (lf 8633778871607937433624) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 1008898683964227624) (lf 11611234469) (lf 11611234469)) (node (lf 122610245001371) (lf 128649974825032) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490133) (lf 6125012668180596998164) (lf 3490133) (lf 3490133))) (node (node (lf 84023517546408279781031942) (lf 1008889885857742872) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 434201) (lf 1080958476085936172) (lf 434201) (lf 434201)) (node (lf 62129454227529) (lf 1080987064327864416) (lf 62129454227529) (lf 62129454227529)) (node (lf 3383707) (lf 7010483408616565243930) (lf 3383707) (lf 3383707))) (node (node (lf 4228128799) (lf 774704904660156444) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 1026919679543509044) (lf 1630279) (lf 1630279)) (node (lf 16175186128) (lf 7231844327605877866504) (lf 16175186128) (lf 16175186128)) (node (lf 98965375074356) (lf 747687705076613156) (lf 98965375074356) (lf 98965375074356)))) (node (node (node (lf 79791760605864921497911300) (lf 6845808651) (lf 8781560015069509140550) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 8264952085320225423400) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040845519) (lf 8412670162993851039802) (lf 16040845519) (lf 16040845519)) (node (lf 3522861) (lf 8781343810401557757964) (lf 3522861) (lf 3522861))) (node (node (lf 10805715085) (lf 756688308737998872) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 810742499382820908) (lf 4228243495) (lf 4228243495)) (node (lf 105785658228184424664121374) (lf 8855464088253328293964) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490145) (lf 7010510426915794632724) (lf 3490145) (lf 3490145))) (node (node (lf 2214797321) (lf 8412670144302153367576) (lf 2214797321) (lf 2214797321)) (node (lf 1532061) (lf 8043618184630142189620) (lf 1532061) (lf 1532061)) (node (lf 131407411765419) (lf 936833392740794394) (lf 131407411765419) (lf 131407411765419)) (node (lf 918817895927611416) (lf 8191147086930162090010) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 14966579351) (lf 1008892084880850972) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 102263037575222) (lf 44535120453641) (lf 44535120453641)) (node (lf 1040507) (lf 747672311913824264) (lf 1040507) (lf 1040507)) (node (lf 98964502642699) (lf 7010555472807673069606) (lf 98964502642699) (lf 98964502642699))))) (node (node (node (node (lf 1335429) (lf 128649974431755) (lf 7010555475006696325162) (lf 1335429)) (node (lf 2617548835) (lf 918820094346887196) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 116554004594742) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3178765) (lf 8191246156226359771144) (lf 3178765) (lf 3178765))) (node (node (lf 42334217805837) (lf 123153758814219) (lf 42334217805837) (lf 42334217805837)) (node (lf 92919873962120) (lf 954855485617012776) (lf 92919873962120) (lf 92919873962120)) (node (lf 1080987069898670224) (lf 116554004594760) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3522881) (lf 7674611223571009454092) (lf 3522881) (lf 3522881))) (node (node (lf 46731190542357) (lf 810731501582188568) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849705) (lf 1026915279751938092) (lf 132503030849705) (lf 132503030849705)) (node (lf 7181475939) (lf 1080980467258097748) (lf 7181475939) (lf 7181475939)) (node (lf 3162479) (lf 7010510428015306260502) (lf 3162479) (lf 3162479))) (node (node (lf 120407194820755) (lf 8855446045267516456984) (lf 120407194820755) (lf 120407194820755)) (node (lf 516129) (lf 954862082821095476) (lf 516129) (lf 516129)) (node (lf 69826572574799) (lf 5682227753418909384712) (lf 69826572574799) (lf 69826572574799)) (node (lf 85768752300043) (lf 747685506053357600) (lf 85768752300043) (lf 85768752300043)))) (node (node (node (lf 4630585349) (lf 102263037575179) (lf 7305793463174249873470) (lf 4630585349)) (node (lf 99517413531813) (lf 981870489130188828) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082829) (lf 1026940568519524406) (lf 114912724082829) (lf 114912724082829)) (node (lf 3162395) (lf 7231790286609372577804) (lf 3162395) (lf 3162395))) (node (node (lf 647199) (lf 6198808653873847435288) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 1008898681950879784) (lf 1417261) (lf 1417261)) (node (lf 1540278906820018198) (lf 1053962166686400584) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3375437) (lf 891789699013197836) (lf 3375437) (lf 3375437))) (node (node (lf 117110136283269) (lf 83569729257496) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148056213) (lf 8412697176895033917484) (lf 12148056213) (lf 12148056213)) (node (lf 61029942616103) (lf 1026940568653824090) (lf 61029942616103) (lf 61029942616103)) (node (lf 3252619) (lf 7453367393773962166294) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397517) (lf 8264898035527627112476) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747289283) (lf 8412697181293080428596) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407344681134) (lf 7231799291609604079624) (lf 131407344681134) (lf 131407344681134)) (node (lf 810742500255236140) (lf 7674728328156437577760) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 188423) (lf 112157031759883) (lf 1071961172301643838) (lf 188423)) (node (lf 96218610196643) (lf 7527046293573482151976) (lf 96218610196643) (lf 96218610196643)) (node (lf 6375989319) (lf 8456552502) (lf 6375989319) (lf 6375989319)) (node (lf 3227943) (lf 7674521151578461880332) (lf 3227943) (lf 3227943))) (node (node (lf 7600842271574581133446) (lf 6641584554839210524696) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 1080956277062680616) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698496154) (lf 128651317035080) (lf 14698496154) (lf 14698496154)) (node (lf 3424599) (lf 7305604288900155785236) (lf 3424599) (lf 3424599))) (node (node (lf 83573018345606) (lf 1080947480969412632) (lf 83573018345606) (lf 83573018345606)) (node (lf 34638576050203) (lf 98960878780468) (lf 34638576050203) (lf 34638576050203)) (node (lf 108807456308923179341512744) (lf 8855491123045232099428) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506559) (lf 720660609754202138) (lf 3506559) (lf 3506559))) (node (node (lf 6375596059) (lf 810733699665920028) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 8855491096656953032756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16174940336) (lf 720650714149552136) (lf 16174940336) (lf 16174940336)) (node (lf 98965106901044) (lf 792723701350400036) (lf 98965106901044) (lf 98965106901044)))) (node (node (node (lf 6198790635083801870468) (lf 1026940571136852058) (lf 999907975907491910) (lf 6198790635083801870468)) (node (lf 57727112241161) (lf 810740300359565352) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843418185) (lf 981886981804605498) (lf 62127843418185) (lf 62127843418185)) (node (lf 3309873) (lf 7010483400919983849484) (lf 3309873) (lf 3309873))) (node (node (lf 11879456905) (lf 774702703623634968) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 954857684640120876) (lf 11879702695) (lf 11879702695)) (node (lf 1008928926708908190) (lf 1080976069211586636) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391845) (lf 855765300040679444) (lf 3391845) (lf 3391845))) (node (node (lf 10268893321) (lf 954846692342661144) (lf 10268893321) (lf 10268893321)) (node (lf 102266662387868) (lf 918833285130944564) (lf 102266662387868) (lf 102266662387868)) (node (lf 15772237994) (lf 855775196517744678) (lf 15772237994) (lf 15772237994)) (node (lf 1008889885857349643) (lf 855768598575562778) (lf 1008889885857349643) (lf 1008889885857349643))) (node (node (lf 53328528793629) (lf 1080949679992520732) (lf 53328528793629) (lf 53328528793629)) (node (lf 57729259970569) (lf 119852807815222) (lf 57729259970569) (lf 57729259970569)) (node (lf 208915397509228) (lf 7674611221371986198536) (lf 208915397509228) (lf 208915397509228)) (node (lf 9060286518) (lf 7231979452087373643814) (lf 9060286518) (lf 9060286518)))))) (node (node (node (node (node (lf 548869) (lf 9060401206) (lf 8781505954281794551846) (lf 548869)) (node (lf 6509830169) (lf 85767678918684) (lf 6509830169) (lf 6509830169)) (node (lf 12101532530700077006856) (lf 131948912115766) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 14093884496544365527102) (lf 7453340364479616499720) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1138699) (lf 119855828156506) (lf 1071967769371410506) (lf 1138699)) (node (lf 57727112224777) (lf 92364748537896) (lf 57727112224777) (lf 57727112224777)) (node (lf 101553901350691461298454544) (lf 1026922978078392378) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3178809) (lf 720652913172807692) (lf 3178809) (lf 3178809))) (node (node (lf 7674638256168252833928) (lf 8264916047727113371672) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 94564845535276) (lf 16040452267) (lf 16040452267)) (node (lf 1843297) (lf 8412724220483030745172) (lf 1843297) (lf 1843297)) (node (lf 3359079) (lf 936830093333495828) (lf 3359079) (lf 3359079))) (node (node (lf 720660063086346376) (lf 1053925882802651160) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8523341855) (lf 1026919677798449204) (lf 8523341855) (lf 8523341855)) (node (lf 7315742765) (lf 96764875833392) (lf 7315742765) (lf 7315742765)) (node (lf 83571944439832) (lf 8191246166121964421146) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 1597575) (lf 9329164342) (lf 7674701312056231444522) (lf 1597575)) (node (lf 11476967587) (lf 8855392004271011168284) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 1053958868151468086) (lf 1679437) (lf 1679437)) (node (lf 3260687) (lf 8191291192222633558024) (lf 3260687) (lf 3260687))) (node (node (lf 112711552966797) (lf 128649974824971) (lf 112711552966797) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 1080956277062434856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 1053958868151468104) (lf 1744981) (lf 1744981)) (node (lf 3227975) (lf 792710507210866700) (lf 3227975) (lf 3227975))) (node (node (lf 83418980732527781374738436) (lf 8633886957998994522136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080961229026328744) (lf 918828888829296684) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 107598678076773038304280612) (lf 123152148201558) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342703) (lf 6494019608349008805910) (lf 3342703) (lf 3342703))) (node (node (lf 8043618172539944263818) (lf 1026904286380720152) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4765294659) (lf 8634031088580233429044) (lf 4765294659) (lf 4765294659)) (node (lf 69826438291503) (lf 7453115184498247565320) (lf 69826438291503) (lf 69826438291503)) (node (lf 92362600939531) (lf 7674638256163890004000) (lf 92362600939531) (lf 92362600939531)))) (node (node (node (lf 9463472261) (lf 119852807815179) (lf 8781532989073698357310) (lf 9463472261)) (node (lf 125906229502117) (lf 1026906483793362972) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362968260748) (lf 1026943867054456886) (lf 114362968260748) (lf 114362968260748)) (node (lf 3391773) (lf 666609717644263436) (lf 3391773) (lf 3391773))) (node (node (lf 1433745) (lf 702645109585575960) (lf 1433745) (lf 1433745)) (node (lf 11068262641749675245580) (lf 981877084589342760) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1794139) (lf 1053965465221333064) (lf 1794139) (lf 1794139)) (node (lf 3211601) (lf 1071933684510949388) (lf 3211601) (lf 3211601))) (node (node (lf 7822230220957683957892) (lf 8412553050711841521688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309015) (lf 8634085127377715462188) (lf 4228309015) (lf 4228309015)) (node (lf 13208364209916567142438) (lf 1026943867188707424) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 3391869) (lf 891795196571336726) (lf 3391869) (lf 3391869))) (node (node (lf 10805813397) (lf 774704901438930972) (lf 10805813397) (lf 10805813397)) (node (lf 125907840311429) (lf 1008905279423381556) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129722695761) (lf 675614717875765256) (lf 62129722695761) (lf 62129722695761)) (node (lf 981879286095626284) (lf 8781541979780278698016) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1368199) (lf 116555078336523) (lf 909834883848290372) (lf 1368199)) (node (lf 95668720124038) (lf 8855211866882985787432) (lf 95668720124038) (lf 95668720124038)) (node (lf 14966989007) (lf 1080966172667084858) (lf 14966989007) (lf 14966989007)) (node (lf 3195179) (lf 6493947545257412608012) (lf 3195179) (lf 3195179))) (node (node (lf 2214731785) (lf 756688306053644312) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 810742495758942252) (lf 3288719403) (lf 3288719403)) (node (lf 69825498701911) (lf 8855392030659290234956) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490139) (lf 6493974571253223391252) (lf 3490139) (lf 3490139))) (node (node (lf 1677910037) (lf 8265060162915189489688) (lf 1677910037) (lf 1677910037)) (node (lf 12819325099) (lf 1008905279020384308) (lf 12819325099) (lf 12819325099)) (node (lf 59930565173291) (lf 666609718919331852) (lf 59930565173291) (lf 59930565173291)) (node (lf 756688302966505483) (lf 8191102050933888303130) (lf 756688302966505483) (lf 756688302966505483))) (node (node (lf 10805829783) (lf 8633886960198017777692) (lf 10805829783) (lf 10805829783)) (node (lf 13356253318) (lf 102260353220662) (lf 13356253318) (lf 13356253318)) (node (lf 811091) (lf 6272640657369000624136) (lf 811091) (lf 811091)) (node (lf 98965107032116) (lf 8781505953182282924068) (lf 98965107032116) (lf 98965107032116))))) (node (node (node (node (lf 286739) (lf 123151745204235) (lf 891803992664358950) (lf 286739)) (node (lf 725166411895472272) (lf 85768752660508) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 120410416455883) (lf 981896874993221686) (lf 120410416455883) (lf 120410416455883)) (node (lf 3482023) (lf 8781505937789120135176) (lf 3482023) (lf 3482023))) (node (node (lf 614411) (lf 123154362843232) (lf 614411) (lf 614411)) (node (lf 7046766601) (lf 92365822279720) (lf 7046766601) (lf 7046766601)) (node (lf 132506252353741) (lf 112155958018120) (lf 132506252353741) (lf 132506252353741)) (node (lf 3473723) (lf 7010510422517748121612) (lf 3473723) (lf 3473723))) (node (node (lf 1812127763) (lf 8855211858086892765208) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 837764093523214380) (lf 1450033) (lf 1450033)) (node (lf 1585320401457250336) (lf 8855464092651374805076) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3228009) (lf 6125039690877872898070) (lf 3228009) (lf 3228009))) (node (node (lf 85232590831888008332066826) (lf 8412697165899917639704) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844126878) (lf 98964502806580) (lf 105015844126878) (lf 105015844126878)) (node (lf 7315693645) (lf 936859781019861066) (lf 7315693645) (lf 7315693645)) (node (lf 85765531074571) (lf 8191291202118238208026) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 1335443) (lf 981886982677020730) (lf 7674737340853250474026) (lf 1335443)) (node (lf 55528357437477) (lf 85768752775196) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928820162629) (lf 123151745466422) (lf 59928820162629) (lf 59928820162629)) (node (lf 3195157) (lf 5682263784414951669772) (lf 3195157) (lf 3195157))) (node (node (lf 7527046286980976582794) (lf 8456552459) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102816082649251) (lf 918826691416653864) (lf 102816082649251) (lf 102816082649251)) (node (lf 1531287650685190164) (lf 123151745466440) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3408201) (lf 7674701295563557027852) (lf 3408201) (lf 3408201))) (node (node (lf 117108525670547) (lf 83567715991576) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 8412670155297269645356) (lf 3691421747) (lf 3691421747)) (node (lf 1876164) (lf 125352782102614) (lf 1876164) (lf 1876164)) (node (lf 3457393) (lf 7305766419586253045782) (lf 3457393) (lf 3457393))) (node (node (lf 18143888236565) (lf 8855491081263790243864) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 1008905279020646452) (lf 13624729795) (lf 13624729795)) (node (lf 110621361574202983892762670) (lf 5903624711100845686792) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 92368037019688) (lf 7231979448788838760480) (lf 92368037019688) (lf 92368037019688)))) (node (node (node (lf 10000375941) (lf 6845693963) (lf 8781541996272953114686) (lf 10000375941)) (node (lf 1368103) (lf 1053928081826037788) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 123153758814262) (lf 5436465227) (lf 5436465227)) (node (lf 3522845) (lf 6051207673089068548108) (lf 3522845) (lf 3522845))) (node (node (lf 1695883) (lf 8043483061248158040088) (lf 1695883) (lf 1695883)) (node (lf 11068532859376786243596) (lf 1008898682353614888) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12765696389844703002650) (lf 1053967664244621384) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3391829) (lf 7305586274501646270484) (lf 3391829) (lf 3391829))) (node (node (lf 47832447049751) (lf 954846689523990552) (lf 47832447049751) (lf 47832447049751)) (node (lf 450601) (lf 8855464070661142249516) (lf 450601) (lf 450601)) (node (lf 62129454243913) (lf 1053965465221382240) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506557) (lf 1071939182069088278) (lf 3506557) (lf 3506557))) (node (node (lf 1302559) (lf 774704903586414620) (lf 1302559) (lf 1302559)) (node (lf 1026932878448541828) (lf 1026919677932896308) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13577312605488510795824) (lf 7674539163777948139528) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 94566456066059) (lf 1071944679627227168) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 40134926016521) (lf 123151745466379) (lf 1071964470836527172) (lf 40134926016521)) (node (lf 22542605918217) (lf 7527082322370501181480) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 8412634134196832010298) (lf 16040714443) (lf 16040714443)) (node (lf 3391789) (lf 7674539165976971395084) (lf 3391789) (lf 3391789))) (node (node (lf 5436088337) (lf 756688307127386136) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 8412526040109193527340) (lf 3154468903) (lf 3154468903)) (node (lf 69825364418639) (lf 8634085144969901506636) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408225) (lf 7674566191972782178324) (lf 3408225) (lf 3408225))) (node (node (lf 18143619751945) (lf 918817895323631640) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155389082) (lf 1080962874132054068) (lf 104466155389082) (lf 104466155389082)) (node (lf 109412288176133265261609002) (lf 855766400424722454) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 83572212285464) (lf 8191120065332397817882) (lf 83572212285464) (lf 83572212285464))) (node (node (lf 12819095707) (lf 954848888547098652) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 102261426962486) (lf 57729259987013) (lf 57729259987013)) (node (lf 958565) (lf 7453232278088559411208) (lf 958565) (lf 958565)) (node (lf 1080962874132037643) (lf 7010528451209908797478) (lf 1080962874132037643) (lf 1080962874132037643))))) (node (node (node (node (lf 1106053) (lf 9060532278) (lf 8781587019075087368230) (lf 1106053)) (node (lf 1008894837821472912) (lf 8412634117704157593628) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 129207314784459) (lf 1053954470104891446) (lf 129207314784459) (lf 129207314784459)) (node (lf 3260681) (lf 8191237149027105013768) (lf 3260681) (lf 3260681))) (node (node (lf 1663115) (lf 1080987063388209163) (lf 1663115) (lf 1663115)) (node (lf 97318121808009) (lf 8412553059507934543912) (lf 97318121808009) (lf 97318121808009)) (node (lf 1008921229322190992) (lf 112157031759944) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3309887) (lf 8781397853597086302220) (lf 3309887) (lf 3309887))) (node (node (lf 84672462880915) (lf 810731500642664472) (lf 84672462880915) (lf 84672462880915)) (node (lf 7583703081) (lf 94563771940908) (lf 7583703081) (lf 7583703081)) (node (lf 15101206689) (lf 116556689096788) (lf 15101206689) (lf 15101206689)) (node (lf 3391851) (lf 720658410730946582) (lf 3391851) (lf 3391851))) (node (node (lf 120407060603027) (lf 8412724187497681911832) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819218590) (lf 918833286875807796) (lf 12819218590) (lf 12819218590)) (node (lf 62129856929895) (lf 1071978764957499486) (lf 62129856929895) (lf 62129856929895)) (node (lf 1008892084880637963) (lf 7305649331493499338784) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 872488965) (lf 102263910350906) (lf 855780693203468336) (lf 872488965)) (node (lf 99517145063587) (lf 8265123215508996046876) (lf 99517145063587) (lf 99517145063587)) (node (lf 12249124496039062568972) (lf 131948912230454) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 3227927) (lf 6272559594774731063308) (lf 3227927) (lf 3227927))) (node (node (lf 385041) (lf 128652189614186) (lf 385041) (lf 385041)) (node (lf 8633913991695816810634) (lf 954855486825070632) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 52232641372183) (lf 8456421448) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244363) (lf 882782499758440460) (lf 3244363) (lf 3244363))) (node (node (lf 117108257235077) (lf 981868287690719256) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187605) (lf 954857687458938924) (lf 3557187605) (lf 3557187605)) (node (lf 15369535652) (lf 8412724223781565628506) (lf 15369535652) (lf 15369535652)) (node (lf 3391859) (lf 855766399552307222) (lf 3391859) (lf 3391859))) (node (node (lf 1279039888305635348) (lf 756690504137375772) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042054213) (lf 1080962874132316212) (lf 55531042054213) (lf 55531042054213)) (node (lf 131957436268718) (lf 5903633718300100444168) (lf 131957436268718) (lf 131957436268718)) (node (lf 1080956278874701864) (lf 855771897110446112) (lf 1080956278874701864) (lf 1080956278874701864)))) (node (node (node (lf 13221666949) (lf 112159246434380) (lf 936853183077679166) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 1080949680932519964) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 125352782102582) (lf 5302214727) (lf 5302214727)) (node (lf 3195173) (lf 7231799293808627335180) (lf 3195173) (lf 3195173))) (node (node (lf 1433759) (lf 8855139800492854706200) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 1026913080863129640) (lf 95119232770189) (lf 95119232770189)) (node (lf 14899962058) (lf 131948912361544) (lf 14899962058) (lf 14899962058)) (node (lf 3539285) (lf 6272586620770541846548) (lf 3539285) (lf 3539285))) (node (node (lf 87421443301523) (lf 1026904284635660312) (lf 87421443301523) (lf 87421443301523)) (node (lf 335897) (lf 8855491092258906521644) (lf 335897) (lf 335897)) (node (lf 57731139051561) (lf 1053967664244637796) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408255) (lf 7231844337501482516506) (lf 3408255) (lf 3408255))) (node (node (lf 6375612447) (lf 8633850931400998748188) (lf 6375612447) (lf 6375612447)) (node (lf 56630687899719) (lf 1053941275965571124) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175186096) (lf 7305631303900850290696) (lf 16175186096) (lf 16175186096)) (node (lf 837768490630152203) (lf 7010528450110397169700) (lf 837768490630152203) (lf 837768490630152203)))) (node (node (node (lf 79791760605869319544422404) (lf 131948912230411) (lf 8191291226307494019142) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 8412526037910170271784) (lf 57727649128487) (lf 57727649128487)) (node (lf 1712209) (lf 8855392020763685584954) (lf 1712209) (lf 1712209)) (node (lf 3178801) (lf 6125039685380314759180) (lf 3178801) (lf 3178801))) (node (node (lf 11879456909) (lf 6641602569237720039448) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 837764092583657516) (lf 7449468967) (lf 7449468967)) (node (lf 123710025195727) (lf 1026932873683042380) (lf 123710025195727) (lf 123710025195727)) (node (lf 3514795) (lf 7231979442191768993812) (lf 3514795) (lf 3514795))) (node (node (lf 10268893333) (lf 954846690732048408) (lf 10268893333) (lf 10268893333)) (node (lf 1482925) (lf 8264979113515059462196) (lf 1482925) (lf 1482925)) (node (lf 15973834954) (lf 855771897982861344) (lf 15973834954) (lf 15973834954)) (node (lf 83571944112152) (lf 7305766421785276301338) (lf 83571944112152) (lf 83571944112152))) (node (node (lf 14966841503) (lf 1026906483658768412) (lf 14966841503) (lf 14966841503)) (node (lf 57729259986953) (lf 112155286896694) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007723) (lf 8781397851398063046664) (lf 1007723) (lf 1007723)) (node (lf 98965375664180) (lf 7305703377987562766374) (lf 98965375664180) (lf 98965375664180))))) (node (node (node (node (lf 1597573) (lf 128652189450294) (lf 792726999885283370) (lf 1597573)) (node (lf 2885984291) (lf 8265096193911231774748) (lf 2885984291) (lf 2885984291)) (node (lf 8634004080183119200394) (lf 981901273039798326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3244301) (lf 891787499989942280) (lf 3244301) (lf 3244301))) (node (node (lf 80999653353768227677749252) (lf 125351171489803) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768366002312) (lf 92364748685352) (lf 96768366002312) (lf 96768366002312)) (node (lf 1080987069898653840) (lf 981901273039798344) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3547567) (lf 8191120057635816423436) (lf 3547567) (lf 3547567))) (node (node (lf 46732801155093) (lf 8043591147639215128600) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833321) (lf 94564845682732) (lf 132503030833321) (lf 132503030833321)) (node (lf 7181492323) (lf 1026940568519524438) (lf 7181492323) (lf 7181492323)) (node (lf 3244399) (lf 7305658333195195957270) (lf 3244399) (lf 3244399))) (node (node (lf 120409073901723) (lf 1008889887871205400) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228259873) (lf 8043735278220454035508) (lf 4228259873) (lf 4228259873)) (node (lf 69826572574767) (lf 5903588682303826657288) (lf 69826572574767) (lf 69826572574767)) (node (lf 85771235934236) (lf 8781397864592202580000) (lf 85771235934236) (lf 85771235934236)))) (node (node (node (lf 1409392645) (lf 102263910547514) (lf 7453367415764194721854) (lf 1409392645)) (node (lf 125905692598437) (lf 8412724189696705167388) (lf 125905692598437) (lf 125905692598437)) (node (lf 112713566560397) (lf 119853613269046) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195163) (lf 7305577262904345001996) (lf 3195163) (lf 3195163))) (node (node (lf 81605370723245044590002182) (lf 6346382606463792283672) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 1026913080728797224) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843413) (lf 1080983764853276744) (lf 1843413) (lf 1843413)) (node (lf 3391821) (lf 8781541968785162420236) (lf 3391821) (lf 3391821))) (node (node (lf 6641530511650192507012) (lf 1053925882802389016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148048020) (lf 981879283612598316) (lf 12148048020) (lf 12148048020)) (node (lf 57731273252903) (lf 1026940570264436826) (lf 57731273252903) (lf 57731273252903)) (node (lf 3449251) (lf 7674728322658879438870) (lf 3449251) (lf 3449251))) (node (node (lf 10805813403) (lf 8633832917002489233436) (lf 10805813403) (lf 10805813403)) (node (lf 125907840311491) (lf 8634058110177997701172) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974385) (lf 7305586267904576503816) (lf 1974385) (lf 1974385)) (node (lf 94561624227851) (lf 882793494874718240) (lf 94561624227851) (lf 94561624227851)))) (node (node (node (lf 319495) (lf 112159515000908) (lf 7674737355146901635140) (lf 319495)) (node (lf 783718705347707014) (lf 774711500656181288) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7449731143) (lf 128651317035062) (lf 7449731143) (lf 7449731143)) (node (lf 3260711) (lf 8781325796003048243212) (lf 3260711) (lf 3260711))) (node (node (lf 1187857) (lf 756688303906160664) (lf 1187857) (lf 1187857)) (node (lf 11879686285) (lf 92367433285672) (lf 11879686285) (lf 11879686285)) (node (lf 122060489179290) (lf 131949851967560) (lf 122060489179290) (lf 122060489179290)) (node (lf 3490135) (lf 7674539170375017906196) (lf 3490135) (lf 3490135))) (node (node (lf 86871620378758) (lf 83571340017688) (lf 86871620378758) (lf 86871620378758)) (node (lf 11585104751532957909034) (lf 918833285130797108) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13282128667113555558440) (lf 1053967665586847844) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539327) (lf 6494001596149522546714) (lf 3539327) (lf 3539327))) (node (node (lf 4228112407) (lf 7527082315773431414812) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 1053941277307781172) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 958547) (lf 6125057697579801018376) (lf 958547) (lf 958547)) (node (lf 98961818288139) (lf 7231979450987862016036) (lf 98961818288139) (lf 98961818288139)))) (node (node (node (lf 684626317392527492) (lf 119853613269003) (lf 8781650087062056714310) (lf 684626317392527492)) (node (lf 26940786647049) (lf 837761893560401960) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192781) (lf 8412724206189379584058) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326257) (lf 7231844329804901122060) (lf 3326257) (lf 3326257))) (node (node (lf 14026940553) (lf 7527046284777389129752) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 94563771793452) (lf 12819243183) (lf 12819243183)) (node (lf 123160269373598) (lf 981901273039814740) (lf 123160269373598) (lf 123160269373598)) (node (lf 3424613) (lf 8781505944386189901844) (lf 3424613) (lf 3424613))) (node (node (lf 88520954912905) (lf 981868287690981400) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 954862082686779444) (lf 1564735) (lf 1564735)) (node (lf 130857655943338) (lf 855775196920397862) (lf 130857655943338) (lf 130857655943338)) (node (lf 1008889888743620632) (lf 8781505947684724785178) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 2214830105) (lf 85770363125788) (lf 2214830105) (lf 2214830105)) (node (lf 57729796874249) (lf 123151745351734) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438225983) (lf 7305703361494888349704) (lf 69826438225983) (lf 69826438225983)) (node (lf 9328721974) (lf 7305766428382346068006) (lf 9328721974) (lf 9328721974)))))))
set_option maxRecDepth 524288 in
private def p27327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xade04a82b6a13f025484f42b9812a0ae20afc06502bd05860328160810b018c04240ab812202aa054c091015102be04880ae82bb01940ae415b80ca056a0d2c0930349068e04981a28353024c0d443e780d20f9a1f4c06907d10f8e1d783e2a34b013485e509580ce42528d1c04701e601fa8d0c30d229119c63988670a27b03a489e417981ea024417080a882b301940f3817902b1190e04681db06ba190c0c6515783b6017c1a5915687cb008c01883e4a2d7145c24e466b84ea45aa321c2ab0cd6190a34bc6eb0d2d45ae074916aa33f0764330c3490cc13c861a283471e411aee34c86baa1ab012c86a463d8e8218f28cec10b02ca05428cdc09303e2463a8ccc03100360f42040c063010142e602590b8a32f079c06e46678cce0aaa850c095214142ae02690aaa32b0c1c2de44cb8996428a8c9c0fb00fd189e2a7849e817f189c05f5191820a119406e518f820a27ae23380dc8c430e144f5425f80b602fc02d86210e82184412f8070a31b1714242425f84d2097a8c5c6a30c2145c61d49170a247448c05f510785de441a8c4c105230d1ad63a186b4a30f025417d80dc8843025c210518580b602fc31087410c2201d4002916c86430c8406e5125817e44940a94425812e10928c1c06705fa03728c0c507090d45fe1a58660a2fb165c66e5177a2ee1092051c037014545ee30a8668a2f3113c02d83a907ea0f72312c625017d45de01380dc8c4b189430a80748c5718ac05f51758bfe0e328b9c05b02d2054a8b8c56b081945be31080bea2db442c12a516b82da198239bc7490e6e17b253fc38314fd45a602d826f007601c2894c05b007a0ff403951158a12121a330c05b22521bac3308253001e001488a512980b6186431d9128a247448c12c46958e461a528b3c6370c81459618085bca2c7036c24e516180ca07d40ad46ad8d321ab28afc2270495188e31180bea2bb0c042ea462f8072016c07381af00e618bc092515b818a0c928acc6150c3d455e0878150a2ab129427184ce854f023415351538eae1a2e3a4868a8cd71c8c335515183de0c241ca5137812203dc16e9136a29f0bf412f46e38e921b8a314c629017d453636f86f70eb91b3e3a486ce8c0b139c302439983de0e628a5c33307120d820e2c0f5038918be31787430c25452623480dca28f11d428051178092020a32cc0f30cb1199e05f91170ccd19963a08664a28b088c2a0825a8cbb1cf432e46158e7a185289ec05f04ea44f28a1c05d017e44940aa46898eaa1a228a0c1030a2e085a89fc0d9073119e63338679063144f601c8070a20b441418c50a38bda17f48518734a27718143a9c5fd21461d4a89cd09b0df544de02880a8a2671d0c3335123a2461972880c05f226519660488047015118364ea89e50462291a304c6590cc2182430686110d56440289ac625017d440688080748d4f1cf4353513384460952898c3a9096e0f82897c05d006e0384896c16d220505fe024817ea257043c890512980e2000c0a846798e8619e2893c09708c60372890d121017d18de39e8636a24b18dc891c73d0c49448631390cf02a119f6306867ca203001c1ee4af18b422bc20e2c091038a4402319c7410c65447e02e803b01ce05a4881c071017e440c308511d8e46190a88dc1d902a101fe031807ea2331d0432c407d80c601f231fc7430c7d1a8e3a086a2a22f1d0c31146518ca208220d3c093034d18e631c87230cbd44560a88071222718cc3a08610a2231d0c3175109812a4422862c0972189443e3068660a21b1d5c38bc7490e2d442e33080bf0c1a18a2884c305056d06ae04981aaa20f088c12941ab822a06aa882c0bf0cee440e3a08620a203013c054408380c6020a397c5cd0c1f183c39750ff803e00cc12550ad809a42b21c9c09303550e461c980d7072143f6100850ca1f7062c0db50f98206085287bc3d7097143d606d8502a1e714342f884a10de21b4425550c78bea1812340c5fd218e1a0283dc59b07ae41ea39cc7390bd943c632486d18e7e1b42370c6e10eaa1912877c6e70dee1a42876c6cd21d71d5437050e982020c92873c4b921cb1b3436cc7550db1438e39f8680a1c3053425d50df860a0aca86ec3030569436e20b8442893f17d430085cb0ea61d543944495892a032424f50d98be2128425450d7803600c41e642d5844e0b5415950d580c603f414b807ca1670ebc85950d3863219643a086768423032406c821087d701a41f5417f80c603ec0bf807ea1a31aa4867c7230c71433606780d50069432e2f7852d219317f437f90c78e7e1d2a1f1c06908d60f8a862c46d0849086603181030431430e2ea85dd0602430623a80dca17f07ac27e50bd81f6018c10cc18500fd084e10c80c5042542ee06b8214a173018c07e8297010142de08083288d8b1a8c3a086c4a16b0c042dd50b3812e11ac20e50a9812e0eb485450b188ca13fe03483ab07c913ee27f80d909f542be232849ca15b018c07f8080a157018c07f807ea15310ec231841ca14f11941f14249849208ec01a50a58bfa1b84851c7550e89428618382b6a13f08a415946fd8e921bf2164c2c9213b17f433887310e99426e3aa8752a133163418a85d0a12f17ec199838106bd416e82d904b0a82400a84ac2290606099a849c5f909c61294266508f88f6423a848c3150b1a0b22847c3d70801) (q (ReplayFast.packedGroup 6 0x1e7636887588293044c0d141438292006c0a14785906a219c3e5879d0116022440c889109861e1443a811d094206ec87884aa90331f2c3ce9001115e192432786d10dba1be443a84e70942436440c850a906b1f2c3ce88af0116022425f84c1112221d43c284e7040243f40dc87e98c8e1bba3e5c7cb0fd221fa40cc4b907da213a3f4c8af0116023c3f48891098612fc3c2887510ce128427691fb0dca1b7425d814d10311fa6457808b011e139426886e50dc61b4436e86ef0a1a142c10387850982219c4278875094643641f684b88f97022c044808d06f60de41ba87cb0fd220d419883650d1e19c442e82cd045a08c4298889e90bb161c2c88593114e227c42e84170a6215f4909922f860e0b521e9c5ef0e750f2e1e5801f07a548b639d860f0ba148ae07c80aca4530eb41e652278d9e1bf429292258bce12a2911c38306c548861e184b28ae71cec38d8572a43f08e401a521d8e2a19b290dc41709b948661e18534a42f12ac90ac6d50e951a36368868ca427161c2bb88a6a423105c26b520f8d9e139c377850a8333066426c44d189ca1342906c64f0375482e25186e50da212aa363c5eb06c90c8635086c686370c6c19042cb862a0b2a904c6710d1d481e09181baa40b1d14198868906c9480e1988364a403089c15a51ff811e022423f8434a003022c0448f31840a06e2790cf311e420d2480051fd8a3a15ca8fdc4a309a547e6182836d073147de02f86ab0d4e443c89a800b04a947d600d824a871b0d741c651f3884210941d6844aa3e30ea41fb91ef87ba462e8c5807493d707ac08189eaa1a3017425b873d21a2055230ec6330c3947b601e80e9051a0ff403a51eb807a0fc41ee91e9a31601ca798cf211e61056608a8158a3cf07b408a81a2a3cb170429d85aaa3c70d1c0a8514b81d209d417782232295069e26b81a685530afc10f82a88ccf0234178835d0ccd455e1a591570c72094a8f0c279220d477e23983eaa3bb11c41f546818d020cea8edc06503e603728ecc34902a1475e00d807ca3ab006404051d386f60c928e8c01900fd473e1808324a39b0d14883519780ca465a31ec0db092d06361ae82f10c7a19940c6800f055506361ae81db0319472e17f81f7231d43060fb90c0a39303f403f51c78b6203728e2c11102c146860f980652341470e0258080a383006c03f51bfa35e0d7a8dec25500260f728ddc475234d46e6174853d0b8616aa860c30d218146de23883e8824b027c092861f8c62187a8dac349223618e412c41cb809e072a8d9c349223546c62328496a35f1a243a251ad80660f3a8d5c6f70c5618443568075000e0f6a869c2e90a7a170c8698254a35312dc0aa46518dee19428d3c30d0b75459e0a99167031d452e16080372295072e0e580a8a33b185403a519388e613fa8c8c30d0cf311cc06e42a985ce19e4154517b839202a28b9c30d072d45c61a491070c72446a079c0f3010145be1ad838ea2db03e422080aca2970aa48bd8070a28b012c8c9513b80e2444c88d51318ea61802897c74b22471bd4285511f8206125a88ac04b00fd05e602881c902f1097e033825e8eab017c8b6475180be448a3a7c5f522751d36024807e8c130184304474983a6447a3a3c089225d190e17886428e87114c88a4741811e45c239fc06122891cf622c91308c5f0434317473983a64672398c06923211c9e0e991728147022405147258bf6452a03ac05b00e901c602d807080ef016c03b407380b601ca03cc05b00f115c62fb85708ae717dc2b9456f8bee15ba2b6c5f70ad913462fc84d0899b17e426645298bde14a2295c5ef0a550636045818c84a7017c12942a9811a0aa20c7c08b031d0646045819087bb01841ee409f8112027a1edc06107b50f8603083e087bf01841ef425780be095a12dc05f04b5095602f825484b3017c12c415580ba05520a9c05d02a5054602e815081430224050433b8be60cea257c5f1095d12b62f884ac895717c425542ab811a0aaa206c08f081918062fa860086bf17ec1af44d38bf2134a267c5f9099d0d962fd836486c717ec1b143618bf60d82254c5f10951180e2fa86028c0f17d4303452d8bde14b2292c5ef0a49149e2f785268e471cfc39c470b8e7e1c2a36ec73f0db91bfe39f86fe8e3b1d243a346bf8e921afa337c7490cdd191e3a486468e1f1cf438746318e7a18c237bc74122dd1a7e3a0871c8d3b1a7c34e46938d3e1a4a342c69f0d0919d634f86748c9f1a7c32746f58dee1bd2373c6f70dcd1b7e37b86de8dab1bdc36a46c38dee1b0a359c6f70d65193637b864c8e371cc438d470d8e621c32360c7310d811ac639886b08e031cc4380460b8eaa182a38ac7550e291c1e3aa87068d331a6439347138d321c4a365c6990d951bae37587248e231bac38846e98e461ba200ac74300291a863a186a08caf1d0c32b45fd8ea217f23a5c74f0bf91d1e3a385fc8e8b1d142fe473b8e9a17f239ac74b0bf917b639d85ec8c171cd42f640158c160052883c05f220d446e087805d2235453e033914ea2ab17e48aa46058bea181286ec09521b9437e04a90de85ab025416a50a780d2429a857c0ff215d107604b841c8163024405840ad812202b220fc097083d108e04b842284cf019c133426380ce098a130c06704c1099603382648577025415d42b3812a0aca15ac0950569) (ReplayFast.packedGroup 6 0x27e070809f00e14bfe07d8084a5fb05d40738070a5f701141fc852307754be623684d50a014bde20a8576a3a704048e9820ea5eb00e40748070a5e707cc1cb45b7844a099a2dac5b501b616da978c05301514bbe026807ea5db007c1f552eb8b1e1492954c54125514b6603292d907e20fd479f52e9894612a2973c6cf0dde1442135c21d04d54b9632d8254911f0f5c4475213a4261442971c36705a94b860f0905f896e054a320c64107f60ff483c4641a0be0ffc83140e383be45fa050c1b50141005604682230029028607180a08c63049c3188640a5bf034401181bf06d2068a30fc03f01c6187a96ecdd51bb20fb46eb52db80d2018c96d8e111c360fe470f52dba59238641f68e28a5b301940318dbd25af0fb46e152c987e64b2296ac6cf09594b4e0df820ea5a30a9484b52cf8b36150a966c59b25970e1430141a586ea0692957c0e904ea0ba437b902d0c22000c0385169a2b245a2880c2230ea936a6177910090cb0dec194426b84d64aba42ace23085a36a2420c84110aa0ed443252c987de385235ac6b50cb5491e28d8524a2ff0bd48bf4f5983a638b26e4c0372205187e0da861e9b5f36bc7ac81b31d0136be0da81af1cd936b620b85769b3f07649234d9d9b3a36bc6cd81b11b5936766ce8d9f036637226cec1b5035e367230fc0a10c3e049a872c4a121ca43da8f7c013000a47ba3bdc77b01aa034c068806700ca0e5c42887fd070a140c93c52bf83f6061a3bdc77b257e4b0a963c4a121ed4b160b38dbea56f019403192b6a11b0194765908ca58701a403192c120fa0ffc70e52c187ea0fcc71551eb874e47aa95fc0d501a2140a3bdc0d501a2140c3bd52b79d964adc0b88dab82d636aa95bc0651d96018c6dbcdb702ce36ba95ac023002e05041bc81449d9705d40b9816d1d95055612d863902a91dee3bd816300ca4adc846816d02ea3c52846c06500c637140b58ddaa0371e1c80c900d0a76406a3c3c78720fa14f483f47878a7e1504846477b8ef613043c392b5102d1e1e06880d50a06034c03380650f0e0e5c93c92c125860f5c95f52c3870a2142960c38511594afe06880d50a06019c43c886d10e6142c376909b0c02150429d90188f0f01a403380651e8a0d24806477b8ed61dec3c38385257b431c95dd1230eb94ae625d90e5a1ca12a295bc0d10186085a3bbc7830ee60f5c3bb52b58ffa203440388032567128487b850b0db21bb22afc6ab0e22157a958c6170d520fd41ed800700e54abe17487548cc305b433046098c120952956c2bb06e60ad2955c21d25530bdc12a519da33a1b22953c04d0105433686683eaa54b032406385bca5470eb420e52a186ea02a294fc4c9032145d60f182f922e94a760ef810b02ce478a859c4d521654a6e177825aa2cf076408781af02ca459a94cc3c900aa14d294bc1c102914a5639d871b0ad94a4e8f98446a5230edc947c51d0a491b9e2c084e50dce179c2b6910d0c011b9e27286e72511489e2c48555076e489a917c57d245e15da946c41708914a2e2a5851b0b1e149421986c30e0548a6298852f00b248a221cc73b0d8210e2944c4e509994a1e37d87150ad94a1602980b08e5b1bfc3965283812e02542be5281823a219a93fc51f214549f62f88333071246fa93dc47d0b95397604b809309b5395e93d8e5d0852395a93dc42b085a3cfa93ccf350692400a93bc47f225d49d6909850ca4e7426c301520d871221fa73ec6d5095117b625586d50bd939e62ca86029c9739e473e835d1c953f6e11f82e29dcb3acc1618fe49daf48342fe4e4b8122024c7258e7c9d470b0c15f8ea29d133a241608fda9cf3025476b8e79036206cc7724e799dae024404a8e37035e39e2938c09701261372936c14d023a12ec87284aa9d931a1436b4e4ba4da0d2c7648f09036a392a937c03700e149b604880931ea23b540da8e62a4d71cec30785ca86cb161c15283650ade49a638d868e8e5f1cbc39d52678e761c042924ed7812202540498e651ea606d476b526587020e0c41351f188ae47c2931c73b0c1e173a92dc7bd0b0e1fb28dfc5fb237d39f604880931cd339a492d8ee9036639f2734ce691ea9498624e8446a4bf0d343ec525d836a06bc7374ed9a42a12a2734ced9036a39a292dc1af036238ea92cc0290196058292bc4e5105d4956181822904c1494e17e822505220982928c0530159493e2fa85870b42493638e87570c0546fe2c382a5237d02ae915837b0155492e28180c50935492628a8502a48f043c8165245811e116437b524385ea078c89a524183de0db40d1523f820207a406e523d820207ac06e523988e60fa27fdc2fb05a2089c1594e01a472380413c8ffaa47703ec025807ca4730a2c13982891be948de2c4887490b314742954841a46e21041db8858a46f0ee41d9884aa46b10ac2148e3ca3d347a41ed5233820603d47214f499e8e3d2429e8f1ea31711441fa918b07bd0aa62b582a8a46301540a2409fa2b2027a909c6f50e95449604a830501b943c6085810f1c5d40b602e9124915f0b0411182a6914f117c29d83dc913f036c0648261003a0202448c1ed022a0582373c6e70eba1664300432d81ee02b2193c32d018e0c9a43fc2a50b3240b243ac51b0a4d219e25084aa90bb1c1c37d47cb89421f2a427c4e70c0a20d628688198dea1d723e5c6050956))) (q (q (ReplayFast.packedGroup 6 0x10d69e583730d0210d45998ce5013a346c5d384091a1a164c2fa85f30e961b0c21b83b5194d10d69e5868106e610d2058c051016110d62048a170be61b042f98409278a17dc39d871b27722cc43a586c30bfa19d46858231252a1654671809d086a1a0c1674a179756277e5d185ef252a16845d246c18bee4f143a586c30bfa19d46748b371a2202741189295086a0b3c2ca868388ee0c3c2ec468186ea0dcc34086c10d06286c52a89d713be4f2c52449df8bea164c11883b90be2272e3a587350daa1bfc912852a8d074f2c1b983750d02272c2fb85f1142e1cec38d840913be1a0c52693b9148d277e2fb8a170e761c6c2048a1d277228624e5ca170be210244e589d3260a2e5a360c5f108124cd44ef89e913ce1614342cb2713c91a0e1dc85850be21d2c39a85730d861bfc21b82c326191a069e583730d0a2e549e381230be210245cc8681013a1a0c6af85f50e961b0c9d984368d0717c411883b90d0610dc19d86c10bca1cea340d3c70d0233ca5ccd3c70be22ca45a68b59077217d490a4b958be2102499a8b9915e6164c04e874b0d8610dc1d98b8a8d0b4f2c3424b278e761c6c9dc4685972a0dcc59385f7278a048c342809d1dae2cb60c484d88d0b17c42fb93c50e761c6c3a586d50bfa1a142048b2d277233c49e6c23127930cec2f584aa965b17dc9e285fd0d0a4f2467b4b278be217dc9e2873b0e3610245938b2d16a24ee45a54b2d8be24f32593c5f7278a1cec38d8409165a4ee459353c58b064f129e6c3b9172d2e565ca93cba7224ef69e1841ea773147c2d0856c972f17dc3a592950d8616549dc4b9586e64ef42fb8409172a4ef42fb85f10e964a543618595172e0ee49dcd3b908652e5e5cb8b9a99f704141924b958be210245ca8aef013a1d2c361843707662e1a60bc37513c11a065948cfb182e08c42fa832f0d014f265968c1b04620cbc19d53c7a78e16442c78b28a78f2d342c98cf2a78b161c2c28b24a787118c23785d4a78317c45798bd11732164c1dc809d0e961b0c21b531d95e62e642c9809d26394efe1e685348e0b1c0c38286850daa4eee9dd833aa77b16142c18b94a77717ac25653b988ee175250bc5850b06285a5cbcb95172e4ede2d09294a76b068426c53b38766333a9d8c463083d1a0e34186850daa17f42f184aca75f0c7c2ee50f389ce43ca90ad215095d4eb61dc90d8a7174e2c5ef53ab89ce49d29d4c46f0b794e9e2fb851d0b06149e8648526a52b17dc28e858325291b8637091faa74b118c24e4997840a07fc4cb53a3884a118c225532b812e00d409f932aa74303641cb539f840a23529cec4e71a3d4e6e00f83ad273312cc2608113027d4e5e01780310576036c212538f81ae03649c74399860a0e629cac027272947f62c191fc8417082c06e539581aa10929c9c6d50e054e461d6852ea71f0aec0198424a71b0ec4297538b870a2db2876d09321da219a9c4c10309394e1e1db8cdca70b146c2a4858924cd482e9059288a70708fc29b53818902484a9bfd0a525114df62cd8600997b4a2465e5377a6ee34629bdc26705394de6082832a85a30a7c168829ca6ef166c689537586a60d34548537386a60d345495371870a2d7266bc5990b42335a9b7c2f50cc134562cc85a11a2933fe27284e719fd4db6091811f11b14a262519288a6d712a425c83ed0a15349e2768d26a6d301641e85367869a308a9b2c34d188d309e1a68c26a6c713b493c51f3891e47ca370c6e1240d4d862cb8d16a6bf0f5c2a1535d876e436275bceb719b54b9e091820525ce219a9adc34d18954d661a68c5ea6af0d3462d5355869a31529a9c34d18694d462cd8602a69f146426181e5041d4d360f280dca697081490953498bde15ca9a3c205036d4d1618385d6a68708a418182baa683048c1028ee79dce0e6c774533f8226051a99ec1e504294cee8a986028ae717dc2c1851d0ae548162fd92049daf17c40918ed6a6730c1c2dc53378bf617dc5bc53358bea17dc5ef52b183ea0582333c1db0ccd467e13c919e9d4703ac958466184f21982744cea31d114a2e1da928aa487017c921524b88ce492a8c5c0eb231543460f090d0871b0bc41c651e588be47928abc2f522ad434e13b90d28cd70ba4335533381fe1d32986c58326194c2623b9308802b017c00a52c987ee4b22373c5990dcd4a7e0ee929ea523160c948523f85fe48fa936c4a124d949260f59248a3c7077c8f151ff8b1647fa3a1c0ef0e851d0622b87408e7f0bcc39f473d80c21cf2317c16f0c5d4bfe0c292fea5f307c497c40a1807e028242cc58310b148de2a49236a6630c2c13352e3870a431a8b9c1f722e502ae07c80aa8e73017439c40a381c2028a079c30525c5011e02380f2a13f0c0c84f532f80a20932996c41f26570eb4259532982f60842993c5410c11480e045808d24054c9623a9323860e0372990c47109fd4c7e23f850aa63b17f432781b8a63708c41665319823e219a98bc54d045e164443a517b85fa099207ac0f522f54c561128262a6271624292531182d245fa8f7c0f9015d18268f78608a61f08741368252a537088c94d530d87722162985c0f705ba0ca2984c3f50c8145f675b917d19b13ade2cd859919a9027e75b8e19006e027a983c21d05ea094a982c9cb13a60ee44e6530383e2052286ec22921b94c0617a83450ea1) (ReplayFast.packedGroup 6 0x4e64259804f0232112c23b850b184e4ee42738d2a984f4d1c5264b45870a1812529cd4d2772351a306cb45145e18342738fe293b323644ec8a35142a294c103823107ae3e5a5a0c385168927e64fc8b4113e11c6676c834d189230bc38c8bfe982f0bf42eb4b4189ce2d025dfc3c30a6e10d49cc4bbd809e03dc0544b9997aa2d145e749d1979a27444954b3181b64e82593c47b0a15288e2768d248e3314742d093b907ae152c38c870b0a85274e11c85308d87160c2c389d283771d2c04e864d0d8610dc0dd83b1023212ca21ac05900aa12ca07ac0f5086a309c5d34435886a2c9c5de8373173203d42048a230b2a17cc94a936694470dd42f985f708122efc2ea848f1662161c3a28715277230d45114bbf8be6344459b8d17195608c42a593a6977b03d45d18ba50bde10249db8baa968b16849dc910d0c052d069dc910d14492cfe2c8871c9477133494749d5876e4a44266ce7d0e0510860fd83a281eb10d4266842106e603d2266c435164e10d44ea84cd08120dcc59f83750bea17c45218a3b13ae2924944859121492cfe1ba8a548d071804341850a967b163c1dc89e494730edc25449d5899a10d41b98b2713aa108407a49d588120dd44ea85f70be228fc5268a39177a274a210c463084128c62c3874a944b1684300470589462792266c435164e1332210c48f084113360d684cd081210d41b985f10e0a048c51285f52786109421080330062007c1d6824d028e2cf424786c11462164411887451de643ac1db8cbd198d2cf62fa8123081203d43608a310be21644118873521c61b449e44a3182462d049058b4681eb4f0c07a8420944b17c46a18d5f16b217e411885910e6a438c368938727751c162f88409177e4cd45ef8bd115e628c42c8874521d64a245128bc8899b10d45938b9906e6133421a8705144a2cf207ac5192786109407a91f2967b048c2fb85f108122cf42c192950e6a168487186d1279a10245a2920b167d2cf62fb85f108122cf42c387450e2a4ee469e920b1a8d2cf659e920b16852ef62c3937e8e0b2e641b984cd024610d43828c17144b4f0c5de4705824617dc2f884090b061cd43a290e30e2a2894118870506760edc1978c08982f102469f8d4d21da34ba5ccc4351731285e08e892a899b10d45cc837309991a164e393a8899b17dc2f884090d0a1d148758b27099a10242fb85f1252a15cc9e18a17177b10948f9848f0a3203d600f80f497334f0c21044cd977a2f5425184cd09da2ec2342c685164f4e449e1842495df12dc7224a31a66a4f02503c7110d551c16091870510b1277e00e914e939b139c30049c5865e182a401c3230bb91a162c1858715dd10d621a8685182e0dd41a689ee886b10d40d689c5100525e628f85a126bd200e342843512f20dcc9da840f0826025c4ef8353069a200c4e68a8493bf2ba45d38bab1742161c1028ce3081211dc28886ef140e2e924e6cb990a6125e6342843506e610244ef848f098628c45938ce9139a0d544bc49cd84622732674c35512e92c9e1a68afc94632ba45d38bab1746161c28e85d516c216542b6910d259527362c389cc93bf1a1421a8373081228c461a89de939b147459389cd0ba930d661385f30bea2cc42c3873b0e021c6c9dc8d0b04620d34593847726963082598cb2f252a168459849df93be2e9a518cbab1a362cdc6888d090be617dc2c182310e761c04593847726951a1621a8375138a1a12503c7172771271e8ae85dc8d0b1a141ba8c35138e33c24fac34d13e9271e1b98375138d27461039212938f17d42f889c713a2290c51689f50b0e1284197927f1481271e2f88a07138e33a45188a1113f533a62fa85f10b0e1d2c4e7834d13e1273e37a86df0daa33a24e3c9cf138e284627392e30eae1d643ae86cf0dba1bd46744a07939227b45088a070b0e0e14273874e99e30d344ff4ce98942139c9b5468586ea30d499a868513d127162478ce90a311a161b98375138a279c2c385f108121a1261ac435186a123c28c81ad19d333a49a784d899d304042ee4c3599d2048c1b98cf10bea30d476b834d0be230bc62584a10b0e485a76bc34d160530d61b9834d1e62048c102834d1dae43cc61a4f31840a048c8798afe99e333c476cc34d189d33c6678820502464d6476bc5f10bee161c2fe864f165a06da678c34d161933a699a8373086a17c4207840919e23b5c6748bc90b0e1cec38d93b9178d33a61028ce92716213c5da4ce9a66a17c42078ce89daf2bb41028ae5070a213c5754cf1a66a17c457a8bcd17be0814674c587242611dc671c5d522ca17725ccc245243d2e5e1aa88d4972b04041928b3381ae083a4f2c5f11db127564f289d50462160c2fb85f10e761c041a68859076e27b208fc11f118d27562f889d9252a16844ea49e58be227a494a85a113c92c9e28e858310b20ec422585d50bba02642ca830f0ada48741674af1869a2c22512c34d0b062c349dc8b069433123c28c4a178be2160c2fe869d0e6a1bfc50c8a17040a28942d08b6b17120e141db83a3057e2162512cbdb171e152c9484a1d891e175250dc323063a037250ccaf115e9285e5e685a1178d27861028f3105820e8a4e6c595250d1b061a68c528d0711dc340c5950ba919d61a68c00886b0dd41b98681086a28a42fa89e10be628944e6858708121cec38d93b91445)) (q (ReplayFast.packedGroup 6 0x1a403384b7101a0d1c1cb8ffe911f20341a493d91092223c43653d9901a034c068806900ca0d141cb8f2ea60f1b3c86c438d83b60e32335c3490cd5029e05384488adb160c2b64c7d8bea31f2645c5f51915132e2fc84ca8abf0a142af512180ba44828f4c345260d3a8e1fd803d00e51c9e0b48ea307ea433c3938011000647a259fc5ef167d4f5e02b90d702814f563678b408207040c8a453d3862a0e8a9e8c40f09ad4f3e180923ca79b139486353cb81ae03642dc53c7a78e031c18e807f05414f1e13393c706460a6a9e4c30b0bad294e1e1852e878f0f1c52943c1878214ba1e4c3c914a54f1e03f829ca78b469414e53c383060a7a1e6c017004e0f329e0c38312594dae914936aa77f030c06a8496a513139c89746e58dca4a22645c5fb0bee322a63ec5f90bf631f29b5d35b26d54ef6744901d1d320b147eb537f812e4dfa9ddc4a119592bde1c2838315ed4ee61c18360a76f119c28153b38186034c19253a9832e13629d3c2fb056d4e6606d9398a7470bec1808578a7430bec1594c27818a309a9ced2a50bad4c16298930527370164297515b81ae456a8e7d2a5239d4e660648324a72b089c15c538b83da4e1e08a815aa3eb00bc8fa537f875a00d29b5c577261a007401993bea6cf036c159514f818a453a524ca4909b94d7e18685bc9b3f12dc6cf535b8aee15f4113930ca6b3064c26c52af8bba4abc2eb534f87062f8a9a3c381054a317a99dca9307022a6a53fc38514fd4cd615c932ba61a15da90ac5f124294c7683e92c121114c362be85b305654c162be915f0a6145b6029916ca55f11a424b528f88ce125a902cdc7096e387a8a9c30b04c133fe02f92ae931b11ec288489b99fe26321b1c383218e454c1b14887837a04540c348799136221c27188789a87129427690f69a0b0e0c99d83629a0317cc9024be787060e145f3494b8702252a4c6cd0109da34124c0cd43131a13b44c04995932a138c4c54fa99f520e6c1d08fb49f5340d41ce8fa89c034a1c6f4ce01051e0a2c13d8de8a50f34f4535835111b949fe06480d9042d08360f58502841708341055273a6e629f2931c38924f1199e1118666a4c30e0c9a84d839b0648b2912c933243f0d3448d4ce999d22e726decf3f1b7a0fd479d521d818e03141cb521387560f9a2b6c51d0ad93e5e2378f96a41f0a7c88a829aa1c313b48704d2389461284691520b85fe0e5a870c4a521c147ce2cb935ea2ef0d34614516597560d34615515da1c618028a7c0c90a0944ae1c2875326a144362a485971a4943b61de84b2a1c7453425d44cf8bd6133a852c6cf0d05421611b8241006934962c885ef0e3a1d149d3872b0e2a173415f8d24a0f70ee41db8c989fc70ee47f14729a4e61ca27f1c3b719253e5e04b91768e471bfc91b432f865e1c8a798c6b30e0520d641a90c69de7081c4a64ed788fe484a73ec34d18ad06ee0dd85810b0e160c5a74d4789ca139c6914d4389ca139c4bf4d3d86aa0d341a988de9a4b14742b741378bee04da68bc34d1885342e1aa89a49a131cb42e84cf1869a24da33cc0690cf121d62a5887499df2fdc1a68b7c99d30d3460e4cbd8bde4e9a61ac0c90a0528c62fb8a30984f036424b4b5796ae142a5dfc31524c51a0e37787570d052e661ce874e8e5f0c543974b97840e49d25acd20f21b11b9637286d125d11a0e273868296af1bd43994b518b324b2a5a6c34d18892d2e18a85cc8e0f1c1c3944b4788da107a5a0c3b321b12cee2fb871c95e3007401983cc8c9317dc3244a53848a14da524c46d0a0528be04880970182033c93049fb894227924fcc51f0b2e15ba4f0c9e11786138c5dc49e189ce13945d649d989ca1684205908493af4e8c22449d1869a0d5449c49b185f60ad24c3c3ad083d1b9e20586e68e3301748954705869a307a360c47d20f519262fa85f91a8517962fc870486d308c486541bb837616342c48b4c837735742c88b56809f013c1b44199869a301207ac2050a19013e07a84bf01ea0dcc32484d9031206640278409279606ec4f38bc917a24cd410285ef263906ee2f984d903124f1c0dd85e5069a27ea324c0f509b206640278bbf06e619244f38bc915e62f4499a8bdf040a16442f793ab1769192607a84d90332013c5df864909822e5a324c4d906e606249ad85e50d82164457845e58bca17cc2fa874b0c9a08149a392750236139c26089868bcb17cc5ac8d5f046219242f293468c93046c26089b08bcb192432790e30bfa179419d41bb9aa633bc5218b470bea06ea306ca490b22275a027c0f5097e013c1b4c36901e915ce272939c86d34e541ba93c3084a00cc018801f09824caa027c0f5033213649cd93bd01ea066426c8373177e013c2c185870d862d445a1820516862c741f18b4b1672139c1eb8fc30982084a027c40f186a013a09bd0c9251d013e07a8573033213645df836906e617dc2049399096610d40278137089611dc38c85ef13b227449a5860d070a27e24eccbcd16ce2d045e3471997aa2e641c28b688ae703d42f985f70bfa193c39d871b0e3a1bbc0cc84d9177e0dcc2078a53186a10242f992950ae60f8c2fb85fd0c9e1cec38d871d0dde1a6c0c49399096610d402781370896084c23b87190a1627649dc84e70bfe2cec4f08a2e93b317cc9a589d894a710245298c27186b10ec6714c278312) (ReplayFast.packedGroup 6 0x115c070942e8f5b033406587b1072a033c01587ad0f721f641c192590faa49c413385050fc24d8c3f247b9819a032c3d88395019e025c04a802b250649c413385bd0a0a1ecc3de8e7f1bce0d3482d84c910151ece1a6881a8f5b1eb43fb47b1819a032c04a8093072e0dba3d6c34d104d1ea61fb86408043132c06580cd012a024c1cb927106de0a3c06580cf0a0a00a40b080cd072e008406094270f521ee43d687b30f620e049b147c1905e0a9444147bd8f7a14f429d8ff08f7b40c429f8ff28f3f14fc71046e7836639da265c6e7099620e4060801901020a5c29844cb8996033406583968f3336bc76e44cb8dce132c94180cf019a16f43cc85d70f3d1e660669283019e16f401582670f32511a3cfc0cd019e16f445588b1103622a42cc83851c1d1e6629f8dc089971e7c92c9283012e025404987ff07061e6415e87bd066637bc9fb87c105260d3479087ed24b649c415287e50fd63da46c0851f09951f06048809527791ef694180970122021c04a8093103e0a9474c9023204a3da480e8f29058a039422b8313062207640878fd70f524484121816310b61f523ccc7bd0f820ddc3cc87d506a61ea23decdef27ee1e641a687bc8fff209c3ff87d106ee1e649b987f68fff0e0494188b7012202541528e99203a0b141898fd70f720d3412187f68f3f1e7c3fd8def27ee497a3cfc09501260dba3ccc091012a3f6a373c8390182006404086e7019e03340658091005a006404a802b0126218485e928302fa060c26081cd072e0dbc13385bd07a2175c14b87990ffe1e7c45888372852206a3ffc54b1fa21ffc1c088288f33024404981cd102a1e64725883290c303048e8485f9c66148c71e46e7812e024c37384dd28911b9e04b809309be4a0c06080190dce130c03f46e7945e16d4373485b869a0d543b746e790be1b9c42d854910c11b9e04b86e71176226445989d911091b9e2a488a5111a2284373887c90bf22ac44988a911622204373885e9bdf03048ea4839907251126e0c0cd019e370494185bc9bcf0d743fd8385107d3706066802b04ce025c6f780951bce37dc29d857b115120e6066802b04ce032c04a8093072e0dbc6e09283103e22a445b88390a7e0e246f54dc1a4b203340158267019e02542b285bd1b8237e46f3853f103622c41c488369bcf379c2b58df69bf337e42b58e0e9b8303340158267012e381c6e08def1cfe0d2c40d544b89620f42a24c0cf019614129a3d3470fa15116a2280cf019a00ac94185bd04ce511e710853d1bd95116066802b04ce206c6f680cd01960e5c1a28e04a8870f8c8538446a88300c4a0cc4dd2832135a8acc40f09ee135a051d159014550fe5db8481170150f626a90bea877099c14c54398a36499a09bc583026d50de0ad8d09805e099a519c1231465265668485d4930326044ca899ea86b17d41c4924ca7ff4ffc8bd85d6a8670d3c475530389ba4c0c26b51ad803a46b2a18c23f0a614f3e23e85d09a1311d49e7452d8b120a0c1448d090a5947ce2a791f2a85f00dc312542d80b601740308dbea1c7128430284e721c52ca621682c31651439e86c84a121cd50ae1c4833306bd4c9e2f885f31235421e08984d8893f15242cd849ea0e706d40d78e62a027117c993501181c201d2804c30705753d5e23283e89ddb0ed49754eeb8be21c72771ce7f202241cc2a090869cff39fc804853b202539fe29f853d20e939ae73581b3035e39fa735ce6b036a3d5a76ecedd1c7d3b5676a8e349db73b6c0d88eea9dbb3bb40d88edc9dab3b540d88ee29dc33bc472381b11dc13d760da81b31eb950a61c48e68a84f03740158260a84300eca104073807601caa12c2e122d9508e0ea8f0aa84309fc038541f8b1a162458e541d818a036424c498788c6261a767c3f51d9d505600d9414a8370ccc1b0541983e2068aa0bc1f502bd36ae0b881fb1d9636aa732c08d0116399200ac2ef0029505601883cea7b70d249ed541381fe02127e8cfd10a7e3f84291903ca823290410388d29fa33f442918ffca817502c7f04a51941e1554528540f92422474273892aa8173ec477c940b1d55282650a8a0b09ca2822a06c0fd05fa0caaa05c33902e206d446054098092051210bc0fb042d47060af815d018a47022afc53f0abe0f72a03d1f707ba501600680130ea9500e103820511995006a008a4503fe267aa00c207040a2362972c58d0b0e16aa2d7c4610b5d005600a92e4822304440ae53ff861609929fec4e30a194fee2278484a7f3016412652d58db60ec496a53f7848614c29fac52f261a10ec9b553f38bea49329f8c44b093a104422453ef8e1a1d6a9f6c41b09ad44e69a89139246d4fae02c937ea5f749cc1a9834f16e14636078918c8c4b016c312529d844a09828f0c42925f544461a491e082534a740858635222204a29f4c45707520f6a9f3c577056d46a60f091a88c3b028430e8738a67315d499c53e584a2151a9f1c6cf0d5d4f861aa834d0ed54f7e07480749e471dec40693df1e460d343ee53df901a139c3f9834d104545560c59154a7bb128425c53db868e3ffa43cc3f120d521a6406887909ce139443453d9908a139c4284f23900e139c411488f868e0d14791486d824612ba424c85d0a892036424888f101a21b2447c88f00d2019c03280631b723c7c1fb8f24901b223c3bd80d301a2)))) (q (q (q (ReplayFast.packedGroup 6 0x13720b2ccc5196633646528091894242942544053a506177400b8090804f177400b80532506009c048c0fd009a430c03f81f102de0102013c0170baa16c44e385dd236e009c0299283247a024426583f707e6376419c81f703e238246e783cd097e130425884fb09ba36d4263857502ca06bc8b38dfd07ae0d74469837512910f362ea91b7004e024426583f307ee0ce40f88dcf03ee382400b85b1138e17740299283247a37641e68df10a7e0bd413d816b23690ce64e385d50b62014c94180170671024631691b7004e02441fb83f31b85024631691b7004e02441fa8dc68c5b175402992830b62271c00b81f506730ce406e44cb802e17548db8027250602441fa84cb1c1a487486044cb802e17542d889c70bba46dc0139283247a02441fa839d1bb902462ea8053250616c400b8091018a0ce68a780590a0502462ea85b1138e177491e90c10121014e8db802700a64b24093906b07e238a2093c3f507da3862029c5dd0baa46dc01385b1002e03f494192492182014c04883ed208a0e747df4091a0ae0e747e4405387de0fcc820839d1f79009e2ea85b1138e1774013907900a6387c32080eb0122058c26184c1079a140c80781f503ee07c47a3904d1f120bd48cf4091804e005c2ea85b1138e17740298e1f0c824a0c91e8fc50b2a138409380dd064606341e6900f02ea09e4048418d897e140a094c3d1075a111a093c02703ee07ac0934053804e17542d889c70bba005c07e805300fe00648b9923d024f41341ce8fc480a742e4298805320c60104261850303e205ba029c1631fd601140be84c303063d1c2818f0503ee0ce4826833f02520d1c1db8b68804f17542d889c70bba005c010923d004e03f406e90c103e2014c020812702df42e429884c124360f2a093c12707f240f41ce8fba824f3f041ce904880a703f485c807f0092013419f91a300a63f041fc8fba80a707341ce940a8083130c27d4027802e17542d889c70bba008491e80271c36375c1fc8e110082453c860839d1c0901062ee85d5138e16c400b923d1bae131c02c80531bda494c1e68de3094e12c42818db3039e07d40f880411b7e37340878165035e18c40c740598baa16c42ee8017097e13e418d90c3064603dc02c80a1882e00e202cc447079614c491783712609014e2ee85d5138e16c400b923d1bae014c0f8850280a715946e684dd082e15d46fd8223007212c42818db303ee04340d786431c0900e691483ca804f005c2ea85b1138e1774010923d07fe3f043208565004e014c25384b10a0613ec78181f503ee07c40b780391e86412426e8f85021615d40d7902f024e06343164053802e17542d889c70bba008491e8fc1079a402c13e84cb0796109c02c8fe900a60f441d68447006615f416c876480a7039c02b80531e063ae40b7916901411d961e583d1075a111c98680f72541016602c82db07a200cc1d693f906e24c32265c5dd138e17541e6900b002e16c491e8fc101ce14c402c82db09961d9419180dd02ea07d47a190c1039e45fc82447658bba14c416d85d504960dc48ad935b26d6105c8a344cb8a6208e411d8af1260a105c27d4027802e17542d889c70bba008491e83ff1f82190425f802720160f36929853104ce08f600e803307a1009e26183ff04fa009a048c8ef11ca239c47a84a10c02453487b402781ce17540ba941722e63d0c0719048802f018c032806700d2005c01380910baa08f425f84c3256a0f3428a9173256e1ddc3b593db1e8e36fc1ff8f42879b01a403192c3263a0b4e71383f720ed08f600b87fd09860d443b94091802e144c00b848f004e01a404884bf0986145c1e692b50a5e4234420877720c102462658016804f138400b80d10186009c24792110986146410793e106f21f8c3ee84ed0fe5009e270801701aa019c0318027012210742bb84bf098608f428b85d3256a37a414f92b70ec908f606a80270122107400b85dd01a2030c01284c30aee15f428c82d3041e0dd49864091802e135c26c823d0986132c0488518899712fc2618517256a4adc3b9423d881212fc2619229256a024428c92b708ee1e043c1928b0ee9024606880c325a5005e0618069004e005c406877b1e4602449ec93bf255e08f41e792db0c82132c25b92d8899721cc42b847b10e20ed42a5906a847b14c49fb80c1848e4eca048c77b09c24844434402d8196030410a4021804200b4014801900564332043c5ef2529008604383710042024441b93f71066152c4144091810e0084265806b012203340658371071e00ac13380cf012e0254049829d0f5a08f43d9928324e214142de8ee30f7a416c26487c10f8d024606680cb010e0dc41c7802b04ce008413484cb00d6206c1c0829d012208f43e682a5250622a23d6c7b90702209a048c091012a3a6401b80e1012e025481291f12045158e01b856320221c4c30d40878996021c01043658b7615ea043c0cd01960e5c3d887ad00d6033c04a802b0126099c14f8365010e0c7c94185bd0f7a1ecc3dc9347107d1ee61c183850ff51ece7bb853f1ec1021e3d8806b019a00ac133829d06ca032c1cb87ad019e025c04a85bb0af6021c410834d0fe10d963d987ea810f09a42a4854f010e1fdc41f88b7114a0cc428f8597047e0d943e84087812e024404380950126166c7b88f7f1f1639d47c682f1070e) (ReplayFast.packedGroup 6 0x38e48c48e36914b11a440d48a1873a38c244cc17b22c121c61ee88a70a7e21c47244217830a14540f582169127073c0e981d11c5a38bc0be9386911f05f48b0488d87e6391a442c17d1c59220e29f8e469017216c0308e3901e209fc01d80750c22202c71a82e90e3e392423a846f1c8a3904922888183c2077471688911c5d202e42d8e3901e209fc01d80750c3219f430886a31016392423a846f1c8a39049f484b71c5a21f60bd9436901738e413f80f105da202c2e2925506320afc71b484182c238b2352c01d00660fac06480808643020407d80fd05d71fdc7184045874e216c228802110d2157c2918e3901e21724420853f1c6a0c2c02283db05d611bc720877706424782175c0fb00c6465c06e8e2d03d62bba022c523008a0e9c35286a123c23904356861b0d561c4442d88331b3621a42af846f1c721724175855c906703ac03a42eb8a76392429f8e350616019c356861b0d4e0084228806101e247b44198d9b01f603740e781e9226a0bac71d484190820f722afc869234a38f41d3818501f6216c22890d51c66217c2af88719c6a0a5403e801d22a521a68d28e3d074e061472483870b8238e486a8e33050a210a430c0f10b92121a42dc3f507da366c42bd1a51c7920ce0478e41011a38dc1c3853f1c9238d42ba8832908714ec71e885f07de229c420ca070ab920e614a89df010120de1478076906743741b99342905f02348804829811a022c71b8827a3f238ba410c1cf03ae3914233881b8a26140a3aac2771c8d1c7e07882f704ea0fd480945ab8876261a2b0c0ed03ae09aa182c53d04ee36a43318699060a15ac38f8e40860b00848dc845f08aa118471f8e431c8a01a42b082231c6e0c144f587ec8ac3170c29e827705d2095433187130ac109ae2e1853d04ee0ba4135808d0116002c71b8e2f21a609541b68305057a198c15b86990aca16aa135c2e90eaa09ac1118e3301e703cc71b471f8e3e0ebe1d790a68e3f390c1c3870f87c638fa33fc08f089e4612335c66b1c5919ee1cd8e3a8cef0c2497944e986120e5a1d2ce47070f0a2c29d83f30b8a11441c383a507b90e1e2e2853b07e611441c383df074b1ffc3554387801a171417680f1074a0c6429d83f308a201846b286770d921c7c89a84870b5a4b9427483870e9d19de2e2853b07e61c3c2b043a58a760fcc17685c501e2114433d86770cfe1a9c34f86cb114e0f7c8f285ad231a121c1d283a909ce15942138e41168e3912405ce390b8a09a407883f51c8e202c40ac6ab0c32229c0038074901714ec3ffc7110ac11fde1d08e388fe70fdc72347f1a17209b471947ed874238c23f5c36706f6437a3f2c2dd22d91f8e19185dd01fe0a823f0cbcf06aa26823eec9090fb3164c4b447d58b1e23fa3e8cc89070231723e6cc570702321a3e3c38507062fb23e0c38507062fba3decaf7161a0e0458847b992961eca3d6c7ad04c91ece9e089428f631ec416182bf1ca51ec672782c11e351eb62db82a08f3b18c44be478181d646743bb410b821644823bdc057028d1dde21493fa8eeb07bc08b476582ae045a3a4c04d01011cde23087488c87190c7ea828f1bbd190e14182851be9190644792788c634db450b89e8885f2d9c5818231188d0cbe217832e8c5b0e0c1c28bea885f081c0ff89bc865f23ac10288bc80a7005c289805286370e149a742df98560e0463c416598f60e0461c40a1a74601662d985d680a7119c27d8503184e07c490d40278bea17ec6344017804e17542d885950bba271c270801700a614bc02c84bf098605942fa86010eae0b7c27086010eb21d5c2fa80a112b2253c4ab892f0be2128428d832f0e6e245c199837112890b7e64e8cb10be21c7459f858f162e323c16f844a8143138430087590dba1d5c37e842f108632946518bf921c2327c27c80dd06360c8c050442f8d9e17d4250915d029a300498c8b3f16ba05be1bb8af882cb32ac65b895f181212840a6926d0976285436d83790d9e4c645c7405980a614bc01385d50b621654270850309f607dc0f890db00b2130426e857502ca332c4af8c9b19a6163c2f7836f18d217ec5cb41658c021d5c3ae86f50bea0594286816f040e255a0b7c5f502ca17bc38e858f1de505966498cc30b1e17bc38e405982de059430087570d9e10bc6508caf00b24362265c58f162510be300875d0dea1d5c07a842e82cb32940b28c9707723332217c6010eb21d7489186cf0bea132c64a8ca3196230042f890d9070a10bc3a744cb8bde146c31884cb0c5a3232265c4a1099518c62f78c8f0c5b163c38e44cb8bde1b3c25483b914062fdc1bc832f16f905be6658cab196e326c66984a1077212a436786ef18120d3407a8b8f06f22852050cb15262e2a7202ccfe31985014e2ea85b100a607c4281805303e24a0c2ea85b100b21412029c053002e17542d889c70bba4a0c91e83b1004e1654270816f014212fc02c850503ea18b44a7895f0996254a316c62d1956330465b84a325d21b3436c84bb029a3022316c62d079a046430087570d9e4ba49dd84ac8c5b327464f84a522ba05345fc40a1814213ea265c601031b1e7497440a182de014c00b85d50b62271c2ee9283247a009c26e83ad014212c40c680c503ea045c19c83cd122e0ddc19f908506490f367658dab1b6d0ce61a68355125d05be02084c10142)) (q (ReplayFast.packedGroup 6 0x34008855f1c8a0f7c7218045112618a22afc16325c22212275c3012291001e33191190d5a18441ee800700ed12d60bd914087bf119c176c025103509c601282e505da22cc71c41e584e209dc71990b91c71011607580ef008902ce0be91c0804b009471a8e4704f602ca081c01f00fd02ce0f2863b1c7202cc6cd80251c6a036485c8e3323d238ec0f98e2d0692040c2d441e58166366c0078e31004a38d432f90cf0abe38b40b591b31c5e07bc45840b39c8e009471a827d0166039c71881e703ca07a47168e2f1c760d2c1ef85ad22ae433c00286170b8d03ee2e9849c816702cc0128e3504fa073c07d8e3f0a7e0fdca0382f51c7612d4275911300f103ee1ef80fa896b07a40f98e3102d238b207dc3e31c82009471a827d01f6391405980d9096a44a41d544b5811e009471a86110c2a18cc9218e3b03e607bc71691b31c5d02ce0128e3504fa02e407d8e4508ba02cc71f40fb804a38d40e781f503ee07ac7168e3b262238c2059c459142d009601280b31c62003c0f382f31b3502ce25a80b302ea009625a80fb0c6618ec71c8295004a38ec34b88a08d3f0364062849c8d2f079c00c85ac82a703b407480459c62003c6cd402581f618cc25a81cf03e607bc71690f1008a054c7248025266118ee1d0839b1c6207a471d44eb839e07cc0f781f71c5a43c482f8e4481f712d430884eb01f6366a275ce47096a13ac31d8e39052238cc01d85c68c77035c07494210bb316dc71945c780e201dc07583fd07ee390c71e90b11c7d16b60f381e51c5a446c71742eb801e0baa2d4c3e91c7d03ee00780fb1c61157e0f38e3103e622c22aec16d1b35156e0b58e3089d7035c1348264890f0a2c71c43df82ea38c40f382f382da38b212fc45f08b6254a11ac4b707bd0116134804503d238c411a8169016703ec6cd40459c760114059410f888a38c2059ce3b04d2366c087808b000200240598e2f03ca38c40b480710c2218cc8f1410f9b3605b46cd8e3b05f222c471881e503d638bc722846104be00ec7198291021e03a471c425f83d639142ff846103ca43c471782f904d201740e780d9018a440c07480eb1c72390c1a391e30c761a5c1c691751c6e0d6c11493a1063e45aa11ac1ef1c5e022c07d8d9b05e6097c11a848684bf07dc722846103de38bc04581cf01b2035c6cd80e705e6367c12f8e3e896b035c132439f873e38ea243c2251c6511161cf8e38821f043c04581cf068e4482179c0d705e638dc114826684bf022c12f8437807a0eaa182c0690042037489282e506120bfc71b8e351c72088c4c382550cc60c1434c83ff2372390c1d7c56b075e390215ec2f704fa1134238846508d616b47228e431c820ffc075867f09d6121a11ac1e903ee38c439b8e44805702046cd4025845238dc1128e33006600ac01291df1c7e12dc7228475218207dc0399249114a041a110c45100760ffc419861b0d96186438886110d3e1a8c07582211c92170429d88a7090e12142ae918b22f20e9c2c78e41086e11b435e8e450e2a139c2d485ad05e647f2110c0d900760ffc419861b0d96184435182fd08de11d47208e4522f24fa425b84b50a7238b4110874310fa38c2110c0c900760ffc41986130cae0bf46b28d670b7e171c2a4832921460af411082348643170472342579c7a0e9c4214219842e38e414a9153003a0c8210bc00f0fd9040e10e888304ad03ee14a87f681e300240a84019868e38b2007c00f003238e414a92fe8033003c00c867a808b0a544ec400f808a003c4ef8e3e801f085c72291a51c7a011497f82691c6a391c01080fb00c614fc1f783a708ba0f7435586a7221e1b246d48e37060e003c71681e7232e040c2378e431c82157c71c80f10b921dda007ce3525fe09a4723853f234a38f41f783a7042e391422e83dd0d56443c35490cf0692095c00791a8808b469472480451c8e38d429e92ff04d20864719885f2556198c389855a843306148a240459c7a391c71a853d25fe09a407d85bf0b82170c7218e39052e38cc95586630d5a061410b85171c8a42bc2308e3f07de0e9c438401981f600640408019061207a407d806304d20a4c7198e470042111406e8e3f043211a4721804510ad086643482191c85006618481e900c60064025804d1c6638f42ec8269052a38e472384451c7e0e9c0228e43020639242e188428bb300741848260888b018c07d81e900420c2406e84651c8611cc72485c108d6390454e85d9234a38f4222923507f2326254ec06301f607a4010830901ba11cc23282950baa503250bc3e31c81281e1fe83ab87d60eac71e49dfa17a007c8ef49d9873638e24c3c0210a7e14f471f91911c91252e1cf8e3082ab0d740c8400b8012002c0aa4727820a113c7214073820a390c22780df01fa366c0808e31129638d406380731c7e261c1334073820238c407e8d9b02d2074c046805b020a390c06f80c9018a0fd439384b700e63914308861b0c2a1bdc36588ab05e638ec72491bb0b7e46042814987806603241f5444f889e11444a9c70f1c81252e0e982ef0cc125260b181691083056c71642a785ce0afc8b782a6901712dc420415983c207740eb8e2d1c5e38c40ac880b1b3522ee008801302a618e412a48b78d521aac867910f02a6003c12a48b380c603f406e48b1873a38ea455c08d05e244d2454c2e905de) (ReplayFast.packedGroup 6 0x9a413a807d1b350f860c88e3f072a15043aa8258871f02f471a81911c7e00ac716805d072a0c0417d8e491c6e1504046910b253502f668482fd1c720c2471d80bd12950c0e1f28e2f032238fc26384d50e82390205ecd09060638dc046839505fa38e40a9802b1c5a01741848e3b03be18ac35d830b1c92036c0058e4507ca38bc0c88e3f0a2a02f485f8e41098e1d021c6c475249102f6236943c8033008c014802501be011406e84671c85002e0058e3500320c246844019801638d40c88e3f004600a40128e3b003202f406f804502a6390c71c84eb05fa392431d84b4817b38ec0c88e3f021200ac7168019235218dc0058e3503c2017401788ab1c6e0c0c133400b871a0f8471c81911c7e0e3c7248541017a00ac71681e1096e0e5408484b50016450a05ec1911c7e00ac716810905f60bfc71b8e3b069602f48d4438f87c238e40158e2d03c2064471f84b707ca38bc1ca8109004a0c0427a82bb205a450c2128163069638c471d8101071e065410742bb87ca38bc018802f011a023c71b82bb1c8110961f08e39060213d40158e2d03c2064471f84b7072a04242d143e1805638b40f081911c7e12dc1ca810902a610946cd800f1c620f84724855d0b4705ac816455d805e02340478e371c8215742ba900887c3054c0158e2d03c2064471f84b7072a15043aa83e08abb0f94717836d073d10960a9855c857711bc2ba82bb034210922aec02b1c5a0e540f0866087c347dca0283e0896b064471f802b1c5a04240118029004a037c02280dd1c86119c2318e4521a23902242c2fd04cd0f960158189022d0f7e2328e42871b00ac1a48e2c86bb00ac7168023005200941ae4191806206441f5435da396041471d9183069638d2182c5bf0b8a46ec724426b807a01143c084851c82109c8594191832200ac716802f01b6099c1a48e3483230f942388e45005638b422681e108ca390c0228109072a11ac720808f2242058c064801b00fe157205fc27507be001412940bd8c724a6a00cc019005700c40158e490d2a02fc0158e49060238e41858e3504e60c3471d83071c6e473405f802b1c920c2c71a805f022a38bc1868e3b060e38dc1ae8223060238e40a980bd01b6022c1ca81090062196c32e91330c7e44d4155819108ae1594135402b871a196c05f802b1c720bf471a82ff1c760bec71b83051c7e0d1439f438d822a38bc05f802b1c720bfc71d82fb1c6e0d7417e8e35044602f406d8395021200c4899863f055606442b2856b04d7131c2128e40805702fc0158e35061219ea015c0bf018e006c135826904ea00aa182c0bf01b60f92135c0310b46054c05e826b1c7602f408a8e2f011602fc06d803107d638fc2a0930084d7054c1358e46817b02fc06d80c7022a38bc0118029004a02f40ee81d103b639147188e3b2182003c91f83091c92366c71c8e3504ea0c1471f871f096a390a182c025060a391a05fc025017e0e5c71d41558eaa38e413c87f11b3502fe6848e3500be0454717808b072a042401781db071a13d405f911d02aa1134239847508de18ac71f8e451c821aec264929f07520d74314840c8ccf009413b827d1c7222cc6cd41558052008c01280dd017e44741c684f5022a38bc0ed8d091c6a0424018802f0d2e1ae435e8e410cce4ab48628e37098e055235ec031071a1ae48ef8e3f09ea0454717808b072a076c6848e3500be00a4011802501ba1a5c31586bb075216f40128565081a131c28246b9871a13d408a8e2f01160e540ed8d091c6a017c01880290046009406e86970c561aec05f911d021200bc72286b91c82132494f835d1c6e4ab42b2840d07521a5235cce2f0cce1a8e26c84248ccf017c2b285750cce38da34bc6a30d2e3912351c02523be38fc2288e430b76124c28140bf871a13d408a8e2f03b6342471a805f01160e5405f844f00620e3408a8e2f03b6022c1ca8d091c6a017c27a80bf0052008c012844d01ba1a5c7228e432466463c087469788ba1a568ef8e3e89eb008c014802501be011406e84691c850e3608a8e2f03b6342471a83950212008c014802f004a39241c680df008a0374721846508ce118c71f8e451c8215042ff84c909ea1c8435c85af0e8218a62b292ad1c6d13d60228e4308ce39142318e41099202e488e86e9031e13d40d6850704064ca4718438d9c920454717808b072a076c6848e3500be097c31486eb00621a54722838d0a820f9c71f438d8bfe0e542d7856507191a566848e3500be0454717808b072a076c12f8629221e00c48ee8e3f0a820d14980930f0eaa09e47198e392172366a1c6c1151c5e342471a8395005e4ab471b83450719168e22a845f1c86429c71f438d83b60dfc02f808b05460d7494d836f17e2197c32e8695226a168c1c6463b8a76391a1cac2e51a120e522e3c37321ba0dba1cace3506cf0bd471d82e5004a0e541778e3705ea0d9c71d45ad85ee3924012846911510af629e82f704fa095433186cb0d320af22afc30b04d2009472380210abe460c19185ba8abf11cc1108e3e87bf09d49ef40f188e6009418088b300230084723400d9c6a087471f92a90cbe198c88790cf0d5a00340088e45096e2212008ce351c7e0874954865f219e197422f82f702c6017c0078e3107be390c022817d112638b489a834901e1003622f82f70a82017c0078e3107c2))) (q (q (ReplayFast.packedGroup 6 0x2ec8c380dd1c6e008c6d491190c2201d471f845f00f901d60068d9b140e00346cd843700e902ee17b8021001a366c01280db089a001c03e8e3f0e6211c42358e431c8a39042e083ff0cfe0af40ee81e3044638bc71d8e3706da3fec10e8e3280fb0fdc3044007801a366c03e8006808b00840068d9b004a00641808e4301ba0114226847308de11d471f8e411c8a45e404786ab0d4e443c00791f1007638cc9298e35248636a40798e3a801f00346cd827d050e38d49298e32801b03c471f8e470042003c71881e51c6a14fc00680c70192037c07e80ff0cce38e472182a905d211441f9825b1eb2501a006c0f11c7e391c0f28e350a7e02ec7248021001e38c40318025001a085c71c801906020a0472180dd1c8211441f98475075239141ee86c50e85085e71a80f101763924723802100c6009413b821701ba11a412c8e42842f02ec724800f057638c2006ce4701763924010800f1c62018c01285bf001a38e42e482ed1c85003605d8e49001a0c0419541e58176086472440f18176392407882ea8177391c05d853b1c7e14f471a800d03ca031c352826083cb391c00680bb0a7638fc29e8e350102227c97640bb83ca390c72380bb1c7e00348568e3d07de003407f8e47238638cc1428aa483cb02ec71f8e47070e38e407e85c1001a42e43a48e33050a095a05dc0bb1c8e085c00681e5113e38d210bc00f1c6211c472284651c8614240068519159d02ee72380bb090e02ec7238021004a03f48c181e51c6902ee7238021004a02ec71a82171c7203f48c140bb801e38c48db8e45017638ec22291b71c8a02ec71d85ff001e38c40eb84611c8e00841388063004a03f48c38e371b5220bc33180450d32390c1d785ae817711847238021001e38c401285611c720bfc459400d9c8e00840078e31004a085c71c80bb008a390c006825f0e61003610b8e39004a391c010800f1c620034459825f85fe22c2006ce3f04d2085c71c82971c660a5471a80251c8e008403180bb008a390c00c8e490a7a4aac33186ad0016118c2338e411c8a1cf4716800d02b502ee10b8e39052a38d407e8e470042003c71880630016009412f88b3089a0bcc05d85ad05ee0bd41778e431c9238ec71b80f1050211d44c38e3f1c8239141f983a90a120f7435486e9101613cc264882685e7391c0108025042e38e412f88b3089a0a5471a8269001e38c403182f31c92006407884751c8638fc72283f30a7e075ca0342f39c8e008401282171c72097c459844d052a38d402f82971c6609a40078e310a7a4aac32e82f3112644d2179ce471c6a14f43c2425f842e38e414a8e3504d2391c0078e3105ca0c0417f82fb1c9238ec71b853d03aa097c41742ed88d2037415dc30d073d0aa6174845107e614fc43086c90d4e19748de428188de0c04459425b801e38c40058509111e391212cce3f1c6a0ba4022844d074a392423a8e45111a22044419406846b01e40b1815a82b30c3c724846f1c8211d4722888d0752023c0308045089a002c0128225045238cc71b82e702b244d4353880b07b5056606d802502b1064671c85c902a611cc2358e491c82099c11282291c6638dc14082a8817b494c719803b017a11cc2358e491c82391c1ff82870b821e049098e3c817b004405cc025230601ce0808e3102ea494c719803b020238c40828e4301be002c8bd909504d2157c71b80711c8e3924039861b07fe0c8471686cb0e864ac472240b58cd6366a03ec0e7017a38c203bc17b02b5001e01081531c720114721802500d6008c3988e3f07ee02e405b8e2d05e601dc25b8e45231e019c1478e350a7e0d24003825880ef0bcc716802102a638e40228e43004a01ac01187311c7e0fdc05c80b5016e01dc722918f08ce019c71a86670a7e22ec45b83dc80ef0bcc716802102a638e40228e43004a01ac01187311c7e0fdc05c807700fa08d4033853f1c6901de1fb86a90d5a433c30d92e1000620da011cd9b01ce38c40a98e39008a390c06f80db06020bf417d8e491c6a38dc29e827d1b52198c35680771c7e008c1d483a71c8238f421d8517092d01de6cd80e71c6201dc05ec17b001600940ad40779c5a054c71c82fd1c6a09f41808e490a7a0bec71b8da92232184432f90cf05fe38ec0228e4302da478c001807707fa42c471e407d804a037c0228e430042054c71c84eb1c921cc406e8e3f08c6008c1d48e4080571fac920402387ee229a00cc10509d5004e22682ec8017064471f83e51c5e002c22e845708a239147208e430a264be2005c0bd1c6a002c72281911c7e0094009804502a600647218e3901b6144c1ae830105f613f47248e370a824a6c35a83028027064471f802b1c5a02f471a800b1c8a0f947178395004600a400981d31c62003c1c68d9b1c9201f44f58e4310b609e4809407d8a2a031c06d90bf032e4cf2009c02b1c5a02f471a8349005638b40058e45072a042403e80131c920aec1c6855b2241004e03e80bd1c6a002c72283e51c5e064471f802b1c5a01741ca8109004615041c7913522421d44353865d02c61d5412d8e39002608748cd83dd1c66390c1fa90d51b350e3e0c88e3f017a38d42a0878480fb002c72283e51c5e009406d807d011e390426a850480fb0e3c71c80c7017a38d40158e2d00ba0e54084801b226a448432e816307c239241838e37220e) (ReplayFast.packedGroup 6 0xed4673426b8a960f5c83e425f863e175a011c0250a6a4a34113805105ae008a12dc75704b31a2c37184cf06c1068e0d181a903e2135a12bce150856384a12ace571e79026604c87b11e320b14793425386ae0d3c4974235803a00bc0a04221818e2cca10fc0330a620f4210ec4630839086602d827505d2440a038c2a500e1085e2b7926906bd0846a1f8bae83c7078c2a4854f1545079613d864283c72a942aa8ad683bb152c2a98ad88323190c13c826d1bc9056627c935882ab00cc15982b9060e4bda0a9c1832665020e0258082821f4e6c29841078b66471a079c3b925d503c61e284b281870dcc58040bf8062007c09f400d801a3a9c74582bf1d4102f605e8ed102e6370a05ec16702da36d205dc4e31a6902e669084e71a7102d669d8d471a8901f603e8f1502da376a03ec17502d6371203cc2110a0501de1eb854680eb022417382c1220901ce2c485490a36172c396852480e316044fc406d854a50aa022c1f70a0500ae156857c804b105c2be40238152031c07c90db0569004e2218449002303e4054400f8f660e143dc400d801a407c1618fdc801b0b141608fd880170c042e98328801310f4915801f2761001e2da85bb08de15f2002c43f24a100060028001001238d2000c3670001001671c800105ce38dc17490951c6900060038001000a113c9194005800200340078007020e0014720800b0e1d001622c8004801f000439380068017114422e8e43000b004c7224001800a38d40008269000e031c1324001816a38b40068d9b02da001c00880230c22199405a8e2d03b238bc00080051c6a002c0078e39018e00948fc8e370bb2087c15340118002001471a800b000e037c0068d9b00b60114881400b801602340458e371c5e08a40154005801a366c05a8e2d02da004471c8155000202d47168007001a366c414800503c2074c7228e312466008c30d86cb00da38fc38f91731c9101b600380b51c5a074c718923303c239140ec8e2f02aa0004064800d1b3601b427f8e3d060a09aa036c007016a38b40e98e3124660784722800d1b360fec9908e3c8047001c05a8e2d03a638c491981e11c8a037c0068d9b1d4601e471e885b264238fa002c0111c72055405a8e2d000e037c064800d1b36016c37b9135220633fc308865d000a01e412a83d70b51004605a8e2d000e037c0068d9b020238c40e98660801f02d47168007020238c40e981051c86037c064800d1b36016c37b91030c2200f403c8e3d07ea01d2000c0b51c5a001c06f800d1b3638ec0ef80011c7204047188169001e38d48bf827d1c8d003e0008e39001300346cd8073000d00060068d9b000209fc13a80711c66089471a4001800e037c0068d9b00b602d47168e3b03be000489a865d0dee184406480091c7a003c71a834b22fe02fc008806d004601d627f8e3e801f00346cd800f008b00ec7198225000e031c133400f816a38b471d81df001a366c02d800701be00048964009801a366c01e800e800338ec05a8e2d000e030c0068d9b001602340478001001238dc72080451c66089c9f58e3d00e2003c308863302da478a038c007018e00346cd826904ea098471a400f800e037c0068d9b0016009405c80712466003a022ce3b001a366c05a8e2d02da00346cd8009016a38b40ef800701be0d1c0a89113284100460038e43246604140874007801600940228e3f00ea001c2388e4503ae078471880771c59001e0228e3f001a366c0088e3500ea02d471681df1c76009403491251c6e001c30891192221001e03e8e43008a38fc0068d9b000e004471a8275075602e601e83fb106502d6005802502c101160228e4300fb01d40058025104238c403b8e2d03c23914233924880eb002c0128161000e004471a800d016901161ea8007002238d4174800d1b3609d40a980250e3e09641fa84511c92011471b8095060e03740328e2d00ea1d8402d86f7226a18948d586110cba001403c814d04a501d60ef807d1c7501160088e35001a366c00382750e3e39241ea82590016011471d830d00ea01f471691db012638bc0ee81d11c8a2264718407d861a00940ec81d31c5e38c404992df01b901d60088e3504460234228800d1b360fd400382e904ea054c02d800b004a1bdc89a91ab0c22197403c825302c605344204045802238d4111808d08a200346cd83f5000e0ba413a815300b6002c01280450dee44d4308865d00f2094c0b1834b108101160068d9b07ea001c0088e3505d209d40a9800b004a077c716804504a644643088234808b00441a28e34802300441848e3b0736001a008c007001a366c0088e3f051201d2008c0451c86019c01284650022037203ac00d1b361fcc0228e4300ce391c0038153001a366c012802101ba11a4724853b0b861ffc40a404580ce001c18780251c8e008406e81911c7e0e1c0ac8266800f38e40038e4680470fd4419401987c61122007c9491c61001e0068d9b004a0084003800f004638d403380b924a638cc03a8e3f0a76392400c804480eb00346cd80bd07bd008e0038021004a14f429f8e491c7e0c0433c4007800e00346cd80691c7e0fdc4264007801a366c1478021001a366c01280231c6a02e417e92531c66001c03a8e3f0e6202f47214075801a366c01d91f11c82118c022c2211c85008e0228e49004200346cd802505ee)) (q (ReplayFast.packedGroup 6 0x132a3a1c41709b51d060d384da8e7f0d541a988e08e7b16442c18b208e6f41b483384c91f051cc620b857d06d6486a396c36b09b9009e2fa802706e22e3c393c34d18111c969d180f706511c8691484d68e3f11d4281471980c64fb401a40f381e64e4c9d64715829a35b2389c6bb081906560ca812a8e2303f4042425784ae368a387c51f23e51ba66e381751e2d03560b6816b1bb9034e250834a81a30edc28d935d27264c4a060d05d200e14fc827406981560732033c385109d019679583491fe9018e06980d1072e01a403380650e1e030406a86e900c60fdc379d3db1e5d018e033806500c637ac1a48dba81ab01a4033806500c61bcc1a383451b720fdc78f40c181a603441cb80d500ce018c40887110f4a0d4c0c88de901821f4a388d3f70fa64f842618f228e1f03543fe884b069a0d3c3ed93f70f5d035606a87fd10a20e14422834d06a21f6c3b9837909861c3c3c940d581aa21cc4568817070a0d341a887e70f060de4261879b0e1f2034102884e81ab0354034806500c6152c387839d0de6208c40383d71e8e387c7e2816d24921dac13584c309ce2032387c0690dd241341eb88068def05ac6ea46f380ce0194375c347068a3c92374c06700ca196e32d90048d974f6c79783451e3d1b262c085970b951b1628d85490a491b062f79384824f049c714887920f11af67b083491e151ae62049092824f4c240938e1e8d6b422c91c907884df146c2ab826e8d5b162c93d46aba0ba414c2b5902a8367089429841af835e06cc0d88eee835f00040d78e828d5328dc51684ed148919ee7df8f83035e3c0232fc09326990a4e4f0867b1775012e02582250526197a19dc86d02460cea350c08b0e310eee31a86a1077510de04584368d4f0e741d08f2a84ab395c12a8e5b08623d2a141c28325f91a967e78fc50a823e72294d37901b6190a137c7010d621c34294840504de15120efc3d70f31076e9028e2a83a307440ec81d303be3d520e8c6a503a2076c78846a5a8463c2234cc51309291a5e0b681671b611a5676681731b7506960d2836e8cff025499245a997fe31241eb8c2e8abb16a42ae8a008cf72f342768bae8cf3288c6a6466b89ca138c65b4667809e135a0ebc1d703c23c5a331c05d00be3c9232fc081018e098232dc3491e6d04ae09581cc824b243c488890b12061b0447f410d8f0e406201fc03f01ca0b0408681b30249195e04682e72269190e082849c8c7702340448e9a8c73039c0708e808c63123c314c5dd088e03dc3104625855a15e2310c44725e2110a30dd0d927c61002304c54b0a363bb209bc5ef026d17b62c48c228bb311fc2e845c9863631a2119c6570465170e7ae8e87035e39ca2d9c481269516be85485768b5b18c43ce8a2902362eaa2d4c55d0c41168e86b877a8adf0384937456181ce038a2afd1af0e4915761c1838113fd10e677586ef0be20ecc23d92150a2206d421c455b8ab63e9c2e18fca8ab717242e08fac8a8f468c9539413089514161028a4c89fb123c2ee438f871e4b8a27cce7d17a913d64b4858912d90e961d28a4303fe266a279c8c709d7081c50544cfa12a099c185857886773b2419d44b59a162f4a252c7c70f99127e2c49434890f129427684b888e70e24863446b8b1a2d2a0eec54f03b90ba617488ae824f0fcc093446588265102228c589093d03ee08280fa889f03f441c444d83061d32005c10500151116237933883db022473241ab83da06aa21bc45d1b3d10ae2fb8d24884b16345df43e58b0628ea1f0c113110d0f7e2fb910c87bb164498d43db995a33042738cb8878b15dc2be8473264502de0b6834904f244ec05b91b4875f135486243ab860e15d490043a5840e4e7a1cfcf31211d0c8624a8d908607139c95e42f58bde48b213fc32105ea2f442f7839f06ea4cdc38e8bdf0eae0c0c13f8bc886430e7c17a8bd10b220c8217ac3a517ba0bd41818bc909822e9c5da852f07624364367868317bd0d862a98360874b0e7c1ba933706062f241d2892706f62bcc2c684c1174e17c438e8bdf0eae09fa1d2c32117160c0c5e4820709021444379860f2132153c5eb439f93ce0c0c5e48bb517be2db41cac4e7168a0e3e40c80f4871b1d14344941a870f139495e42a98b360aa21b6c58b24ed0d9e8f78d6880f307ac03c436187ae4f921aec6cf02ce12b21a5c5f1242d0c861bd8af285e70edc179935c860b17bc2a5851b0b1e4324776430389860bd6493835116d90bce9c9852485db08e429940bf817e43b2175c51b0a96150a16bc55304a2403a167c47519c5005e00b8ce2858b022402d80e11b9103ee23480fa857f027484e82ce857b17bc2f88ca2857715f42bb83070b750aa639485ca80e7166c03942a7932a177214ac0572895026604c87b11ca10a2657c8289069a2b9a144c29502322be4144834f14b50a2658a828906e24fdc5878b1d004e0ccc58b8b1f0942146c2f640158446005214ac4bf0a622c7409c88fd0276272408c82891636080458b8371161e17ec14a8b19054e193c0db818909b2138493a85830b1e2c8490d8b12854f0a2437c85fd21fa160c2c784e1164248445894295a1f61fa49fe42898bde2c742f98ae70be22c54144824314b6130412942898bde14c458e42878bea44aa140ce790af109fe5da8b7903cb0e0c302419183ca0642138d07b1952) (ReplayFast.packedGroup 6 0xca20d4c00f0cf20e441098c7d035222fc73488c711ae23444ae83150aaa0bd2511c32928751a9e0b586a694373cdc0b58fb68aff0fa49b3857e9433106c98145739362437414f40b58ae602d250bc2b3135d284e20d9418882b10542be490f8bde17c4687488d8b2e22323b2ca4909b119e633c858d0b16162459246798cf22d3c2c98cf48cf3163c2c88b2a8ae719e405c85490ae61d9205cc0b91a82138c6994679920e152433c49078172354247dca07121d22fe47c88bf11f6241c482825b1221281e2c685911349280e7a083ed1e8d27e66678cd519b644e466e455f804e0ee464d8c630abe2fda4f5cc6f182633cc592927d19ed261e4c38b4e93cf311c63f8d49168648346a64987930e31524e4c9c919b5261e6b08d0f1aba49f464246f7930e1bda4f0c9a5076e25ea4efc4b127ad26762648e248eeb3f241fa8fc4892317742eb849109160c348d0877501b9259e4ce896707e20fec824499da082380c1fa903c932b4a8c15d40a5814a1272411d0a71045259e70283ed1c111c4e389862a92bb25744ce847d12cd15fe1f1857e92b30f6c27d89590c8211fc5ff46f7a5ba1bdc0b592d71b7d256e06a89e10f3d0f7e1ef895a8f531ea44ca495d88f612044b642558e8209544ef8bf7140632349368c8e92b32fdc64d8c6313be498a24fc95d12b2257c2cd849e8f3f1e7c6f6853b1bed278606a817502da3c4c29f8f0e93bf326c64884ed191d15fe91c857e928b38ac13c9018893f25144ab892f12ba127c4af49af800e15e2183c307056520a602b83d08f3f14f43cf47c7959e2adc4148ade8dd30f6c32040d581aa1ba2335c9af0b1a24320a0c031003e05021edc7c707b619ac66549d99992276450947a9a2fa277a1efc3df12b9049e3d48126930f05b44c38dbc8def1bdc6de498787f60fc47a1494782e605b476745d18902174205dc0c900fd02d605d80b487bf256447e83df12ad01c64c38909134201c44a3471798ea0a9459740718e2e01c24efccd719bd1c7e9e5871e816b34a46aa84ed016927666338cdf180e096c65f40bb9a8e02ec05a49c999be32a46038c6724fa2c8a4e2c0db227d17465ab85d0935326a462c814d1a61266e68991391a35266665a8ca719ba1f2c663429580ae0a5401881409297322c3a2909b2702312c6a78c811296354a4cbc5f10e761c041db85250bce27924caceb719b9261e4d2870f134117361cd85cc92a716642d08c5a92970e249a84949877e0924298489391262692493cce108fe341a45dd0c5009d22de6148c2517ca498461548b39aba355c9668d5e9163344c6728609194d1b2624086c88ed707ec50c411f8ed6047c4ee48af848614da456c15f282e079c28c48ab98aa3144629870f18611b162c486c4850700ec141405b80b6440a03ac0e500e9086607482188a5b0a3c296421f803a087a454c5f31389229e4cb88d1040e28fa3f5c6cf0fd522968268e0d07e24112450c3b7076a258244fc4a50b221ef22dcc3b7076a31aa036c06d1851126e24d85b8913316644e6489393462d444d3488f9a3631e49688b3680db346468e8b3500da31da196c2dd065922362cc8d5a8b7311a42dc40ab86160b8c133801d0155221e2b986788fa3067c26e44db809e136a3e0c7c10fa122163d6829e8dcf3b5483986e71ea102e605c84e51a4d220e150829f279216da361c6c3160a160c58446c38b0e1644629460d8d86183243ec5f510f922062fa85f718bd21f62fb8a548e7b1cf458e8587199d1ea63d492c91c220fe470d47659a7e138c697419b83361d9243cc385155121ce2f184a890e329fc3014869833a1372430c3710721217e064832890a3217c42847538ea6273242fc5810b1a2d4a42dc9af0b0e243a42bc245047200d242ac4ed21cd21466b1858716a9126e06380db093521361078518909716c4951484584c2454c60b45eb894612845d685eb0946128419d8a2a908750440ff8205133121065a3804e9073309c87c4021804220ca41bc083254e14da419c035077f0efc297482f89c63542414cb591581209e8588823a3be1752410c4910916037240dc0c901b2085240bc4930bb920562508b3c8d0b287424786850c6120463d980dd09221772406c7cb21c6213c08c814b257d202e3fb8620900f0e7428646798cf234da3ffc03308391ff69f3857a8fef031461a47f3840a26ea3f8c0e723d51fb698387568fd70ec486c47d3827a1f4a3f4c5030fcf07c426e47db8bea4eaa15fc593057d1f4e09880348f9b162c76b425b87124f34272818b04b50da62c883688f8f0f6c27284ed195d0a0615182808eab1d54a0f8cd08b9317241c0831b18111cfe2f7926688631cfc5368357122d03c608b80f1006910a606390ba84af079c0af420f81920364107425584aa05b412b8855085210c46d3433986722d741a8891685370a748e4829a8f730a7414d804d2391047e3b5811e815f03dc057467f869a2be2031c0630cfd197e031865e878b018c1e242a780c60a9a3d9c0631435041e03181068f63018c89347af80c64faa105c06304151e96031937e8f3b018c842479b80c6461a3c9c06324791e0e03191ca8f03018c8cd477780c6430a124c0630491037603180dc806b018c01a47178e2e1c223b9c35115011dae091811d122d1d861dc894c8eab16442c48b228ea30ee450144cb8b22))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d20d4c5c90a3a129205ac3910982084c0ae80b503510ef61bb8087048619e41bc80b1092a090411b833d045a0dc41c883bd09660f4c50085430e8a1c7484d86ef0afe1de42fc8789142e284c4e580d70eca06242af43d38cf2172425287c114520f4c16f85250bea17ec3818c7318f61b549d643bda82a1e9454e4087810e0cfa0aac44b08921a7c07f87b08177206c9c44087a7ee0f7c1b88c8b077a046405d839106ee0de40dd86a3010e0ec4414846502aa17f421687350da212b425184a11a4634849c28d1e810f10ac05d837706f2021c32c807b08964e94224408786e20ef41ef8c8b06ee06ec351811901760e4437b8443049e102415e87a91332021c2fc46f786f20ddc21581350176004422484630c860a82351c5c9094a28a44cb82de88570ef426243df877a02ec1b8837706f21314215865900f64fc420a83de885702ec1b8837906ee0ef437b82992746285c215803307bf4fdc41443bd81760dc41c8837706f204e490c813d0426044438a83bd0e2e28dc1ef84b1042604441c88a37049e1a7c7ab93b7029213644aa43bd8cb24ccc03f86ff088e031406487f7077a052435147178b9204441098a1a8e2b1bdc14d4709a74610aa37fc6592666112a37bd0950af20c2c4d7442b977a0ca4082844a817702ec19f42298aba17240b281df0f8102ee11485b506ee4fdc33c849506e20e4408c80bb07961c5c2a186f71392266414485f90f521dfc21546f786e24fdc08c80bb0e2e0f2c1bb8495072213140c1824f92ce0fa41f380db019200cc51140bb845216d49fb837107220ddc1bc81390426044412780bb0f521dc41ef40bb849e0de409c849506e20e444ef80bb00661bfa05dc3790272277c127813d092a0dc41c88779090a02ec1f4424f86ee4fdc1b885c9145212943e08229191604e409e816507ae1ef459f87090a361514127829a845308a419f45438bde249c487422986ee4fdc33c8543004e08a415e87350da21e2408c834a8a874fdc11483cb06e20de41bb8543092a0e4426286f700660f9c0c189668def4fdc11483cb06f20dc41bb8543092a0e442bf877884530dc41bc837727ee150c24a8391027204f41098111114e1bdc24f8a3712a201fc06380c50fee26bc0a484d9142e08a44ac89d88def125437b8033235a1bfe1f387788def04f409c92830afe285c3e980c701b6286403f899512cd150e19f85c902ca1f041eb84a50a3617bc51487bd0cf2125408c8717027204f41098111001e1c5459f87350e121bfc2a192470b2a0ec42bb83e30dee01fc06380c501921fdc50b814909b21ffa579c3fd07fe4102577cf1106923e6245bc8b71f9d1a5e2aa854b13551a5634b869482db3ce40b68e0e858740847ef82c31d51254e5278a4314460c2c14c48b782d63d3a447c0d31a562ce4696924f1a5d21fe82e904f07ee383a2e7c3a10b9d181e63a8d111a1a21fc59745fd872210b40dd86070adb254c68a937680db322c2b6871d0bfa1d5c349806d111e2d4445b4ad78a7a14ec7ff477fa08e148c7f347798efe1de481e83f920911dfe826877f20ad181e645871d0bfa1d5c349888f1136181a20ac15508292b3e6418381189d2a7615d80db142d293e06380c90b75290e1808328933738340ba8fb6911f223c615442d8bde10b20b2cbe702c9117622e807492a734749b08d1a920f254c62c48b18bea44c205cc0b9120d0b4e16983ff258238722fccccd19a2334c1438c00899717d42fc8c448773132c64a859316390d2e01384af0696128464783b919611e2615e8ca5195232ac1438bf88ec70414194471b9c1a415c1fa904c8e2f12943b182df0b921f0451485ef076e491c38186ff0daa12b42f187348adb266c68c42df85be0e0c1c28be48a3b227c3e08a290f1110b62f88d810e2e3432138c5b5079617bc39d871b0a3a1ea44fc8eb5208e15b465e842d04e2152464b451d8bde1cd437f8a4310ea14745278d4f116210e467c49278be2249c6c54a1394260f6c86344858542121414e43d38b9212943e083d31452149252ac3db1986334c600838f1419284e4ec8ccb07b64c7c64d4a018bea17ec6b58a0118e6027458843078afa0c1c2bb4419a1da284ca0c84192659292603d92ae8fb316443ec48bf801e0e4410984fb130222fc7da9029054a0e92453c213114d02d627d80b4948b035c17a8884914f17bc4538d768e2b084c2fa85fb2802059438a8bf494771624143483f81ae03145114831a05640dc1608eb28f13146c2934501872249c4280477f87da41123bcc3f307de41023b8cfb902d63ce23b7cced070a303227ac4f50b16163c4d247638b12163c60c8cfd071231c2038c98300e226922dcc3910b920af451d45258a36149430483b70b720e0460543d38e020f4a280d259019e032c10985010ec628dc03e92651062495c41f47638ede1dfc3c487710ec6096c3bc4a438bde149c2aa873b04e21c042954a3f894a28a48654a1b801e28a406a49519e6605ac7d940b5943602d44a849559302382c82183f12095254679a816b1f690e561c882130b9228dc4a8892f12aa257c1ca88c690bf036c42f4a3b893e28de51b817502d636ea51bcf1102da374a279c21309e528a63e0854b0949149e2f7852694130fac8ef83e301b61ff2279ca0909e63ed2509c0311425257627d807d016a035217ac0d7018a) (ReplayFast.packedGroup 6 0xc8c89b82911ff608dc3ce81a302e203c41ca88c7271639a2078c391084e129c25f8213021208cc28090ed036a03c412192f90f02111a121c391048610ec2be84d7117e2604320892c8487175431082d308de26041de8ce284673bf4759861f1f6d06d69c59417036a39a44c088d311a2152c82c4171842601c44cd938b282e06d473484f303be3bec0b88fb483bf02e42a588871499068e2ae85c90f82286c0b2938b03bd05ce0b981711ba504f60b68007016a04f41e58af10486121209ec00702da02d4441837706f24a1402b8371072204f48d69415090a4e843d79419034615f425f815d04260e541e68a1b117e39a4462413d84860f2409e416d800e22bc02b837706f20dc413484b3067e13142228131035205b4247844b226e13f20b6c22d072202c4500816c8353445485c881682db16fc0d4820f057a0ee40b68ef71c063aa40b985631396253a0b6c23302da1a549c588ad0a2e39a2119ca050ea22832107c20f1c060fdc81e420f87fa0fbc70241a9a08a3bf44528e0d02e605b64a7876112ad04c61e785c8807738347db8fe520560a0c01d8ee50466184a02bc13100ae0cf40038379027a12c414a413d93a64f1a098c379026208d419e80070fc61d342424131897e05b4003833d0fc60de4109813d026214dc1b8839100fe0a84242803302ba0f9c1ca81271436174c452887f03520e94a0085a1108506a67d783fd1ba505b61bc813d06ee001c19e87e301520dc414d807f212a0a8424285790afa03ec01985b107c6112c093841d036a0e520a0c24304820f2c1e883ad0c6102d602690ab100601fa04cc5910b122d22038c07102e205ac76640719dd2059c788406d9df63ed47bd862f1c15001e1b8839100da001c2e4807127ee05042da87a9049e3bfc26184bf013202d20a0c1a927ee0ddc1b884bf067e090414c407186e2001c036837727ee01c419e8237097e17241c884c3016a05042da87a91dfe026604c816723823ce20a0c141060e44520a0c0b50b920e441e98694816b0af424f40999c1e05b40b981111dfd01c603693f706e2001c2e4839106ee0de426184bf00e2470419f8659057a0a2411a804902fe01fc24f80c701fa0acc744809902d63e82038c06d097e130c9fb800706ee0de41b8833f057a17241c88235022220fc0a4814100e202d424f41418b72145426c40718222050415e85c90722127c51b81c50a2a083c225841d04a9001e036837107220ddc1bc8007045a0cf411b8243048209c41ef82b9079e10b4215921307960f4401883ad07620f3c1c884c302ba01c432c90ab088d01c60dd85b5191621fc34a856d139601c2215c37106f20ddc003824304e201b41e78391098611143bc842b087d11168db8f57109a0fa221fc371000e090c1ef806d09860de41bb8271079e09041c887790022144c21f80b500e21a5c452443fa71605740af84d90062275ca0e43df86e20e440038377046e15fc121824104e20a6403683cf0ef2130c1ef842b81fe44521efc3710722001c1bb82370afe090c1208271053201b41e7877909860f4c05a88a50d2e26842a789a487a729140af429987a60f2a138c4bf00d9001e19f806d000e4fdc127c379097e20a4261814080e301c44d141a9a7ee0ddc1b884bf04e20f2a003c33f000e01b41b8837706f212fc127865902a605fc0d48298849f01b41bc84bf098608d42424007867e01b49fb837107220ddc1bc84bf079e001c1278153053305fc0248519098601fc981914e849f054c1f18778800f0f3c1c8824f000e0f7c2bd909f27ce0bec14c43df88d20aea003c391079e093c003846307bd1066503858912110f7e2bc83df213e1264082829887bf15e484f870905310f3e25287c114520b7c44f816505e7146c179400792a61114003825d045509c620a8828836b4e2ca0b84d88353112c28c818302822d1a05ac517146d021e7d883a1206501b61b8839106ee0de4043822d067a08dc1218241016a06a415c8271036a10b41ef83cf0376322c4e5806c87bf0e4421685b50376322c4c385f913ce1cec38e938109021c3430787570b9e223445988aa879f06d40dd8c8b0e761c7403687010eae0edc4e487a9246e180c66c4271a1da12cc1f383b104e213041c888a70376322c39d871d0e1a1d5c1e785f911560d4444943cf8722229c645873b0e0214ac42c851b1ac60e944a589f8835302d40438241048608dc1bb837906e206a41e783d3882a0f421e7c22d079e009c15e87550bf21cec38083d3251a004486d43d393b248dc5078c65180632ec66c825b19890f3e11681b50afe0e443bc801127e20c1e0638a16836b172425287c105be227c43a83b7147e1c0c2f186d5147106a61b88377010e08dc05a857f145e0904121833d045a0e441bc90ed09661e741d8827109820ef410984fb03520c1c1ed84f3087e3bec7da81b51d6106a627d857f060e285c21d80c701ae06a488a815f12ba26021dec417242221a49db880a84e315742e484a50f8228a444f887509821c0c0b28213001e1acc1eb84051d964e2c0af8799018a02a20d4d05520960fcc82c40b5810e090c11b822d06e20e441bb8379092a02c433c83bd19160ae42da81a9016a0f2c2a18271130e17e44f38607090227ac1d99040816b0dc41bc8377010e08b412183bd19160cf412080b1035212cc1e794150832)) (q (ReplayFast.packedGroup 6 0xfa491c82bc8d470c4c15f46a1861a175a241c0b907ae0f6a03bc59b09420f5c86c90e70c361b4c36684f109061ac4386909b0db2101403b935126de12f20d7c1af1eb606bc92e8ede87a713941e9469b824616e22bfc3b313f515ee2bd83530afd1a3607e87488cf302a40288530824b049447e4659a36e02c61f184d6815f196405780b105410f1e4e983c7106519ae41084468cc728949f789788c6718cc39c44398b2610e2317c59308f612b2169c2d3263918b64e7875d03c9179e6a186df0bcd189e6c28d828c3f36246c3922c8833153c20c45f989ce17e2303c4e70c0d18762f885f316fd184e909852e8c0f142c40c937c8bfb166c31345f9939e4b1c2f3c75d0dba1bc422245e389c24ea414945e18be629da2e9ca4d17aa048c68845cf8be217cc5d1427384e640ea2e6c1070ba916e63e5839d21e509be9ae83d704dd1196232935c8a5b0edc913852c8b4f27942f3873e8a5b1abc29684068aff0d5c492457b91de0d5453c443f8bde10fa2afd35d04df09bc369434b8bea0d2a244c5890b22299a208c0c90822122431045439316257c4d9897d01a226b2295c5f5026114961db84488a470d545ec45018a96140228ec54b252221744bc45158b1210b21cfc3b5073e1822158c6fb0dfa426c39582b088bf164422f450189422752235c72908d513ce2a589968263162409844cd89020c0a256c5f52511128e3f689cc893f03ac2d3866088cb1b34367909b0dde111222fc2310a4d10ae37787570889106621586c8814b4a3420c80a521b51176028801088af17d42cd926a88930f5c27390e6831306243a1444589ce201c30242b18b360ac2221c4e70bea2e649d5443f939617842f184cd0a5510b62fa859b0ea510ae383870e85bb0b7414e42b18b9a4d42148ca4f1485068e0d1810705620a442bb4063a42236b4012921b0fee07c4031413da422105c09e442181ae03642de441b8202197a09ec13d0aed0ef69d483bc8833036c20887fd082211a4221424f8b22093a20ace950a823af21efd04d0a824012164c5ef0b2208c416442d9891e105c22382d900490f4e2738a2a87a3001c5c742838a360a0a1e7c5fb0d8103462aa80d0877b397438c41d983b21a8215cc59b0d590a6e15c829a87731f743ec87d4874f1e9426b4395872a33b21d2c57d109615e2183c6cf060d0e56675926118d909c6138858d0b162bea1a5c5fb1535028e051856e865b05942e483d70f810c1e439871c857b4e642ed42b98b1e164452e428185020d7a14dca650b262aaa14cc85b0b0219aa14ac3e323be15ea148c41101b90a26028832c850709442a68849262d09c65858593183109562c6858914c9093e1178526848706cc1314241820a125a11bc417245d08ce1a78936826315544cb4099813204c210dc58d0e5d083e391873483bf1a3484b41b79cd63b6c00041b5864618820d1c1070af105d614885d682e7105401a4171806a106c2be413d88ea0aea03ac075212d04c66a5858d168504a60ff81b681f7106447d40f18c5a2b3a03ac2a30049015e2f794388077383482283fb20ad006606d8266800f015c2618006802b48e47ab85d4800f04f4003837107220ddc1bc93f7026200ec19f801519164e5421680190e7a01d485c85d70bba165423b924d19964d2c50a407586ee4fdc00a80190e7a0de409e837100ae04c41c8800700760cfc9ca842d19160904116833511060c3c18e8323226e03c403a83b107a2119452a83db13961d3c65540758e3a1a6c224844b0f6210840c391e703ea136403a40f1834616542ea8497184e4a3c41c84630e82069c03ac3db00d900661b8800700760cfc1bb8015272a09041bc93f7027a015c09885bf072209a400c865901e242e4025818502fa109c2eb85dd247211a40b885bd00c2035c9db80fb07de05cc1e883ad08ca069c73481d103be40a48288eb1206a115c03a40fba0b2075c07d401986e2001c01d833f06ee00549ca824106f24fdc09e80570262058c1c882690252220c18e8323052244dc0ba801924260f441d68465088e01042e9882110fe073c0da820f15ae02e2107d04b07ee382a0dad04d20563834759900508be0bbc1624019803205020bac3cb028246c491c85d48283083c4524015800e00ec19f8241046e0dc41bc837727ee04f402b8131072209a40a0805325064cac050829905aa099c2bc859502ea068c012841507b600d48218efb2096400c81490590212010c1d3853f0029068e15e802707721cd492686d11956334c64d93ad196d05d62df82690ef200442e9888300f603c40c2817d0f62109c0e780fb02e20fbc0b9cef71d523cb47d78ffd069218720b8cef91f623cbc75586f30c3903ee826902b1d6640dc331845d20b100ee1b8837906ee4fdc09e80570262001c0b18391066a09a408c833d026a06040c187e3090a220c14e80a90066086c10f9095104600ec1078027057a0a2416180fb0af21cf40b8888f194505c6291877f1fc23e546f0853b08be1fc207dc2bd004e165407d844b07721cd492686d1069632aa0b6c9d3090905061f18a0900664caa09ec4c100ad04a692c802d030d03c685c8a48816b05cc6d881751dd1015e0b68057000e0ddc1bc80b5098a050419f404d809a04a205ac00700ae4fdc09e816d06e20e441bb837921da12fc05a88270426220c280833f063a) (ReplayFast.packedGroup 6 0x4b146d940df897e0fa406281c701bd03f638d870f20920fdc70440df8a320f3451b84e1023205943e082df0b92128496392d5024d031625f83e9035a141c8e0812502fe1d3488b8519018e031406f80fd229e001c2ee85bb072e131c1ba9409008600bc084819704ce063c353855b0a461a9414a853d0a763e6a0c7c1d1083e156c10486550ca618dc31f818f0d7904968e091a3097e0fa41ba8391083a0ec48d2837906f6146497781cd09c2031c07e914f0bba16ec26a844700864f9c578826706ba107c00781251062153c3aac9250d3b0d3449e435d872201c40b287c105be128496383d70db60d747a4441da3820fa41bc852f06721ae40b3c41d0ef2059c3e084a50a961a7235cc391001e1de234eced31e0e3c141f68f01234a0dd4778839102d6003c77e441f883e25021d5c3ab069a1a7225ac4b50a9e1f8234ec54b0aaa316a1d1c91312560e1435c848f143a13f42ca830f25961d7c34e82cf0ed60e8a35cc91312562474490940f168a0e3c3ab88c10d161b8c1ba837b122a23dc84b92d1054609fc012857d0d72247a3a9ca5309891ce685687388ea34e648ad879a849b00cc00f824c8e8b318462e859718bd1d0e53c834d151d147e1ba8390825f34f409742178a3e168410b42a598420d341a78ba1000e2aca0bac5b7061605d210bc587054a0ccc10b447588ea4d7a3a0c7e909f51cf62ba90a08e731774397d0b90a611bee02087e7276d0b3e2ea8053059d1bd628b84b30989196e0d9915282570d34538411f8256131208dc11f129e281408d8b7e84b313940c58258855b0ab44d7418d831a4f32312c8ed06a22a320f2cacd15b22afc27381e50eba1bd42858481154507960f28373152d187649a834f11cd173e073865080e7260c4c2896312e226241db847d00e5154643c8a80886b4dc45c7442d89ce4aec4e6441f869a24a220ec41d083e280c7a6441f87de0fcc79f441d9e8e3d0c1fc8f3a81574254055825e877b17bc2e743ad9752153c5bf43ab8aaa152c5ec419d833a0eac1fb83f31bb10eae7e083ff1bad0a567e583f31f8d09d6375865a82b715dc13f4043849209d40ad85f306720d342618c0917fe0a540b88c030b36010c2c5842c808730045fb804314a62fe214ac15b069a0ce42618bff181217cc1d6415b852a2e1c0ad8589171e0ce426183ab17090a5619c829509862e1214acb5d069e29b419c8b8f070a05c4273829528622b9a14ac58d0e9e130430e427584ea0a5460443ad8b120eae2218170852b09d40038a8104920ddc14a855118050c6e2f88442852b09d41248af91806166c2358371063509d60038351069e238413a84c3154109d6003834f15520d3c0038aa504920e14966875f0d3a0ddc52d93d3040a0de44db4249980e09241a68b8c8493001c553834f180d05c612481711701085e1c4821684930d345fd419f8aee18942bc85d50a62043c29780530bae118c854915f0f66067c26c4171800e2a7c1a78bfa82b717bc2f98b86825f244c1a788dc8203368474d83f51d3900e604b803927220404211841d019203642e64101807204042ee411587ae09d2080d2290a6204bc20d92f9272200e404b843502024ed41b9819f049200d442b852f009e089c3468295274643a408a84c102b50456258811502e20b4c26083cd281d06763ba8ddc82e3061c69e411589820ce2080c53124a604bc20d92f90072025c2ea89c708de16f429791932172271c7fd8435075605c41de9087033a045406e87b30202061c1e6800f075a1c6c153870f065e3eca1d6c25311c10eae85c89c705b608e411d90e922b64a5c2608891079a0ce41698d3d281d04be09784d8854f09ec1478dea825f13542988039138e175416d83ab012e106c29783ad0df6107c062836f054e0a24192837d10ae073409792288d7b003c78586bd02a11bee16d80070fee0c9220fc46d0a06106e01c85dd0baa271c237852f25460eb420f841b00a6136220dc4d508361462146c36f06f900e62978225097e00e213ecffb0bad09de539834d150d0896397853104ee089426742778e5e14bc23192a30072014c26c8497020a03fc88f863d1122221413b84b109821ce213bc4d9112212c426083cd1bd21bec475427584fa09d470f82771bd909d61468275201d09f681c8dff04fa3fda39cc6411bd20f3446f472f8b5614ba394ceb51c1e158c82e471586f20ddc5ca465782c607ec2f4911700e117a60af815d018a475a15bc375056d128e83690450bfe41ba1ecc375272901661ba822705663fec02c939487771c541f783fd1bad083e2c4820e850317a414040e58ebe0792021c4a109ce2734251915d0eae1d643ae86cf0dba1bd443384b90a1a010c39c83d90775029e2ac93ce814b039432b4023882e008c1ba80a701491c6606b87188e47267c1c289388e330314195403b80762bcc70483f91c051c5e53f933a8e2b3eec1fb8dd48e1f0ffc1f98e048e130d4452c440b920a23fc205890c8e0f49fc88f46ff8f820b7c0b284a507ae0edc2a5906283bb1bfc2ac81dd0aae3562381c5ef0be22ad237fc1dd03c62b7237dc8f509ce239a31ec0c70c791bde2ea91cf0bb913ae0ff84ea835f36740d783f50f31040e1f483e70192040a364c95f135a0f5c4c546b388d216ea357c02f00360932356c71d0855156e2ad8fc91f9e17147d542bd9eae))) (q (q (ReplayFast.packedGroup 6 0x8140078834803f139c25085f50be24eac06984ad0e9622c43a781d501de1b7c22a82f9021612ea006c4c50003007c00084bf128624d44978933127a0f5c250800d21ce436403b84e109da13c436986cd128224dc358870d0db212f401d893b0a96146c175861b080a127c2a2403b89ae14bc914843b22b24844671400d87620edc297893a8003007c0068001097e236446688c71196234c1eb803b00fa234428e83b711aa439c27084ed2422233a03ec01f001a000401d852f076201f446388d3119a0f5c25f88cb11b201dc87388d709da18c43428417119d00ee00f800d0002231c46988cd07ae12fc46588d911922d041d986d321ce1c0427084ed0c12233c39088d08003007c00084bf007625344b5896f12c6258404280ab271a007c4a683d712c2439c27084ed0e422592055c9690772152c1794085803e12fc000803b12c2258c4b5894d00fa25a41e580d1015625b201dc03b06ee0d3425f801f00e724ac48e8917124a0e8c48d85f5125204c403b938d124500ee00f803b097e1d541a688f70746107c2c69327050e24aa01dc4bf003e003419a8007021a02142fa80730d0a0a6402183710722003c05e8547007602ba05ed4131eae02be2da887f028215b41d889fa80e7001c00f800d08220dc42a383e90722003c0398043027a0aec0a090a901f901ce00384fd091e014c5ca851880030004213801f097e01f41e58073015605c4013894f102a255a055c01501561774093831f0e2102ae00a801f09260dcc1bb8391001e04bc0a0831f035202ac9074073800201f425f8427003e010c03980bd0d3202bc2a189a6815f109ca0e815f1eae11dc02184f50796031424c846309ae02bc27680d507ae17f44f0906081ab25dc4d083b30d2e41b2062c4770086031c07f8105110a1eb46f481dd11de23cc37582a8817b007c213804300e60f2c05e80c5135626944f0899307ae1a5c32c906280e701cc4c540c5817a25ec4d589e113660f5c42a40bd884e11f405e8975134e26841d980778a9e01da05ec8a10d2e41aa057c97f132225cc4c980d1131d01f600f8377286204ba000c427003e000425f8911120623f4480890b16820f5c1d986d321ce1c0427084ed0c122414390890880030034213807d015e001c00f84bf243e003400384bf0286027400085ad0bea046c2c9801f024615fc48e407d810a17d42c9801f069e01f425f86d511ca17c43a54085803e0d3c47a407d897e239c4708b4111c9007e00684bf06a2007c003806906ae2a1c4da8a8f150a2a4c94083d7023a1b3436b86d90c9e4f74243812909c22cb4544406984a62a0200fc35106720d544ed8b6b16c22d8c1eb811d25021b3436b86d90c9e4f7409484e1165a0212006c00d04a605fc081400d803e031c006911501ae057c05e80c50a26145c25f8069079a01f41bc835524624ea41a8808596c62dc42768b6480d3141c0d680bd018a145c28983e9003e0b9406b815f018e003488a8069010a0cd469e869d0a9e107c18e93c9241d0216063911501ae057c0868085124a24f41a7800711dd0216a1682e5035a141c2a9808501da0f5c06e8fc31c3a3d140e980e701aa19842d2900d061641fa086c61d000e2472076c92b000e23d206ec55305ca13c427780d51bae19440768dff06020bf43cf40d5858a173c1dd94251d0102161bc876880d350b406a80dd069e0d3404280070c3a23d4477876700d10376a16876d128624d4034893c810b50b448e892b124a1da4034c3d703b641f47e281d709de173a006c01f01ae057c06380bd018a145c1bc800d1a7a4a1c2bd808508620d3c2a980d5122500361bc801f01ae057c06380bd07d20314289851700d2483c150909506120c2c8d1874d21560b8c1ba85330bae010c06e800d0f7a01c479b904d20b212dc481406986f2007c06b815f017a0fa406285130a2e0bfc17d831d216a0bf402187b90af214cc1ba80dd04ea01a43a28907021a17fc1ef40dd875612d2034d05d116e003a00fc0bd018a144c28b84bf0a3e0de41bd8375024a04140058325065228740ac84d901ba01a424291a30e9a470400f4069803a00bc0a2806881bb0a240e68111246207e401480dc82b302f40628379024a0dec08283290b7e0c94134800b143a0dd425f851f07d2145c049938b0382070c06e8159003e0f3400781670a424dac20d853113a64cd42db8755038e21fc39441c795ae3cdc35583df1351059e1e581410671007e092810500160fa488a807f2156113c29b801d003e0ce4159857908461bfc0388167038e0b0c205903e838f22841f786f31275059e7f28eb3208a414c3558b292055049606f80ff00fe021400e8267241d02f609280bd091a036c064816706560de406f4167817a049424680c901b621944424125817a119c06c84630192468c03f874d2156006c37a81cd06ea135c1c940bd86ea02f201dd2130075040e3b988e0817b02f459880d902be032406d83790bba010c06f810325de059a06fc7ad110a380205ecb3101b2057c06480db01be14648e9800706f6071c85b8015017a46940b38338817b0ce407e8165001e1f0409280bc82cf049c35c9115089a14cc0b340df81b2032406d80cf0eee2192062c51f06ea03141f488ad01be003c07e818f84a623840bfc0070671037e06283e901be02f434a81650f821724092c3d7128e) (ReplayFast.packedGroup 6 0x2a4419983810bf60d6c1bc89c102ea2b4c12485f1087246fc5568ae1067e08dc9178ac90812062c8fd90ef283507561bc89c102ea2b4c1248a6708722ab42f88205076e122493a85e509c2484456441d386a223ca039c0731081071e0be85e88383152c1cf41b5805212420d4c5f1060d06862c585d882ff16341654175898623cc1a88a9082cf05d41bc816682eb29b41a68a8082cf26dc0008167154205c45548551109d059e10281ff1542130c470415b8af20a8c848415987060a020a3c2a71c1a09e48024145818a04f61a68043007600045ff84c118122fe40b886830fd614ba062c0c50cea2e1a062cc01000e0d3c55140b1818a14c203bcbc701622d9c1a78a7500ee50c45e2854b170902c609e82a501622f2c5e6807716ce05145e29431028505162f88a3a827b2f340588bcb16ce4b345c2875b0c1e1d64385859b00ee04f415c8bc517260f0c5d7938306c229d209ec51b0b12166c3ab87590eb61bf4385860f0d8a4b3c1f685ca816302c409e82a5179a2d9c1c28b8500ee0e440a28a7504be1654965875728621b3c5e2935d175d0516134825127fe401209ec13d09822482058c37300ed02be2cd80ae80ef2e140348bcb178e2bb42a78bcd0b3602bc5b3406980d201dc29783b1170a2f1c5b38145175e0f5c1a8892109820a9491480b121cd05160348bcd16ce15dc2ca92cb0eb21b740298b85178e2ebc6a184d7177502c6031829280ef2f1c5c28bc50a96146c5768591179a17d439f83b7054a130403b40af870a11aa034c069179609fc2da8baf179a2f1c2cb8b850a9e0f5c331908109c202c4149406995da09fc2c385f716ce051403484c1179a2f1c5c2821702620dd4057414596ce2bb453a8bc7175e2e141eb8283178a4ffc30982d6815f0a942f887350da21c7436d8baf16824b1c5c980af0525050e09f8a8b069a29d209fc34f06a62d9a098c131027e2dda098c00702622a5209fc34d17d504f60b1806882630d3c5f541298252294452341298a96153c5254125882a3b1a08ecfc51f7e0fc46ee411b8b3210b2039c02511750036492892b122e0034494807312421204303891c80e712fc08d892500e624640068929122e11f42c5932708ae24aa08dc00d1252245c2a78924801b00341d18919023612fc490411b9256245c213811b124611ec48e842d060624942ca837f0b4200e40ad411b923224942a5839f1239045685591150a6d0436086845908c241d2086d07108b641fa085c1751089040e74281031d01038631c80e701c23a14081c4b71c9903be67d85d481db1f040b28717022a172206ec39102e2059407e40d1819a033c2de400189860002062c27d0af100961b887310cce00941ba80d1018a177489b8446818b034406280ec81a30314012837306e20dd4057873121fe103c1d780ef008a0a32062c373004a0dd41b880af0e6243fc31880c5075e013a062c371091e1cc426d84f719c502be39880dd01a200941b98371015e09341d7840f018a03be11380aa81a303741b9863101a203b6245874081bb0dc433340af815e39749da83c6815f0dcc0128239015649c41e381a109ba0dbc20781f70f661a8440840258a6202bc01280dd06e2013c20983af24e203b41b791730f06175a076c0af004a03741b8804f08260ebc2ea917306dd03763e880dd091e4edc26b40dd86e60dd431440d585e23fd2068c1b50bb90316027809706de07dc3d984750bad02be1b5872d082e103c0579195143902be3968417081e338c1b983750e5a105c20980c5081e10f421d90a701560abc017801d21ba02548ca80af0bad03161b8804e815f11dc27087930f060dc40578147098204fa057c4b3077a02bc73486e70f320d1444086c3269616a2057c60d015e21f438e912f0db6287c51692c7148102be013912f141502ae15a89b1268901a600089d100d201de000803b06a22482034c03b0002001ca1983510077000401d806913a22d9c1ab8007151501a601d8069015601dc05785f506aa0d5c0628ae5167e10ac5b140c58bde17d40038a590b221ab403e407780ee001c1ab8624815f00ec057835506ae01f2057c0af007602ac273820706ae1434376909b139a165412f8377250d02be05580af007502f61b88bf2815f0d541ab80af000e17bc5b7851516d502be2f78a8f0a2a2a42055c085007502762f885f316c101a6034803b010a0de41038355013a213c5b1409d87060dd45ad408586aa0d5c5b88007152501f65b18007150d01a601d8001042601f4103835506ae01a45b88b5f16c62d7494385f509ce11ec2168595010a18bc3e68ae504be2dba042cd791af6309c9db406980760d5c103807d0002084c0038377136a2a0c5498a59150e01a404e862f08f60d9c6bc407d94a6003203bc35516d100ee0008939128624d4273892f007624ec03b89410902114449e407780ee24fc01d893b125e250c0008939126a139c029893d002a09aa03bc03b127624bc4a18935000224e4273893d0a96198a01dc00d0076294c498403b925e250c0008939126a139c01d847b164e10b437786ed0b2a1afc84d8077127e14bc2bb83b1081210ca03bca25127900ee49a8943007624ec006800100ee24fc2c28753126101de49c892f14a624c423d858b085a0c0c4a0859506fe175411285768077000449c84e70b2223e41bd88c306e6)) (q (ReplayFast.packedGroup 6 0x227403485a1112900ce044808d0c761504746829522a23a62004c00506f6022484f873d0732002415b822701ae065c0b083e30f0a070c1158033052a3a3c2a08eaa80673ad475f8e5f096e0592004c00503860dec39e800900661754002839901123ac47628ec104a21704761403380120dec39e909f011203e43c283e3045500261bd8005001202c40f6803307321cf424a8dad03560a0c1f1828c80670dec39e80890f0a175c231873d213e4e8408280330f36064c10e9443024a14f429d8e9083db0dec39e85d5016200241bd80050116023415481ed064e001c15a87850b361f3c41e82990fe907b61bd82a9073202240f68509042e17140df8e7a842f0ad415441ed81123a9475785ff04a20c543e740b183860012004c00501120dec15780090e7a070c3c283e3042e3b1a004c73d213e3a5c0de80f91f3e142480b400586f607b439e837b03da427c045808901620adc1ec80c70f0a0f8c11b800504d60ae42a080091cc50016884808b011239d47bf82a7000a093c29a84e704f90ae688493a7213e022c13585411eca3d7c7b085c50bfe176c45c426ba212022c0478089011a39b47bb80050bfe14d413542379f263d9c2a08f8681630dec0458089011a02c47388f9301f23e3c2ea87251eea171445c8363107502c60f6837b213e022c04480b1046e4e8400e87850572398c73a853d1ce50ae621e922a846f022c044823701f2399c1d08e6081f3118c07c4237811602240e4878507c6398c73a85411cd902c61bd808b011202c473785d50e4a3dcc1d081c91eb501a61bd806881630dec11b8069855202c40344237846e175415ac8b909ce21da11bc47f046e1f0c3e78dad09ca1f1211bc089011a05fc336866f213608dc6d6886308560e52154c08b0112023415441ed811602347b782b503d90aa644e81310f92225c911920902fd07b62bc81ec80d3022c044808d113a04c43e4888b24461a3c338817f07ba225c1bc806883db02340458f7103da227444a85a10f0907b6045808d03da0dec00482a91ed90ad6045808d1ede11bc2ca81ed011602340e48f53055e14247b680f9887a03e424b42af8116023444e8d0502610aa628481c91ea50a9e045808f011a227409887c9112a488c2c392690ae10a662c68d00852b17fc41e838110490a360448eb11d56395425b886f10f6139443542838bfe093c44e84e311110a061a6876c84fb023c046826b91464d2445a425191720e0c41d424f90f60e0c4154243869a01da11bc08b011a1a2411b8889244620b211bc68921d6022c047808d09a2134c363883c84573a4c76285411d75089e9c7939707250896101800c842f022429e853f1d7e15d431d4209974a001c55b420386a2080a103cc611872313c20c8c5e8407058c01d40cda0021e3204bc095012e033406783648403146c2a6824e82371aa4273811a83fb031c8b141e583ca2b6a00cc3e707d200cc00c41df96d2048c4fb41d98a92152c12441ad8bde178208dc4e3147901e64df820515a101ce1bc821280c3139c2fa811b06da046c213858b08fe10b42cf859d0a0e139c0ef85bf040e13ec92584c700e6080410181fd00c201142818d8b03e207d41c48d7503b235ca030c46d08e2363c6c6808f00c20ea438940738a0e081c27d84c70236109c2df924b0bbe162c23f842d0b3e167427381df035a143c6bc86ef0de21bb410680790c8e1afc36e909b08da11c40b191ff218e11cc6c78d8d071601841d4840d0d6e1aec31b862b00e6446c25d42078236109c23f850709ce16fc19041df8b7e15942cc88b103be492c38f8d9483bf365c24d8d9083bb0d3461e411b83ba16fc27381df0712010c2408175023610b428585950dde1b8c8aa8c3f1b5a31620efc5bf0606120402141dd8b7e010c240817506060e2460a41cb85c2072a0d0c34d007502fe28d845e81370c5c0d040738136080c0dc4013817e48841e180732532004a0edc00d000e07520ebc31f09f90756943814d86f223bc47a88df03aa239c0c5814d11d907560c588ed027216240e988e50bde23d42fa874b0daa059c9ae88e683a722f40e988f50bea062c47681390b12059c2f785b3097e23aa0e9c8df031623b447388ef11ea05361c2814d11d60cbc427418b8002239c47588f502ce23bc03181758902181a0a6c5f5029a238c1828166829b05341eb8166829b17d425f816711ca140427983b711e2164487388db09da0b644744063827205d4031837924e5018e09c814d02ea059c56f8abb13860f5c2f8820525f60ddc2978a690762439c86c84e30daa1b3c5658a310dde2b8c4c68063155d05360ba84c102ce20dc309852f0786062c109832f033a309c0af8adf152623d41eb814d1e25062e1bc81d2823b0eec08e417582ea074c0ba81d50d061b3c0eb818b070a2a120ebc4e7218e1d740eb89cf02cd075e1a68a8483ab29ac0e98a711422059a0e9c4c1250d05d60ba84c106ee20dc0b382bd06f2084c197819d08ee0c0c1b8871682eb139c34186cf02ea062e9c690d882eb2a141c78379137105ce9c690e6827304d49ba8a7a826b2a440e9813506e22a6209ac18b026a04b409c8ab9049205d456985f102322a4419983810bf60d6c1bc89c10f6e0ddc19e8a67087246fc5568ae103aa05cc56c853504860ec411584af0546077a0c5c18b09822ae20c5c37714ce) (ReplayFast.packedGroup 6 0x1a60b781730bae056c32d85dd08d20004260853106f214bc39c823b09fe11740768de927ea0e4421092a50b560854034812d034e39a4077417582e617742eb8469000200e431e93050b7905ce2988247286205be0118062819f032c0678502817b4ed41d3406380c60d3405e40ef81de26ea05ec0010b7e02f403b415ba50603420a2c14516b904fe0ad8007027e2eca0adc023158104fe1a68c32810b42e4042412f8f8e040e56b83de81f31c743414063800216fc5438063151503de5b18b5d16d643945b040ef800216fc03189bc81cb008c0b340bd80c629ca053c0ef0bad026e14480f724a214da042c68d0a6d007e1098171031e13ac6ed8fcd0ac6040a002c005003d020e002821880b7001402d406f800a4482034c9490002125a02fc00505ee017c111856b055619a4899865d0c4601bc883404588fe1634212873b0a621654338822d02b50106598804480470d3c04180231812010c03480230082300c01380c5040205ba041c02304a501a60008bff02e2139c072404180460d4c5ae403ba22e020c19f40238076130c1a9804116e20104011826918c231742a9808506ee4ffc3098c39161a14bc1eb8068810b01040428943098230ac62e8c57076e09bc61c40418046026c01d84c1008231341528c490aa6029c62383b7185e16a42af40a784d20ddc9ff86130b522c0c2978069a01e0c4c13c90390d1a387a020c0a7013600ec2608041004609a405e8c37183a14c407285f106f20ddc11684e113e22bfc2978069181a484426b85ab0ded02f6053809b0076130401184e701ca30a431680bc81cb09a49ff80e5059e014c29785ab0df5029e04d803b0982029c6288c3308ca3092053c4c1014e308c2fc8c30814f13041bb85f504022bfc2928afc808301040118269014e31349ff84fb01f20392053c023014e010462d85e7186d029e02084e504d24ffc27d80e481370d4c011813f16de2dac053809b16c6179c02040a796d6080c0068b630982139c1eb817316c1026e5b58203001a2da45b181c116be00945ad862d09822d82011c023098200ea011c03b02ea0d4c2ac802301360a946158c0b062e162c2e884e71839026e2df83530ab2008c24a826901363044240831706ee0c9c1388626813715642c583b3062e026c0538c2f27aa1caa04dc58b025e026a0bac3530ab204fc5b0802316be026c2c583b3025f06a43954023804613040978c4f188e14ac152412f82ea05fc615812f18ad05fe0bf8c31184618b41b88bec82ff12042f78589025e12b460e417596c204bc5b440238982008c5b18c1d187230cc1bb85f10bea166c10d8afe8047008c1528c2b02ea3092011c17f07ae008a0bfcb6b189231741bb8481139e2c1c3999098804717c40118077189e0ddc2fa859b04362c0a011c5bf090205d430d92b3040e0ec42718023008104962c88b0c81f313942768c2e81cb039413d826d01f23fb2072d019050a0a3c1458fd31be642e47fc404186ae08cc1a78041098630ea020c34f01ca01041ab8233187a02342608c1f17fa0edc2248c2c80830d3c046826906ae08cc0728531262a000461d8041024a2ff42a980f8825f12042ac852c824b139c1a78c2c81f3251480c90b904e503961a78c3e819b155c2a58ac68163345c5e0408f846210fa046c08f011a2b2a047c007169a2f0a046c34f1889022e2da91a7061a0ab44e24089840604ba034c5f50d4500ce2c08b3a800b01a400287bf000a01a401987bb000e0d3c3d0403380d200141a687be800b02c4044808d01ca00140bf866d0ce6426c32690010f0a2274966880e800b03940458007000a00cc03b87ef019a191c3fa86830fbd00ce0728033069a203a019c0b12002192c338808d011217cc1ee834d024a0b342c986450d12480c3268a3101f2058c3fc8193103a2004398808f00650496116812481f3022c003820305020032072c0f904060d3407241938eda130440240f98116001c2618224811702c407c808b040a07fc3da84c30ecd022e058808b011206e407c808d0f4e191434490970f560d341b887a281f303e4116822f069e0496298881281f30c4c0588089011a0b1c09281ff01f1049605886730c9a022c04481b881f302c41898089011a0b1c339864d20020d3c40780e589861db2058c00501ca0014058408f8116023c04486e081630d343c7406980d202c41a6882481630ddc3fa406980d202c2072c78d000e1e2c1a7878e80d300141b980f90f2201a43ca869301c903e6045808d2002191432786890df2488c41580f589ce03d2058c3730162000409840b18116023491186910c9a03e4348864d06ee02c207cc00501f200043cb40f9811602241aa920700021df426082a481630014066800100ed01a6002808b011a488c3c8400580020012019c809111221ac50888468013080c4c0400586ea0014045808f01120e44019883d0ff20e140044033800a0e44045808f011200cc4128381001100ce00283910116023c044838300133de40e18eac800b0de4004800509c2022c046803306c61f5a019c00509c20024045808d069a0d8c3fc4009904a0d341bc87f4800b02340198009000a02240e18e9e80671e14004800507c600cc157806910f6070c31d83d710a501a6045808d09ce3414415403387c600240028033037a0e4414a8595011a3e8407c90270a12)))) (q (q (q (ReplayFast.packedGroup 6 0x344867886d0c2e1b4c2b78671040a0b1c581405f9b9a06c46d24029805237346fd91711bd900a607380290069013e72c81b11e1900d680783ff201500a68ec8661219e0bbc30b856f02010086034800f2416032c1e3810900020e441ba8175000e05cc14980b907b60d6c0e781ef063a4bcc5988015003e274c13380ab009e4a4c9af8477021a3d24771834d01a2054443686350da618fc358929f08063e2c7b1805f1ed5003e00a801f13a601a418e82670646001c13481730002008400781630982043c298852f052e0ec401a818700da01ac0498375267e1dec0fc836f0052068c2b9406d9c3a412c7a28fc30ac24032035c3db00da11dc00580ad05be05940788b5900d501b606e806d01f900d6007852f076201a42988297021e13040108015003e0c8c1348173000214842df8177112200d403f837501ba01b482580fd07b501fe054879902ea0166169907d1c3a158c75d40359122003c03481770a5e14c40108015003e274c18e826702e6000400587e5005a02b40e6879901560dbc2ae400f8042005400f89d300d20c74133832302e6000426283c900fe002400580ad001e057c5298c26801f09a401a8981001e1c8c70e8f451f8640349508375280603840714035806a256c05c40359c3a3d140b48fc2801301a41918001098a0f2403f8015000e0ce400482d28043274c034831d04ce05cc00080350a5e0084941802d0baa16c404d805904161d4c1d2409b80424a0c034832302e6274c18e8267006a14bc01685cd03ce0ec414b822d002a007c0038001042613040c0809b05a6190409e80f681370f6c14986cb01360cdc068833b023627c2068c89b1855026e7818db307fe3c12016c00b0b5d0086034832313a60c7413380350a5e0ec414b8245002a007c1348173000214842df802d098205ec0c0802110360dd40e4809b08ee002c05682df02ca03c45ac806b21cd02b6827904b020602e204dc0dd021601b62e482df0f8203c4169844900d7138c046402182e6274c05582670002197c671836f022e125c01083c7209a09d493287fa805b000493f84c519c6294c24b401f93a601a418e8267003e00b401ad3c50a6d00b6034801f0646000401684d9037e4cf2016c069003e025414b89d3063a099c191826902e6000429085bf006a294c03584c500da06041968375042a00b40cd83c6812b07a4905406b839219e201ac069052e274c18e826704d205cc00085210b7e026c01a8391065a01b201ac06902e6026c29783b1052e08b400f81fb13a60c741338323000e09a400085210b7e00d41ba8213042a13040bd81e900da01ac374814480d70f54169819309060a4c2f5876f09521b3c377834d131a16a201ac00106ea20e200fc06b00d2482c0f780cb07220c749798b3107aa0c8c4e9826902e6000429085bf012a0f241e084c106ea1364950803500fe007c08b84b114a60904093409580d201ac90580cb07220c74979837f07aa001c0b980010a421314298852f052e061c0498375004a02540cf800b01a20d3405640d180ee0a4c1698171171e20345bf40ad87aa05142d482d3033a120c10289f0812b01a4003800116620dfc1ea89d3063a099c290935f19c611dc04a834d028a16a405683d7185a0e1c61c40ad81724af462e409580ee0a4c80d92bd17b5024e1ba85a280db0f54036406b93a601a418e8267021e14bc083806b0f4a02b41e3802101260254065928301a20dbc0b0832d04ea1aac40f40ad8002274c03483d5021e14bc2988297020e01ac3d2831d04ce0c8c13481730a4216fc05680ef09ae01b607680fd001621fc08180b900d9042e07e80ed87b603b2077c0690646043c0b980ad0002001c2978531052e041c03584c5065a0dd42d181871122058426c8c2701de04f421a40ef87aa06bc169848301dd041e0348531052e08b4003830f02e600042608a530072135c0838203001a003c36485f3069a0dd42fa893111860afc47c41078406063c4c0806d9c160fdc82c406b805201a429882970a5e000426290d700d61ecc9e8802900d20c74298829700d620842ea83230b9a3e5c0148069063a14c414b806b1042043c1ea832302e60004335862103964a841f080dd09060b4c2e4813d00d901ae0ab81f90226061a034c1730002175c2ee847700d2001c0bf80ff02a604549578185077e429c0ad83c70a5e06d48b6843b09ae021c085837d0336041c035410b832a00040038fa907b6178c05c83d7069a30b461c8165070e16a2035c06902fe177407f811500024abc297843b09ae19240c281530bae056c1e381b50762274c298810b045a05f41df90a714a601ac00384770a420dd409180871f52064e1ed80b911360f5c6814087810e0e6c1ce8fa4824717ac0c984a90d9a1b4c35881971f520f6c05c8293080e0f5c29c8123115227c20cbc6cb080605120c9c193073a3b9a0c9cef91dfa3bec77a853f017105fe03489d3053e042c1504175823603be35483d31469007e1ed801e81db3ac4705856320b101a603480ed0bba00042628a530c7a05d4613839681db1774a0985d70002196c29784c5078612c41bc8707184e057c6f483cd03a501a6034837100d205cc2eb85dd08d2000407680ef26be108495292af004a0694096d1f50a6103be0b985d70bba11a4076857d0a5e42a420b84c1245103b68ca85752609) (ReplayFast.packedGroup 6 0x1c5c0078a8e828f0dc41c8800704ea1904072813f0f821bcc07784b71e6505167a380351e99050680a8035201d04f61a481358046001c19a8a9300fa2a2c2dc8a8480c3163c03040cf819e026a030c06100ad04be06b90f480b3009c02c412988121b940674127a1b24f8c08f412381a212e208fc0d100c6007a02cc0590b4d047609f84ed105d046e7c890890992420a08bce230992389a08aca77069a2a32089c0a7017d043e715899d1ba104360868fc11f9200a46ec410d821a00d40778ddc821b375c0168fc482173674014879882134874598849c820f0d345e74103869a2f6a080c0e5151e017c62d40e580c6039409c40fd827e029c61840f9819e00ca00fc401003d03de1f6801e81df0fcc00f40ed88f2007a073c3f1003d03962a9801e81c30fe400f40d587fa007a068c3d7003d00ce26f8032819f105c01940cd80461d1a021c203008502c617780b0808b0d3402240cb800e1c52062c02306b1030e101841e818317ec1c640bd8902007a012c0c1001203fc23b80232826060c26084c30102470c381801b067e4bec0a180bd06fe1c5c06184ad085a0a6c2ca8024800b2a1454980051515030e5618385150d009601285d722b61d440d240c186e611dca0984c306ee030205ec023017a050a060c02325f6050c38b80bd860609da05cc0230e8502de08e801e81630b9c06a40ad89820222055c3850605029e2a5801e81433df482c84c920a5026e26b8032812b13640194093967e2ba2046cbd5000e2b6a042cba3000e2ad203fc47b003d01d66e584c91c2501b6094801e80d7008c0ea8351151501a60d984ce80ab075438b8a36809f008c38b404383420032019c04300aa00cc5d6801f16ca130c2608077173e2844046404580460d440ed4033869a0114261804f183e00cc0468c3b003e1194616404f89820112019c04509820d34027808d008a00cc034837b160101a6261858d183e058c61d80051859018e2a7801e80c30ed400f405f8ab2007a02cc555003d00ce01984c3008601561018cf10019013e61e8009188500ce101801f008600cc006804f09822e7a027c04300662d94046807714222eb2019c033008b0d341018936806700cc00481dd011a01141a6801f185a130423287048067010c058804f006601541a689f317d202340308c2c80ab010c027803313c62dd404680611759013e0218077008b0d3461d4033808600cc1218033008601145e0808d070a007c2668bac808b0d34019cc3b008a3104621804316ca17cc0198757011a2264616404580862d9462185f30406013c61e8373160214bc04684cb185a16340228005181e0f0c60f404f8be6132c027820f187d013e11880c2808701640038055003e02342fa80070086008c06689970b220ddc5304043809e001c02140598982001c0118a8906a20532027c377009d01560118ab0809f002404680070046298409a8a890b1a0d440c584c1156217c41438ac68087008c562403983be308a01bc3fb003d00d61fa801e805b0ffc00f402987ee007a013c3b7003f007c601801f00460d340b380071711007e021801f0eae00dc072401f8086002406285ef005200b4013871d0b06007c13f4029805a009c2f980290e3a010c00480c50b060662014c02302ce00d43ab803704924d442e48373005100de01a802904be165430183730b9100b60168035804630240b3834d07a100b602180e5001203142f78029000e097c029859506e617249f986030eae1a2c016837b03ae00d44ee807716ba2dcc12d8075170500d6345834d17fe2f8c4f6825906624ee40c48bfc805b163c67740298052039406280350e4e0314016867f006900b60628035004e2cfc0168757069a00dc2ca85a10bae301418782c9054615e201bc34d0c0200dc0008bfe806f139c0b84035800e009c5738b3f0dde1d5c0038b8f0672130c0b8844500ed00b60ec80be80530024021402187c60f1200fc00701c9005e1019224801300040b98009002e001c02986f700424eda00bc0090002005c06787f7276e1dda00bc00903d607dc0f880d9019605bc4e981730002014c055801f002e0f1c1b784fb10d20df421e8a53023d008606b8421014d007e004801700a6000424b8241273900562fa80f88017008c0ea4009804601a40b980092732002c00f8ce308ee473c2608015010a4ffc8ad920b0002059c010814110fe0ec4097402180121c5c1b88062803f002400a8069010a4ffc0b9915b2416028467d90e9002603941ce819c802703f40a38166801f040c060400b8a5e002c034817300124e6400084c514a60902005c069001205cc8ad85d52416473c298800b000200e41e184c480174c141b8935a8013001c0b9800924e2002c01283c727520df2005c00b0a5e002412289d3017a00241c8803909ad002e034872f13a60c749bd4009802a007c4e98069063a099c191826902e614842df800f24164bcc1c881ef001214c408782972542008402c8ebb1c3a3d148068f87001600dc3c380b6801301a4007920b01960e445988323000e05cc00084c500120dd40058497033e004a010c007000205cc034829307b6003c90581cf019607bc04a8391063a4bcc00a801f13a6099c1918269061e058c2608187090a0154116852f25420ec40498375078e05d40848021005a067402780290546017c01a834923b2)) (q (ReplayFast.packedGroup 6 0x20c003807681070c0c5ce4081800a010c04084c100d50206002805f014a0014005805f16c2027404085f5010630a400493af1846044c57e408380c6115c2c4858d184650c457e408180160014039805f8982010a01ec02304ed0016002802300160d3401e8a7d070a010c5398303010100f60218005069a00f4005805f070a130c03b8303176e04fc2cd8063015e422c82b808b15d5017e005803d000a0d345f0802317b6017c04680831771017e005803d000a0d345f08bdb00c6009c36283cf0dfa2dec395909906e62bd201ec043000a0d34011800b00124ebc2618077007a2f6c0468bb915ea029c01384a10b22364c4f2403d8bea0e141818bb1027e00f457540058046002c0028a6b16e217d402f8009275e2da45b58ae5007b029c013803c80bf002c0028b6f000a010c0058b7100be130c03b405f804601f43038b6a800b02c4005805f011e010c10184c3094e008c00281430b1a4b9c52c837b1369017e0588043011e17c400584c300be02d40628c4908861634a188b06818b03442cd80630d6902d6058808f0106317202fc0b518ba315c013805e816b02d4051803f188d02c604780b1187217c409f80c18bea166c03184570436162457f9431186102d62fa80598b120162058c023150d023e011808f150e023c0588009275e30c407e8aff004e364c1b440b1986e023e02184c30162023c6308c4d06064b9c1c189fd06ea2fca047c0430986002c00493af011e311c2178b03004e164421f408f801202d418d8c57161a009c04740b5801217542ca842d024a315a058c0430986008c005813925f6050c340842c80e7008c03940a5804601c2051c10718a1020e9c681268103130c0a140438016010a026c04d089501e600592fa80eb002c76c807680cb019400382a500d601d4273838f00162d8203ac2a5040a17cc1a680f50fb6213c37682df213627342ca8023150a01d4614858d06e62bf203ac00904be308c2c88afc80e704ac5424071984a0d341044017a2ee2ea2003c017000e008c0058a70802f01c4003c4c3000e005a038c34d00462a12035c00b22c901960058ce880bf436436986b10e021b1408f80bd1a990176273812280af170c7704055836e1e640738d9c80a3087c176404f8a7e0472025c00b011100fe05e8606807b164402b403b81ca2f6402f8a78806f00bc35784848027004c01680e101de3842009c0131c3203dc70f4035806a00dc01d803d01aa045c6e7403da0ca13247c0403b805a038403a4037806e00b40708e16806f389c06a9068806b043c39b80370235004e01b803520c500466df83471c09002e430803f098200f4448814b0046013c0f38177067e004c1bc800b00a20b840084013809600ec063804f01b20fa40038012809f00ec025803f098200f4448814b0046031c0038161238a006c01883e706ee0de40bd800b0022004a005c0c70016001c73481471376270c87189b8809700f4003804984ca098c06b802f02c100fe01e8023018e001c0ea811100aa013a01ec0230016001c02581d5007e00f40c0833f253a0de4214403d800e008c02581d5007e00ec1b88049018e002c0c38dd30266099478880d701b60b9409782fd061605247da8fa31f7207447aa80e908c210dc02d8fb1007a13fc7d7404983f6001c011834b00161304063803b030e04640998081026a2af456a82a5026217c425084ab01a60ccc366909b0d12182c0ac835f0ace01e201fc0070046012c0ea84c1018e002c0248f1d1ade35c401f81fb0076061c08c8135068202d201fc049018e3c4478e80070046012c0ea84c100160de41bb881b085243a41068f2b1e6a0604766803f157a2b5415289bd09e213bc0908083007636ea01fc03b0092031c7668f1100160de4214800706ee43a479583711ade3c74011804b066a36ec89e8071067e184416a81790cca3ca472a82e9007e452c16080c10b0a028a024c00b000e008c02581d5018e0174039837906e20ddc062807106922bbc0c28181103610a48748deb00d60cfc924806505aa05e432080e925ea3fbc74781e10c32185405882c10cfa029402480ed06310316039837706f2001c011804b03aa031c0058abd15162b54531814f06922bbc0c28181103610a48748deb067e492403281790c820c4474784ef019901ce00380230096075426080c700160cd40398349068635fc6be80b583f6002c00380230096075426080c706e200ec0c381190266020455e8ad502620a9425084ab0d9a426c344860b10e20d7c0ac856900f102060038081016a1f2c3f940b5840a26e2040c007040a270a039c023150e2a2c54980c5150a1a1c31987ca80d7130409e8ef48097008c063800b000e058c035804b02d60d44038ca87109e2a4a025c163018e002c003804b0cae01cc788404b818e002c0b18695146e084c09d84c48017031c26188610096001c005833d00ab01542f482570169015634a923b00e1013e088833e809712fc1b88007009e0cfc1bc84c3000e00ec1b883910222008c02a8221000e075411a839106ee032c0e282b3277a1c22024c00714be29a41818a628077001c01d80ff009100ee003804b007501268e1808100920cfa0a3c3710722001c0788e69004626f2063c371000e013a025c18309860dc41c88007067e012c8e190b90bba031c06487f7038e16ec1f481470046) (ReplayFast.packedGroup 6 0x2c00c8049212a00840b0802f04ce0dbc0fe82fd01ba001406980d1010d008626184c1001a035c34f8267000a014411e8012802f0b7414f40118006057c0ae80d7005e003400882f50e320b6c24240118016037a006c0b300050006000801106f6003426080170022002c01083730056162425280c301ca0c0c28280388057005c0058065009a009c06a805916b202c2010c00d0982005c005802100ca013401380310056031a018c00b019900ae26080650006052c005802b005a28cc108402d8942139c95c402b801616e405840218b1202f4072401f847e05b200bc0110a6208fc00580170986008c0a1803d014a02e409c860725f5006e1f383e9006203640b040178a62004411f804a802b130c07440118006004426180b302ba057c01780d705ea0054133801a802b00442618014801b00340014015840603ea008c003016600440bd82568023002c0088077069a2c0c2c68c4c802300440018015002e217c321920b0a060014086839d0a1241640168e0a802f005c0018161003600bc008889104ce01a427481fd10a2171c04380d101b9006e00d802f00160a7c1258530802f00441018003001603ec04c84c102fa05ec00a8161005e1abc8cc8013000a07f43b182a104c2064412a8138802b1a7c0f981f505ea001408685091f510046001889104060f8c30980fb037605f404b801107d613fc0188161256200cc34f80348023032406c8020801b057c34f80668007003400480010c26000c0fe80110009000e012802b000601ec006801f048a42f414b80150012000400880050d3e04249db87b1013602747d440118056000c012800d003e091485e82970002130400a80090016034c06680d10022018c07080c709ce439c614834d0759004681c83a11f89000e01584c102c60034012801f047208fc00a800904d20004005803f002e001400983b101a603340688011005a03ac0a2800304ce22140a0829105ea482c071800e800703ac0008025002a09a400582e5025e41f40f0845309ce016c03b8003069a01ba008c01501a2000400680090016387c03180c709ce38748738041002230a200bc025001a007c11f80090002005a015c025001a007c11f8009000200ac033801783fa005a01fc025001a007c11f800900320fa442f829e8057000400f800d0012002c88a80ff00b9007e298800c802f1d8c4424015827e002c05a800d0012002c0588015004a003400480010b36018c05e800503fa04243598d9920ba0e1406040158002002c0478076801b005400b800d0016030c09f800b004e0764062400d8002003400b80150016007c03b85f5069a011a00fc4e7003e00fc06890e727ba009c36f8c550eba2d1200fc01f1ab2314405e80aa803f002c0138b59017a4d5c0654017804a005400680010bea09a40058017004e007c03b8091027e01f40538385031a018409b8b9104fe014c094809a803f005400b8027001a009400085f50056023c25090d913ca1b4c2c886b1069a2c0c62485a9275e029c23b801e8057005400b8027001a17d4048813f014e0184015834d181900ae00b8015004e0034048813f014e04dc9a9800d002e010c00a8025004e024409f85f5014e02fc02981290afa425402f8aff063e0dec01582d1278627c41c881852681017e84a8015001a0e1413a818d23f203e200bc015001a000402f800b002e30c46288c4716d20344273869b21ce4f744fb86df0eba0dd40468604802f0054006800100160d3403b8bcf176203442738b45229a4f7200ac00100be00340128269054a005c0038045069a0212003c00b077a30740038014808b17d40058385069a2e740418b4508ee1d5c9d78092802f003402f8001054a002c012826919d201c401f8016801b080c0068045069a30e2022c07f098201144a1407f80fe0344000808918ae30ac28d80a7004e03cc09b90e71836020462f4089869a003603f800100162f5428d80a7040600342608bab1772128401380f301a20f945cd90e704fe0206270809d019d01fe005807382063172033c00b00bb02bc002405994ae2f849738d348073020400585110dde1b3c433803900ce174a026d35517a5011e6268059188d0096012805d0002002c044803d098201cc0a1802325f60dd438b880c804b0004005804b0982011c0568009004a0134002814300fe03ba056c00b015a03fc07340ad8e92011c05680db02aa002c24a80e6815b002c24e80e680bb002c056805d001200040058143014a001401e80bb00f21a7c29484e702124edc7d4405d8002002c0a1807301da009c01e90d909421b3436c807900ba02e207ac13904aa06b422b874281df008c537834d150503b6011811481d3002c29480e7814a001203ac075054a039c2fa8385188e009c36040e7870a3132072d36500ed035600580c7818e01da069c0cb069a312405e8c5a819b01d405e8be1069a3182065c077017a2f62063c34d1899031609f80b10186162436282b10169030e618834d176102c60588c36816b30e41a68bb8814b008c05240b1869a2eda057c2030186003405e89d0814b04e405e8142813b138c2768074811f0d34617405184720142046c2df004e1292003c5ed000d01960328a26811701944dc4007800e30a40048c230b220dec57e408180ca2882003c06513dd0016005800501020d3402f806b070a))) (q (q (ReplayFast.packedGroup 4 0x240a5800b005a04fc28d80a7000a073400a829f053a005c18e824d25e60dd49b48012802b000c021817702f622440e68001004a13040048011063a099c979823d06ea004e0b29044802300040128003008605f4004800b110a0a8412e830b04be4cba002c001004a000c0218891098205ec0bb817d02c6006c004800b000a0034007c8850542035c185816104be1aba006d0951122002418f8323063a099c979801d047a0dbc054822920890016134800900160a7c14e831f045a093489b852726d2015c2c8809e8003006400884c3001a00140fe800f00020a7c00f87628003002c0008101069a00ea000c0030022130c005800f000a1a7c0b0812d00060044261802302720054002810908ee05ec00083730e2e187c1d08fb6801f001400884c303fa1acc001869f02c204249db84770982002c8cc800f004604e403c81e301ea128c0f2837b004e022a007c0030022130c002869f02c213048cc8109276e07f400d801902f605dc448800d00160a7c14e8037020a4c2c1bd83730f620154114803300da0282002c0030022006c00c817b09861304006800b000a043405280d3053e0a7400980d701b207cc0fa82f50b76406c11f800f0a1201d2009c01b002605849059199047e0a441ce800e8033000c33b8003002205ec2618891001a) (ReplayFast.packedGroup 3 0x27fc1a689e8800b009c00080250006010c448817b02ee05f426184c100360024005800500ee0044006829f053a0c7c89b824d26d201544fa400d802200040128003008605ec0bb817d0986130400d80090016003c4488009063e0c8c18e800d04ce029c00e823d148202a402a4011800200940018043112205ec0bb817d0986130400d8009039a004c008831d04ce4bcc11e837501e240f470180292089004e001804302ee05ec44881cd000200940be84c30982006c004800b053e0a7400b831d006e0934979837525624da40788095208640f47fe804f208900162fa8027000200940018043112213040bd817702fa)) (q (ReplayFast.packedGroup 2 0x1b3c86c83b1016e0e7427c90e301c90016001801b0016009c0028073014e003c006801120c6034405a40118006010c0bb817b11220734000802502fa1304004800b047a12141bd932e801f00040128003008622440bd817702fa130400d80090016003c33d823d0796110424293af265d003e0858056801b) (ReplayFast.packedGroup 1 0x4012804309861304004800b000601ac1528007069a01145d140038002010c261800302f605f400d80090296002c00280c30146128406884bd0db6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27327 : (runProg 6 (evenMask 217) (s27327,get4 s27327 0) p27327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h94 h96 h100 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u123 := (R (R u124 (R (R (R Z3119 u92 92) u116 116) u122 122) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3123 u92 92) u116 116) u122 122) 124) u128 128)
  have u44 := (R u108 Z2242 108)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u127 := (R u124 (R u123 (R u121 Z3045 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3046 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3047 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3048 121) 123) 124)
  have good : Claims4 f s27327 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4327 u91 91),Z7599,(R u1 Z4 1)⟩,⟨Z771,(R Z4978 u127 127),Z771,Z771⟩,⟨(R Z1839 u44 44),(R (R Z5448 u91 91) u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z3232 u59 59) u64 64),(R Z6837 u116 116),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4632 u115 115),(R Z7832 u116 116),(R Z190 u100 100)⟩,⟨Z983,(R (R Z5090 u91 91) u100 100),Z983,Z983⟩,⟨Z2047,Z5568,Z2047,Z2047⟩,⟨Z3566,Z6939,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z368 71),Z4774,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R Z5214 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2451 u127 127),(R Z5754 u107 107),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3780,(R Z7150 u116 116),Z3780,Z3780⟩⟩,⟨⟨(R u108 Z585 108),(R Z4869 u107 107),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u32 Z1554 32),(R (R Z5354 u100 100) u107 107),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u62 Z2774 62),Z6457,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z4026,Z7372,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4360 u91 91),Z7652,(R u65 Z24 65)⟩,⟨(R u1 Z819 1),Z5015,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1921,(R Z5466 u91 91),Z1921,Z1921⟩,⟨Z3382,Z6868,Z3382,Z3382⟩⟩,⟨⟨Z269,Z4680,Z269,Z269⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5131 u100 100),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u57 Z2086 57),(R Z5665 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3633,(R Z6980 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z458,Z4792,Z458,Z458⟩,⟨Z1224,(R Z5254 u100 100),Z1224,Z1224⟩,⟨Z2560,(R (R Z5791 u107 107) u115 115),Z2560,Z2560⟩,⟨Z3822,Z7221,Z3822,Z3822⟩⟩,⟨⟨Z644,(R Z4889 u115 115),Z644,Z644⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5375,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2836,Z6719,Z2836,Z2836⟩,⟨Z4123,Z7425,Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4470 u100 100),Z7771,(R u1 Z43 1)⟩,⟨Z904,(R Z5037 u115 115),Z904,Z904⟩,⟨Z1963,(R Z5484 u91 91),Z1963,Z1963⟩,⟨Z3445,Z6895,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z318 71),Z4735,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,(R (R Z5160 u107 107) u115 115),Z1079,Z1079⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z5686 u100 100) u127 127),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3675,Z7028,Z3675,Z3675⟩⟩,⟨⟨Z488,(R Z4810 u91 91),Z488,Z488⟩,⟨(R u28 Z1343 28),Z5288,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2632,(R (R Z5831 u115 115) u127 127),Z2632,Z2632⟩,⟨Z3866,(R Z7270 u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u94 Z684 94),Z4918,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1746,Z5394,Z1746,Z1746⟩,⟨Z2884,Z6758,Z2884,Z2884⟩,⟨(R Z4196 u91 91),Z7469,(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4544,Z7800,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u115 115),Z5065,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u7 Z1997 7),(R (R Z5507 u91 91) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3505,Z6917,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z335 7),(R Z4756 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 Z1119 94),Z5187,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2401,Z5711,Z2401,Z2401⟩,⟨Z3733,(R Z7066 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4849,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1470 u30 30),(R Z5317 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2691 u60 60),(R Z5861 u127 127),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨(R Z3927 u100 100),Z7323,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩,⟨⟨(R u7 Z723 7),Z4942,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R Z5416 u127 127),Z1791,Z1791⟩,⟨(R u57 Z2942 57),Z6797,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4280 u107 107),Z7532,(R Z4280 u107 107),(R Z4280 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4339 u91 91),Z7612,(R u1 Z12 1)⟩,⟨Z780,(R Z4994 u100 100),Z780,Z780⟩,⟨Z1871,(R (R (R Z5453 u91 91) u100 100) u127 127),Z1871,Z1871⟩,⟨Z3318,Z6851,Z3318,Z3318⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4647 u127 127),(R Z7846 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z987 28),(R Z5094 u91 91),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2058,(R (R Z5580 u115 115) u127 127),Z2058,Z2058⟩,⟨Z3589,Z6950,Z3589,Z3589⟩⟩,⟨⟨Z387,Z4778,Z387,Z387⟩,⟨(R u71 Z1172 71),(R Z5218 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2463,(R Z5773 u127 127),Z2463,Z2463⟩,⟨Z3786,Z7173,Z3786,Z3786⟩⟩,⟨⟨Z599,(R Z4873 u107 107),Z599,Z599⟩,⟨Z1566,(R (R Z5358 u100 100) u115 115),Z1566,Z1566⟩,⟨(R u62 Z2783 62),(R Z6527 u116 116),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨(R Z4048 u127 127),(R Z7381 u116 116),(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4376 u100 100),Z7657,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z5020 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,(R Z5470 u91 91),Z1925,Z1925⟩,⟨Z3388,(R Z6876 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z294,(R Z4696 u115 115),Z294,Z294⟩,⟨Z1046,(R (R Z5137 u100 100) u127 127),Z1046,Z1046⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5669 u100 100),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3647,Z7001,Z3647,Z3647⟩⟩,⟨⟨Z464,Z4796,Z464,Z464⟩,⟨(R Z1232 u96 96),Z5264,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2584,(R Z5799 u107 107),Z2584,Z2584⟩,⟨Z3826,Z7229,Z3826,Z3826⟩⟩,⟨⟨Z650,(R Z4894 u115 115),Z650,Z650⟩,⟨(R u1 Z1672 1),Z5379,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2846,Z6726,Z2846,Z2846⟩,⟨(R Z4132 u91 91),Z7441,(R Z4132 u91 91),(R Z4132 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4486 u100 100),Z7777,(R u65 Z63 65)⟩,⟨Z910,Z5043,Z910,Z910⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5489 u91 91) u115 115),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3454,Z6900,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z322 71),Z4740,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1098 u30 30),Z5169,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2310,(R Z5690 u100 100),Z2310,Z2310⟩,⟨Z3691,Z7037,Z3691,Z3691⟩⟩,⟨⟨Z492,(R Z4821 u115 115),Z492,Z492⟩,⟨(R u28 Z1349 28),Z5295,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2667,Z5839,Z2667,Z2667⟩,⟨Z3875,Z7277,Z3875,Z3875⟩⟩,⟨⟨(R u94 Z692 94),(R Z4925 u100 100),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1758,Z5399,Z1758,Z1758⟩,⟨Z2897,Z6764,Z2897,Z2897⟩,⟨Z4227,(R Z7481 u116 116),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4590 u107 107),Z7809,(R u71 (R u65 Z127 65) 71)⟩,⟨Z970,(R Z5072 u127 127),Z970,Z970⟩,⟨(R u71 Z2013 71),(R (R Z5531 u100 100) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3521,Z6923,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z340 7),Z4760,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z5198,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2408,(R Z5716 u127 127),Z2408,Z2408⟩,⟨Z3754,Z7073,Z3754,Z3754⟩⟩,⟨⟨Z551,Z4853,Z551,Z551⟩,⟨(R u94 Z1476 94),(R Z5321 u91 91),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2732,Z6041,Z2732,Z2732⟩,⟨Z3987,Z7334,Z3987,Z3987⟩⟩,⟨⟨(R u71 Z739 71),(R Z4951 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R Z5423 u91 91),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R u57 Z2946 57),Z6807,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4295 u115 115),Z7547,(R Z4295 u115 115),(R Z4295 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4346 u91 91),(R Z7621 u116 116),(R u1 Z16 1)⟩,⟨Z806,(R Z4998 u100 100),Z806,Z806⟩,⟨Z1900,(R Z5457 u91 91),Z1900,Z1900⟩,⟨Z3351,Z6856,Z3351,Z3351⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4655 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z997,(R Z5099 u91 91),Z997,Z997⟩,⟨Z2072,(R Z5655 u100 100),Z2072,Z2072⟩,⟨Z3595,Z6964,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z415 65),(R Z4783 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1184 32),(R Z5234 u127 127),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5778 u127 127),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3799,Z7193,Z3799,Z3799⟩⟩,⟨⟨Z625,(R Z4878 u115 115),Z625,Z625⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5364 u107 107),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u62 Z2790 62),Z6677,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z4067,(R Z7390 u116 116),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4396,Z7672,(R u65 Z32 65)⟩,⟨Z882,(R Z5025 u107 107),Z882,Z882⟩,⟨Z1937,(R (R Z5475 u91 91) u107 107),Z1937,Z1937⟩,⟨Z3415,Z6886,Z3415,Z3415⟩⟩,⟨⟨Z298,(R (R Z4708 u115 115) u127 127),Z298,Z298⟩,⟨Z1064,Z5149,Z1064,Z1064⟩,⟨(R u108 Z2177 108),(R (R Z5674 u100 100) u107 107),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3656,Z7006,Z3656,Z3656⟩⟩,⟨⟨Z476,(R Z4802 u91 91),Z476,Z476⟩,⟨(R u57 Z1242 57),(R Z5272 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),(R (R Z5807 u107 107) u115 115),(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122)⟩,⟨Z3830,Z7259,Z3830,Z3830⟩⟩,⟨⟨Z654,(R Z4900 u127 127),Z654,Z654⟩,⟨Z1712,(R Z5384 u107 107),Z1712,Z1712⟩,⟨Z2854,Z6739,Z2854,Z2854⟩,⟨(R Z4156 u107 107),Z7454,(R Z4156 u107 107),(R Z4156 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4510 u100 100) u127 127),Z7784,(R u65 Z67 65)⟩,⟨Z926,(R Z5048 u115 115),Z926,Z926⟩,⟨(R u7 Z1984 7),(R (R Z5494 u91 91) u115 115),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3469,Z6905,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z327 71),Z4745,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,Z5174,Z1103,Z1103⟩,⟨(R Z2319 u46 46),(R Z5695 u100 100),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3710,Z7048,Z3710,Z3710⟩⟩,⟨⟨Z514,(R (R Z4840 u100 100) u107 107),Z514,Z514⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5302 u127 127),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2673,(R (R Z5846 u115 115) u127 127),Z2673,Z2673⟩,⟨Z3879,Z7294,Z3879,Z3879⟩⟩,⟨⟨(R u7 Z707 7),Z4930,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u100 100),Z5404,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2904 u64 64),(R Z6777 u116 116),(R Z2904 u64 64),(R Z2904 u64 64)⟩,⟨(R Z4252 u127 127),Z7492,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨Z162,(R Z4598 u107 107),Z7820,Z162⟩,⟨Z974,Z5078,Z974,Z974⟩,⟨(R u71 Z2021 71),Z5539,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3531,Z6929,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z344 7),Z4764,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R Z5203 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2420,(R Z5738 u115 115),Z2420,Z2420⟩,⟨Z3760,(R Z7080 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u28 Z558 28),(R Z4859 u107 107),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5326 u91 91) u127 127),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2743,Z6199,Z2743,Z2743⟩,⟨Z3996,Z7342,Z3996,Z3996⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4957 u91 91) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,(R Z5427 u91 91),Z1822,Z1822⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6813,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4304,Z7571,Z4304,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4351 u91 91) u115 115),(R Z7630 u116 116),(R u65 Z20 65)⟩,⟨(R Z810 u96 96),(R Z5007 u115 115),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1908,(R Z5461 u91 91),Z1908,Z1908⟩,⟨Z3357,(R Z6861 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z247,Z4664,Z247,Z247⟩,⟨(R Z1017 u92 92),Z5112,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2079 u100 100),(R Z5660 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3613,Z6973,Z3613,Z3613⟩⟩,⟨⟨Z440,Z4788,Z440,Z440⟩,⟨Z1205,(R Z5250 u100 100),Z1205,Z1205⟩,⟨(R (R Z2504 u110 110) u128 128),Z5783,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3805,Z7203,Z3805,Z3805⟩⟩,⟨⟨Z635,(R Z4884 u115 115),Z635,Z635⟩,⟨(R (R Z1605 u91 91) u127 127),Z5369,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2827,(R Z6709 u116 116),Z2827,Z2827⟩,⟨Z4100,Z7414,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4408,(R Z7716 u116 116),(R u1 Z37 1)⟩,⟨Z894,Z5030,Z894,Z894⟩,⟨(R Z1950 u46 46),(R (R (R Z5480 u91 91) u107 107) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3427,Z6890,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z306 7),(R Z4727 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1074,Z5154,Z1074,Z1074⟩,⟨(R (R Z2210 u44 44) u59 59),(R Z5680 u100 100),(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,⟨Z3666,Z7017,Z3666,Z3666⟩⟩,⟨⟨Z482,(R Z4806 u91 91),Z482,Z482⟩,⟨(R u28 Z1302 28),(R Z5279 u107 107),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2616,(R Z5818 u115 115),Z2616,Z2616⟩,⟨Z3837,Z7264,Z3837,Z3837⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4911,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1729,(R (R Z5389 u107 107) u127 127),Z1729,Z1729⟩,⟨(R Z2875 u127 127),Z6751,(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨(R Z4188 u127 127),Z7460,(R Z4188 u127 127),(R Z4188 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4530,(R Z7794 u116 116),(R u65 Z71 65)⟩,⟨Z942,(R Z5058 u91 91),Z942,Z942⟩,⟨(R u7 Z1992 7),(R (R Z5499 u91 91) u115 115),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3498,Z6910,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z331 71),(R Z4750 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 Z1110 94),Z5180,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z5701 u100 100) u115 115) u127 127),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3716,Z7059,Z3716,Z3716⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4844 u100 100) u115 115),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R u28 Z1418 28) u60 60),(R Z5309 u127 127),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨Z2685,(R Z5854 u115 115),Z2685,Z2685⟩,⟨Z3883,Z7300,Z3883,Z3883⟩⟩,⟨⟨(R u7 Z716 7),(R Z4936 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1779,(R Z5409 u115 115),Z1779,Z1779⟩,⟨(R (R Z2927 u116 116) u118 118),Z6788,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,⟨Z4260,(R Z7510 u116 116),Z4260,Z4260⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4618 u107 107) u127 127),(R Z7825 u116 116),Z166⟩,⟨(R u28 Z978 28),(R Z5083 u115 115),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2036,(R Z5550 u127 127),Z2036,Z2036⟩,⟨Z3546,Z6934,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z364 71),(R Z4769 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R (R Z5210 u91 91) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2431,(R Z5743 u115 115),Z2431,Z2431⟩,⟨Z3764,Z7138,Z3764,Z3764⟩⟩,⟨⟨Z577,Z4864,Z577,Z577⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5336,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),Z6329,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,⟨Z4020,Z7364,Z4020,Z4020⟩⟩,⟨⟨Z754,(R (R Z4961 u91 91) u115 115),Z754,Z754⟩,⟨Z1830,(R (R Z5444 u91 91) u100 100),Z1830,Z1830⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6820,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R Z4315 u91 91),Z7585,(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4330 u91 91),Z7602,(R u1 Z5 1)⟩,⟨Z773,(R Z4991 u100 100),Z773,Z773⟩,⟨(R Z1840 u44 44),(R (R (R Z5449 u91 91) u100 100) u115 115),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z3233 u59 59) u64 64),Z6848,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R Z191 u100 100),Z4636,(R Z7835 u116 116),(R Z191 u100 100)⟩,⟨(R u28 Z984 28),(R Z5091 u91 91),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2049,(R Z5571 u127 127),Z2049,Z2049⟩,⟨Z3569,Z6941,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z369 71),(R Z4775 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R Z5215 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5760 u107 107) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3782,Z7153,Z3782,Z3782⟩⟩,⟨⟨(R u108 Z587 108),(R Z4870 u107 107),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u32 Z1557 32),(R Z5355 u100 100),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u62 Z2777 62),Z6513,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z4030 u115 115),(R Z7375 u116 116),(R Z4030 u115 115),(R Z4030 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4366 u91 91) u127 127),Z7653,(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z5016 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1922,(R Z5467 u91 91),Z1922,Z1922⟩,⟨Z3384,Z6869,Z3384,Z3384⟩⟩,⟨⟨Z270,(R Z4691 u127 127),Z270,Z270⟩,⟨Z1023,(R Z5132 u100 100),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z5666 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3642,Z6983,Z3642,Z3642⟩⟩,⟨⟨Z459,Z4793,Z459,Z459⟩,⟨Z1227,(R Z5255 u100 100),Z1227,Z1227⟩,⟨Z2576,(R Z5793 u107 107),Z2576,Z2576⟩,⟨Z3823,Z7224,Z3823,Z3823⟩⟩,⟨⟨Z646,Z4890,Z646,Z646⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5376,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2839,Z6723,Z2839,Z2839⟩,⟨Z4127,Z7435,Z4127,Z4127⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4476 u100 100),Z7773,(R u1 Z44 1)⟩,⟨Z905,Z5038,Z905,Z905⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5485 u91 91),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3446,Z6896,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z319 71),(R Z4736 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R (R Z5164 u107 107) u127 127),Z1082,Z1082⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z5687 u100 100),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3677,(R Z7034 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z489,(R (R Z4812 u91 91) u127 127),Z489,Z489⟩,⟨(R u28 Z1344 28),Z5292,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2634 u59 59),(R Z5834 u127 127),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3868,Z7273,Z3868,Z3868⟩⟩,⟨⟨(R u94 Z686 94),(R Z4920 u127 127),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1755,(R Z5396 u127 127),Z1755,Z1755⟩,⟨Z2885,Z6759,Z2885,Z2885⟩,⟨Z4211,Z7471,Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4551 u127 127),(R Z7801 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z967 u91 91) u115 115),Z5066,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨(R u71 Z2007 71),(R Z5521 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3506,Z6919,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z336 7),Z4757,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1125 u118 118),(R Z5189 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2402,(R Z5712 u115 115),Z2402,Z2402⟩,⟨Z3735,Z7069,Z3735,Z3735⟩⟩,⟨⟨Z546,(R Z4850 u107 107),Z546,Z546⟩,⟨(R Z1471 u30 30),(R (R Z5318 u91 91) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2692 u60 60),(R Z5863 u115 115),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3976,Z7325,Z3976,Z3976⟩⟩,⟨⟨(R u7 Z725 7),Z4944,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5419 u91 91) u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2943 57),Z6799,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4282,Z7536,Z4282,Z4282⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4340 u91 91),Z7613,(R u1 Z13 1)⟩,⟨Z785,(R Z4995 u100 100),Z785,Z785⟩,⟨Z1879,(R Z5454 u91 91),Z1879,Z1879⟩,⟨Z3319,Z6853,Z3319,Z3319⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4651,(R Z7848 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z988 28),(R Z5095 u91 91),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2059,(R Z5583 u127 127),Z2059,Z2059⟩,⟨Z3591,(R Z6957 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z389 1),(R Z4779 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5219 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5774 u115 115),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3787,Z7179,Z3787,Z3787⟩⟩,⟨⟨Z609,(R (R Z4875 u107 107) u127 127),Z609,Z609⟩,⟨Z1569,(R Z5359 u100 100),Z1569,Z1569⟩,⟨(R u62 Z2786 62),Z6581,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z4051,Z7382,Z4051,Z4051⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4387 u107 107),(R Z7658 u116 116),(R u65 Z29 65)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z5021 u107 107),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1928,(R (R Z5472 u91 91) u127 127),Z1928,Z1928⟩,⟨Z3390,(R Z6881 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z295,(R Z4700 u115 115),Z295,Z295⟩,⟨Z1049,Z5142,Z1049,Z1049⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5671 u100 100) u127 127),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3649,Z7002,Z3649,Z3649⟩⟩,⟨⟨Z467,(R Z4798 u127 127),Z467,Z467⟩,⟨(R Z1233 u96 96),Z5265,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2585,(R (R Z5802 u107 107) u115 115),Z2585,Z2585⟩,⟨Z3827,Z7239,Z3827,Z3827⟩⟩,⟨⟨Z651,(R Z4895 u115 115),Z651,Z651⟩,⟨(R u65 Z1689 65),(R Z5381 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2848,Z6731,Z2848,Z2848⟩,⟨Z4135,(R Z7442 u116 116),Z4135,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4490 u100 100),Z7779,(R u65 Z64 65)⟩,⟨Z911,Z5044,Z911,Z911⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5490 u91 91),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3455,Z6901,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z324 71),Z4741,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1100 u30 30),(R Z5171 u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2313,(R (R Z5692 u100 100) u127 127),Z2313,Z2313⟩,⟨Z3696,Z7038,Z3696,Z3696⟩⟩,⟨⟨Z493,(R Z4825 u127 127),Z493,Z493⟩,⟨Z1358,(R Z5298 u115 115),Z1358,Z1358⟩,⟨Z2669,Z5840,Z2669,Z2669⟩,⟨Z3876,Z7278,Z3876,Z3876⟩⟩,⟨⟨(R u94 Z695 94),Z4926,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1759 u100 100),Z5400,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2899 u64 64),Z6771,(R Z2899 u64 64),(R Z2899 u64 64)⟩,⟨(R Z4235 u115 115),Z7482,(R Z4235 u115 115),(R Z4235 u115 115)⟩⟩⟩,⟨⟨⟨Z141,(R Z4591 u107 107),(R Z7810 u116 116),Z141⟩,⟨Z971,(R Z5073 u91 91),Z971,Z971⟩,⟨(R u71 Z2016 71),Z5532,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3522,Z6924,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z341 7),Z4761,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R Z5199 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2411,(R (R Z5720 u107 107) u115 115),Z2411,Z2411⟩,⟨Z3756,Z7074,Z3756,Z3756⟩⟩,⟨⟨(R u28 Z552 28),(R Z4854 u115 115),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u94 Z1481 94),(R (R Z5322 u91 91) u115 115),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2735,Z6067,Z2735,Z2735⟩,⟨(R Z3990 u91 91),Z7336,(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4952 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5424 u91 91),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u57 Z2947 57),Z6809,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4296 u115 115),(R Z7550 u116 116),(R Z4296 u115 115),(R Z4296 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4347 u91 91),Z7622,(R u1 Z17 1)⟩,⟨(R Z807 u96 96),(R Z4999 u100 100),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1902,(R Z5458 u91 91),Z1902,Z1902⟩,⟨Z3352,Z6857,Z3352,Z3352⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4656 u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z999,(R (R Z5101 u91 91) u127 127),Z999,Z999⟩,⟨Z2076,(R Z5656 u100 100),Z2076,Z2076⟩,⟨Z3596,Z6968,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z418 65),(R Z4784 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1193 32),(R Z5247 u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u108 Z2485 108),(R Z5779 u115 115),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3800,Z7195,Z3800,Z3800⟩⟩,⟨⟨Z629,Z4880,Z629,Z629⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z5366,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u62 Z2792 62),(R Z6683 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R Z4074 u100 100),Z7396,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4400,Z7698,(R u65 Z33 65)⟩,⟨Z885,(R Z5026 u107 107),Z885,Z885⟩,⟨(R Z1945 u46 46),(R (R (R Z5476 u91 91) u107 107) u115 115),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3422,Z6887,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z302 7),Z4712,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1070,Z5150,Z1070,Z1070⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z5675 u100 100) u107 107) u115 115),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨Z3658,(R Z7007 u116 116),Z3658,Z3658⟩⟩,⟨⟨Z478,(R Z4803 u91 91),Z478,Z478⟩,⟨(R u57 Z1248 57),Z5273,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R (R Z5810 u107 107) u115 115) u127 127),(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R (R Z2610 u113 113) u116 116) u122 122)⟩,⟨Z3831,Z7260,Z3831,Z3831⟩⟩,⟨⟨Z657,(R Z4902 u127 127),Z657,Z657⟩,⟨Z1723,(R (R Z5385 u107 107) u115 115),Z1723,Z1723⟩,⟨Z2855,Z6741,Z2855,Z2855⟩,⟨Z4160,Z7456,Z4160,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4511 u100 100) u127 127),(R Z7785 u116 116),(R u65 Z68 65)⟩,⟨Z938,(R (R Z5050 u115 115) u127 127),Z938,Z938⟩,⟨(R u7 Z1986 7),(R Z5495 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3470,Z6906,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z328 71),(R Z4746 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1104 94),Z5175,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z2320 u46 46),(R (R Z5697 u100 100) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3712,(R Z7051 u116 116),Z3712,Z3712⟩⟩,⟨⟨Z515,(R Z4841 u100 100),Z515,Z515⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5303 u115 115),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2676,(R Z5849 u127 127),Z2676,Z2676⟩,⟨Z3880,Z7295,Z3880,Z3880⟩⟩,⟨⟨(R u7 Z710 7),Z4931,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1764 u100 100),Z5405,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2914,Z6784,Z2914,Z2914⟩,⟨(R Z4254 u91 91),Z7498,(R Z4254 u91 91),(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4602 u107 107) u115 115),(R Z7821 u116 116),Z163⟩,⟨(R u28 Z975 28),(R Z5079 u107 107),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2022 71),(R Z5541 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3533,(R Z6930 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u71 Z361 71),Z4765,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),Z5204,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2423,Z5739,Z2423,Z2423⟩,⟨Z3761,Z7087,Z3761,Z3761⟩⟩,⟨⟨(R u28 Z560 28),Z4860,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5328 u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2744,Z6213,Z2744,Z2744⟩,⟨(R Z4002 u100 100),Z7348,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4958 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1824,(R Z5428 u91 91),Z1824,Z1824⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6815,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4310 u127 127),Z7577,(R Z4310 u127 127),(R Z4310 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4352 u91 91) u115 115),Z7631,(R u65 Z21 65)⟩,⟨Z811,Z5008,Z811,Z811⟩,⟨Z1914,(R (R Z5463 u91 91) u127 127),Z1914,Z1914⟩,⟨Z3359,Z6864,Z3359,Z3359⟩⟩,⟨⟨Z262,(R Z4670 u127 127),Z262,Z262⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5114 u127 127),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2080,(R (R Z5662 u100 100) u127 127),Z2080,Z2080⟩,⟨Z3615,Z6975,Z3615,Z3615⟩⟩,⟨⟨Z452,Z4789,Z452,Z452⟩,⟨Z1212,(R Z5251 u100 100),Z1212,Z1212⟩,⟨(R u57 Z2509 57),(R Z5785 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3806,Z7204,Z3806,Z3806⟩⟩,⟨⟨Z637,Z4885,Z637,Z637⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5372 u127 127),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2830,Z6713,Z2830,Z2830⟩,⟨(R Z4102 u115 115),Z7416,(R Z4102 u115 115),(R Z4102 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4411,(R Z7730 u116 116),(R u1 Z38 1)⟩,⟨Z899,Z5032,Z899,Z899⟩,⟨Z1951,(R Z5481 u91 91),Z1951,Z1951⟩,⟨Z3428,Z6892,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z314 7),(R Z4728 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1075,(R Z5156 u127 127),Z1075,Z1075⟩,⟨(R (R Z2212 u44 44) u59 59),(R (R Z5682 u100 100) u115 115),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨Z3670,Z7019,Z3670,Z3670⟩⟩,⟨⟨Z485,(R Z4807 u91 91),Z485,Z485⟩,⟨(R Z1313 u30 30),(R (R Z5280 u107 107) u115 115),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2619,Z5820,Z2619,Z2619⟩,⟨Z3840,Z7265,Z3840,Z3840⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4912 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1735,Z5390,Z1735,Z1735⟩,⟨(R (R Z2876 u115 115) u127 127),Z6755,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩,⟨Z4191,Z7461,Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4532,Z7795,(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R Z5061 u100 100),Z943,Z943⟩,⟨(R u7 Z1993 7),(R (R Z5500 u91 91) u115 115),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3500,Z6911,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z332 71),Z4751,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 Z1113 94),(R Z5182 u127 127),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5702 u100 100),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3718,Z7060,Z3718,Z3718⟩⟩,⟨⟨(R Z541 u107 107),(R Z4845 u100 100),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1447,(R Z5313 u91 91),Z1447,Z1447⟩,⟨(R Z2688 u60 60),(R (R Z5856 u115 115) u127 127),(R Z2688 u60 60),(R Z2688 u60 60)⟩,⟨Z3884,Z7302,Z3884,Z3884⟩⟩,⟨⟨(R u7 Z719 7),(R Z4937 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R (R Z5411 u115 115) u127 127),Z1787,Z1787⟩,⟨(R (R Z2928 u118 118) u128 128),Z6790,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨(R Z4266 u100 100),Z7513,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z4619 u107 107) u127 127),Z7826,Z184⟩,⟨(R u28 Z979 28),Z5085,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2041,(R (R Z5558 u107 107) u127 127),Z2041,Z2041⟩,⟨Z3547,Z6935,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z365 71),Z4770,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),(R Z5211 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5749 u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3775,Z7142,Z3775,Z3775⟩⟩,⟨⟨(R u108 Z579 108),Z4865,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5339 u127 127),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6337,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z4022,Z7367,Z4022,Z4022⟩⟩,⟨⟨Z758,(R Z4962 u91 91),Z758,Z758⟩,⟨Z1831,(R (R (R Z5445 u91 91) u100 100) u107 107),Z1831,Z1831⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6822,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R Z4316 u91 91),(R Z7586 u116 116),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4331 u91 91),(R Z7603 u116 116),(R u1 Z6 1)⟩,⟨(R u32 Z774 32),(R Z4992 u100 100),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1842 u44 44),(R (R Z5450 u91 91) u100 100),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z3234 u59 59) u64 64),Z6849,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R Z192 u100 100),Z4640,Z7841,(R Z192 u100 100)⟩,⟨(R u28 Z985 28),(R Z5092 u91 91),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2053,Z5574,Z2053,Z2053⟩,⟨Z3570,Z6943,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z370 71),Z4776,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R Z5216 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2453 u107 107) u127 127),Z5761,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3783,(R Z7156 u116 116),Z3783,Z3783⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4871 u107 107) u115 115),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u32 Z1560 32),(R Z5356 u100 100),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u62 Z2780 62),Z6515,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨(R Z4031 u115 115),Z7378,(R Z4031 u115 115),(R Z4031 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4367 u91 91) u127 127),Z7654,(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z5017,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1923,(R (R Z5468 u91 91) u115 115),Z1923,Z1923⟩,⟨Z3385,(R Z6872 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z288,(R Z4692 u127 127),Z288,Z288⟩,⟨Z1032,(R (R Z5133 u100 100) u115 115),Z1032,Z1032⟩,⟨(R u57 Z2095 57),(R (R Z5667 u100 100) u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3644,Z6987,Z3644,Z3644⟩⟩,⟨⟨Z461,(R Z4794 u115 115),Z461,Z461⟩,⟨(R Z1229 u96 96),Z5262,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2581,(R Z5796 u107 107),Z2581,Z2581⟩,⟨Z3824,(R Z7225 u116 116),Z3824,Z3824⟩⟩,⟨⟨Z647,Z4891,Z647,Z647⟩,⟨Z1659,(R Z5377 u115 115),Z1659,Z1659⟩,⟨Z2842,Z6724,Z2842,Z2842⟩,⟨(R Z4130 u91 91),Z7437,(R Z4130 u91 91),(R Z4130 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4478 u100 100) u107 107),(R Z7774 u116 116),(R u1 Z45 1)⟩,⟨Z906,(R Z5041 u127 127),Z906,Z906⟩,⟨(R Z1973 u118 118),(R (R Z5487 u91 91) u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3451,Z6898,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z320 71),Z4737,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,Z5166,Z1088,Z1088⟩,⟨(R u108 (R (R Z2290 u100 100) u107 107) 108),(R (R Z5688 u100 100) u115 115),(R u108 (R (R Z2290 u100 100) u107 107) 108),(R u108 (R (R Z2290 u100 100) u107 107) 108)⟩,⟨Z3689,Z7035,Z3689,Z3689⟩⟩,⟨⟨Z490,(R Z4814 u100 100),Z490,Z490⟩,⟨(R u28 Z1346 28),(R Z5293 u115 115),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2637 u59 59),(R Z5836 u127 127),(R Z2637 u59 59),(R Z2637 u59 59)⟩,⟨Z3873,Z7275,Z3873,Z3873⟩⟩,⟨⟨Z689,Z4921,Z689,Z689⟩,⟨Z1756,Z5397,Z1756,Z1756⟩,⟨Z2888,Z6761,Z2888,Z2888⟩,⟨Z4223,(R Z7472 u116 116),Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4566,Z7803,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z968 u91 91) u115 115),Z5067,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨(R u71 Z2010 71),(R (R Z5527 u100 100) u115 115),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3517,Z6920,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z337 7),Z4758,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R Z5193 u91 91),Z1129,Z1129⟩,⟨Z2404,Z5713,Z2404,Z2404⟩,⟨Z3737,Z7070,Z3737,Z3737⟩⟩,⟨⟨Z547,Z4851,Z547,Z547⟩,⟨(R Z1472 u30 30),(R Z5319 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2719,Z6029,Z2719,Z2719⟩,⟨Z3978,Z7327,Z3978,Z3978⟩⟩,⟨⟨(R u71 Z733 71),(R Z4947 u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5421 u91 91),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u57 Z2944 57),(R Z6804 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4284,(R Z7537 u116 116),Z4284,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4342 u91 91),Z7615,(R u1 Z14 1)⟩,⟨Z795,(R Z4996 u100 100),Z795,Z795⟩,⟨Z1897,(R (R Z5455 u91 91) u107 107),Z1897,Z1897⟩,⟨Z3326,(R Z6854 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4652,(R Z7852 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z989,(R Z5096 u91 91),Z989,Z989⟩,⟨Z2064,(R Z5653 u100 100),Z2064,Z2064⟩,⟨Z3593,Z6959,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z392 1),Z4780,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R (R Z5221 u91 91) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5775,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3789,Z7181,Z3789,Z3789⟩⟩,⟨⟨Z620,Z4876,Z620,Z620⟩,⟨Z1579,(R Z5360 u100 100),Z1579,Z1579⟩,⟨(R u62 Z2787 62),Z6633,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z4059,Z7387,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4391,Z7659,(R u65 Z30 65)⟩,⟨Z864,(R Z5022 u107 107),Z864,Z864⟩,⟨Z1931,(R (R Z5473 u91 91) u107 107),Z1931,Z1931⟩,⟨Z3412,Z6884,Z3412,Z3412⟩⟩,⟨⟨Z296,(R (R Z4706 u115 115) u127 127),Z296,Z296⟩,⟨Z1058,Z5145,Z1058,Z1058⟩,⟨(R Z2161 u46 46),(R (R Z5672 u100 100) u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3651,Z7003,Z3651,Z3651⟩⟩,⟨⟨Z469,(R Z4799 u91 91),Z469,Z469⟩,⟨(R Z1234 u96 96),(R Z5267 u127 127),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2586,(R Z5803 u107 107),Z2586,Z2586⟩,⟨Z3828,Z7257,Z3828,Z3828⟩⟩,⟨⟨Z652,(R (R Z4897 u115 115) u127 127),Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z5382 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2850,Z6732,Z2850,Z2850⟩,⟨Z4136,Z7443,Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4494 u100 100) u115 115),(R Z7780 u116 116),(R u65 Z65 65)⟩,⟨Z915,(R Z5046 u127 127),Z915,Z915⟩,⟨Z1977,(R Z5491 u91 91),Z1977,Z1977⟩,⟨Z3456,Z6902,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z325 71),(R Z4742 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1101 u30 30),Z5172,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2316 u46 46),(R (R Z5693 u100 100) u115 115),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3707,Z7044,Z3707,Z3707⟩⟩,⟨⟨Z503,(R Z4838 u100 100),Z503,Z503⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5299,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2670,(R Z5842 u127 127),Z2670,Z2670⟩,⟨Z3877,(R Z7285 u116 116),Z3877,Z3877⟩⟩,⟨⟨(R Z700 u110 110),Z4927,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1760 u100 100),(R Z5402 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2900 u64 64),Z6772,(R Z2900 u64 64),(R Z2900 u64 64)⟩,⟨(R Z4236 u115 115),(R Z7486 u116 116),(R Z4236 u115 115),(R Z4236 u115 115)⟩⟩⟩,⟨⟨⟨Z156,(R Z4594 u107 107),(R Z7815 u116 116),Z156⟩,⟨(R u28 Z972 28),(R Z5076 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2018 71),(R Z5533 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3527,Z6925,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z342 7),Z4762,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),Z5201,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2413,(R (R Z5724 u107 107) u127 127),Z2413,Z2413⟩,⟨Z3758,Z7075,Z3758,Z3758⟩⟩,⟨⟨(R u28 Z554 28),Z4856,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1487,(R Z5323 u91 91),Z1487,Z1487⟩,⟨Z2740,Z6175,Z2740,Z2740⟩,⟨(R Z3991 u91 91),Z7338,(R Z3991 u91 91),(R Z3991 u91 91)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4954 u91 91) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,(R Z5425 u91 91),Z1819,Z1819⟩,⟨(R (R u57 Z2948 57) u59 59),Z6811,(R (R u57 Z2948 57) u59 59),(R (R u57 Z2948 57) u59 59)⟩,⟨Z4300,(R Z7564 u116 116),Z4300,Z4300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4348 u91 91),(R Z7625 u116 116),(R u1 Z18 1)⟩,⟨(R Z808 u96 96),(R (R Z5001 u100 100) u127 127),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1903,(R (R Z5459 u91 91) u115 115),Z1903,Z1903⟩,⟨Z3353,Z6858,Z3353,Z3353⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4659,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1002,Z5108,Z1002,Z1002⟩,⟨(R Z2077 u100 100),(R Z5657 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3610,(R Z6969 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z424 65),Z4785,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1197 32),(R Z5248 u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u108 Z2487 108),(R Z5780 u115 115),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3801,Z7199,Z3801,Z3801⟩⟩,⟨⟨Z631,(R Z4882 u127 127),Z631,Z631⟩,⟨(R (R Z1603 u96 96) u127 127),Z5367,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2825,Z6685,Z2825,Z2825⟩,⟨(R Z4087 u107 107),Z7402,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4403 u115 115),Z7702,(R u65 Z34 65)⟩,⟨Z887,(R (R Z5028 u107 107) u127 127),Z887,Z887⟩,⟨(R Z1948 u46 46),(R (R Z5477 u91 91) u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3424,Z6888,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z304 7),(R Z4719 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1072,Z5151,Z1072,Z1072⟩,⟨Z2200,(R (R Z5676 u100 100) u107 107),Z2200,Z2200⟩,⟨Z3663,Z7008,Z3663,Z3663⟩⟩,⟨⟨Z480,(R (R Z4804 u91 91) u107 107),Z480,Z480⟩,⟨Z1288,Z5274,Z1288,Z1288⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R Z5815 u107 107) u127 127),(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,⟨Z3833,Z7262,Z3833,Z3833⟩⟩,⟨⟨Z663,(R Z4906 u91 91),Z663,Z663⟩,⟨Z1724,(R Z5386 u107 107),Z1724,Z1724⟩,⟨(R (R Z2872 u115 115) u127 127),Z6743,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩,⟨Z4163,Z7458,Z4163,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4514,Z7788,(R u65 Z69 65)⟩,⟨Z940,(R Z5053 u127 127),Z940,Z940⟩,⟨(R u7 Z1987 7),(R Z5496 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3471,Z6908,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z329 71),Z4747,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u94 Z1107 94),(R Z5177 u127 127),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2336,(R (R Z5698 u100 100) u115 115),Z2336,Z2336⟩,⟨Z3713,Z7055,Z3713,Z3713⟩⟩,⟨⟨Z519,(R Z4842 u100 100),Z519,Z519⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5304 u115 115),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2678,(R Z5851 u127 127),Z2678,Z2678⟩,⟨Z3881,Z7298,Z3881,Z3881⟩⟩,⟨⟨(R u7 Z713 7),(R Z4932 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,(R Z5407 u127 127),Z1765,Z1765⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6785,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨(R Z4256 u91 91),(R Z7499 u116 116),(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4603 u107 107) u115 115),Z7822,Z164⟩,⟨Z976,Z5081,Z976,Z976⟩,⟨(R u71 Z2023 71),Z5545,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3534,Z6931,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z362 71),(R Z4767 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R Z5207 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2425,Z5740,Z2425,Z2425⟩,⟨Z3762,Z7098,Z3762,Z3762⟩⟩,⟨⟨(R u28 Z563 28),Z4862,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5332,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2761,Z6273,Z2761,Z2761⟩,⟨Z4006,Z7350,Z4006,Z4006⟩⟩,⟨⟨(R u71 Z749 71),(R Z4959 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,(R (R Z5430 u91 91) u127 127),Z1825,Z1825⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6816 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R Z4311 u127 127),Z7579,(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4355 u91 91),Z7634,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z5011 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,(R (R Z5464 u91 91) u107 107),Z1919,Z1919⟩,⟨Z3372,Z6866,Z3372,Z3372⟩⟩,⟨⟨Z267,(R Z4671 u127 127),Z267,Z267⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5128 u100 100),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z2081 u100 100),(R (R Z5663 u100 100) u107 107),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3619,Z6977,Z3619,Z3619⟩⟩,⟨⟨Z453,(R Z4790 u107 107),Z453,Z453⟩,⟨Z1215,(R Z5252 u100 100),Z1215,Z1215⟩,⟨(R u57 Z2512 57),(R Z5787 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3818,Z7218,Z3818,Z3818⟩⟩,⟨⟨Z638,Z4886,Z638,Z638⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5373 u107 107),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2833,Z6715,Z2833,Z2833⟩,⟨(R Z4103 u115 115),(R Z7421 u116 116),(R Z4103 u115 115),(R Z4103 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4419 u127 127),Z7769,(R u1 Z39 1)⟩,⟨Z901,(R Z5035 u127 127),Z901,Z901⟩,⟨Z1954,(R Z5482 u91 91),Z1954,Z1954⟩,⟨Z3441,Z6893,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z315 7),Z4733,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,(R Z5158 u107 107),Z1076,Z1076⟩,⟨(R (R Z2213 u44 44) u59 59),(R Z5683 u100 100),(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,⟨Z3671,(R Z7020 u116 116),Z3671,Z3671⟩⟩,⟨⟨Z486,(R (R Z4808 u91 91) u115 115),Z486,Z486⟩,⟨(R u94 Z1331 94),Z5286,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2620,(R Z5823 u115 115),Z2620,Z2620⟩,⟨Z3854,Z7266,Z3854,Z3854⟩⟩,⟨⟨Z680,Z4914,Z680,Z680⟩,⟨Z1743,Z5391,Z1743,Z1743⟩,⟨(R (R Z2877 u115 115) u127 127),Z6756,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,⟨Z4192,Z7463,Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4535 u115 115),(R Z7796 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z944,Z5062,Z944,Z944⟩,⟨(R u7 Z1995 7),(R (R (R Z5502 u91 91) u115 115) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3501,Z6912,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z333 71),Z4752,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,(R Z5184 u115 115),Z1114,Z1114⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R Z5704 u100 100) u127 127),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3719,Z7061,Z3719,Z3719⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4846 u100 100),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1461,(R (R Z5315 u91 91) u100 100),Z1461,Z1461⟩,⟨Z2689,Z5857,Z2689,Z2689⟩,⟨Z3885,(R Z7305 u116 116),Z3885,Z3885⟩⟩,⟨⟨(R u7 Z720 7),(R Z4940 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,Z5412,Z1788,Z1788⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z6791 u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨(R Z4278 u107 107),(R Z7520 u116 116),(R Z4278 u107 107),(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨Z188,Z4628,(R Z7830 u116 116),Z188⟩,⟨Z980,(R Z5087 u127 127),Z980,Z980⟩,⟨Z2042,(R Z5565 u127 127),Z2042,Z2042⟩,⟨Z3550,Z6937,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z366 71),(R Z4772 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R Z5212 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2449 u107 107),(R Z5751 u127 127),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3776,(R Z7143 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u108 Z581 108),(R Z4867 u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5352 u100 100),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z6413,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,⟨Z4023,(R Z7368 u116 116),Z4023,Z4023⟩⟩,⟨⟨Z762,(R Z4963 u91 91),Z762,Z762⟩,⟨Z1834,(R (R Z5446 u91 91) u100 100),Z1834,Z1834⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6824,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨(R (R Z4322 u91 91) u100 100),Z7597,(R (R Z4322 u91 91) u100 100),(R (R Z4322 u91 91) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4334 u91 91) u107 107),Z7604,(R u1 Z7 1)⟩,⟨(R u32 Z777 32),(R (R Z4993 u100 100) u107 107),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1844 u44 44),(R (R Z5451 u91 91) u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z3235 u64 64),Z6850,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z194,(R Z4646 u127 127),(R Z7842 u116 116),Z194⟩,⟨Z986,(R (R Z5093 u91 91) u107 107),Z986,Z986⟩,⟨Z2055,(R Z5576 u127 127),Z2055,Z2055⟩,⟨Z3581,(R Z6944 u116 116),Z3581,Z3581⟩⟩,⟨⟨Z386,Z4777,Z386,Z386⟩,⟨(R u71 Z1171 71),(R (R Z5217 u91 91) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2454,Z5768,Z2454,Z2454⟩,⟨Z3784,(R Z7165 u116 116),Z3784,Z3784⟩⟩,⟨⟨(R Z593 u92 92),(R Z4872 u107 107),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u32 Z1563 32),(R Z5357 u100 100),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u62 Z2781 62),(R Z6525 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z4046 u127 127),Z7380,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4368 u91 91) u127 127),Z7655,(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z5018,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z5469 u91 91),Z1924,Z1924⟩,⟨Z3386,Z6875,Z3386,Z3386⟩⟩,⟨⟨Z293,(R Z4695 u115 115),Z293,Z293⟩,⟨Z1044,(R Z5135 u100 100),Z1044,Z1044⟩,⟨Z2136,(R Z5668 u100 100),Z2136,Z2136⟩,⟨Z3645,(R Z6990 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z462,Z4795,Z462,Z462⟩,⟨(R Z1230 u96 96),(R Z5263 u115 115),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2582,(R (R Z5797 u107 107) u115 115),Z2582,Z2582⟩,⟨Z3825,Z7227,Z3825,Z3825⟩⟩,⟨⟨Z649,(R Z4893 u127 127),Z649,Z649⟩,⟨(R u1 Z1663 1),Z5378,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2843,Z6725,Z2843,Z2843⟩,⟨(R Z4131 u91 91),Z7439,(R Z4131 u91 91),(R Z4131 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4483 u100 100),Z7775,(R u65 Z62 65)⟩,⟨Z908,(R Z5042 u115 115),Z908,Z908⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5488 u91 91),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3452,(R Z6899 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z321 71),(R Z4739 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1097 u30 30),(R Z5167 u115 115),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2295,(R Z5689 u100 100),Z2295,Z2295⟩,⟨Z3690,(R Z7036 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z491,Z4820,Z491,Z491⟩,⟨(R u28 Z1347 28),Z5294,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2638 u59 59),(R Z5838 u115 115),(R Z2638 u59 59),(R Z2638 u59 59)⟩,⟨Z3874,(R Z7276 u116 116),Z3874,Z3874⟩⟩,⟨⟨(R u94 Z690 94),(R Z4922 u91 91),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1757,(R Z5398 u115 115),Z1757,Z1757⟩,⟨Z2890,(R Z6762 u116 116),Z2890,Z2890⟩,⟨Z4224,Z7473,Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4571 u115 115),(R Z7806 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z969 u91 91) u115 115),Z5070,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R u71 Z2012 71),(R Z5529 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3519,Z6921,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z339 7),(R Z4759 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R Z5196 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2407,Z5714,Z2407,Z2407⟩,⟨Z3739,Z7071,Z3739,Z3739⟩⟩,⟨⟨(R u28 Z549 28),Z4852,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u94 Z1475 94),(R Z5320 u91 91),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2726,Z6031,Z2726,Z2726⟩,⟨Z3979,Z7329,Z3979,Z3979⟩⟩,⟨⟨(R u71 Z736 71),Z4948,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R Z5422 u91 91) u107 107),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R u57 Z2945 57),Z6806,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4294 u115 115),Z7538,(R Z4294 u115 115),(R Z4294 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4343 u91 91),(R Z7616 u116 116),(R u1 Z15 1)⟩,⟨(R Z805 u96 96),(R (R Z4997 u100 100) u115 115),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1899,(R Z5456 u91 91),Z1899,Z1899⟩,⟨Z3335,Z6855,Z3335,Z3335⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4654 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z990 28),(R (R Z5097 u91 91) u115 115),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2070,(R (R Z5654 u100 100) u107 107),Z2070,Z2070⟩,⟨Z3594,Z6962,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z398 1),Z4781,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R Z5223 u100 100),Z1182,Z1182⟩,⟨(R (R Z2478 u46 46) u64 64),Z5776,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3795,Z7189,Z3795,Z3795⟩⟩,⟨⟨Z621,Z4877,Z621,Z621⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5362 u100 100) u127 127),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u62 Z2789 62),Z6653,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨(R Z4063 u91 91),Z7389,(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4392,Z7668,(R u65 Z31 65)⟩,⟨Z877,(R (R Z5024 u107 107) u115 115),Z877,Z877⟩,⟨Z1936,(R (R Z5474 u91 91) u107 107),Z1936,Z1936⟩,⟨Z3413,Z6885,Z3413,Z3413⟩⟩,⟨⟨Z297,(R (R Z4707 u115 115) u127 127),Z297,Z297⟩,⟨Z1060,(R Z5147 u127 127),Z1060,Z1060⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5673 u100 100) u107 107),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3653,Z7004,Z3653,Z3653⟩⟩,⟨⟨Z473,(R (R Z4801 u91 91) u100 100),Z473,Z473⟩,⟨(R u57 Z1239 57),Z5271,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R (R Z5806 u107 107) u127 127),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122)⟩,⟨Z3829,Z7258,Z3829,Z3829⟩⟩,⟨⟨Z653,Z4898,Z653,Z653⟩,⟨(R u65 Z1698 65),(R Z5383 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2851,Z6733,Z2851,Z2851⟩,⟨(R Z4142 u100 100),Z7453,(R Z4142 u100 100),(R Z4142 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4495 u100 100) u115 115),Z7781,(R u65 Z66 65)⟩,⟨Z917,(R Z5047 u115 115),Z917,Z917⟩,⟨(R u7 Z1981 7),(R (R Z5493 u91 91) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3458,Z6903,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z326 71),Z4743,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1102 u30 30),(R Z5173 u115 115),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2318 u46 46),(R Z5694 u100 100),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3708,Z7046,Z3708,Z3708⟩⟩,⟨⟨Z512,(R Z4839 u100 100),Z512,Z512⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5300,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2672,(R Z5843 u115 115),Z2672,Z2672⟩,⟨Z3878,(R Z7292 u116 116),Z3878,Z3878⟩⟩,⟨⟨Z705,(R Z4928 u107 107),Z705,Z705⟩,⟨(R Z1761 u100 100),(R Z5403 u115 115),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2902 u64 64),Z6774,(R Z2902 u64 64),(R Z2902 u64 64)⟩,⟨(R Z4251 u127 127),(R Z7488 u116 116),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨Z160,(R Z4595 u107 107),(R Z7817 u116 116),Z160⟩,⟨Z973,Z5077,Z973,Z973⟩,⟨(R u71 Z2019 71),Z5536,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3528,Z6927,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z343 7),(R Z4763 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z5202,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2418,Z5734,Z2418,Z2418⟩,⟨Z3759,Z7077,Z3759,Z3759⟩⟩,⟨⟨Z557,(R Z4858 u127 127),Z557,Z557⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5324 u91 91),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2741,Z6197,Z2741,Z2741⟩,⟨(R Z3992 u91 91),Z7340,(R Z3992 u91 91),(R Z3992 u91 91)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4956 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1821,(R (R Z5426 u91 91) u115 115),Z1821,Z1821⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6812,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4303,Z7569,Z4303,Z4303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4350 u91 91) u115 115),Z7626,(R u65 Z19 65)⟩,⟨(R Z809 u96 96),Z5006,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1905,(R Z5460 u91 91),Z1905,Z1905⟩,⟨Z3355,Z6860,Z3355,Z3355⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4663,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1008,Z5109,Z1008,Z1008⟩,⟨(R Z2078 u100 100),(R (R Z5658 u100 100) u115 115),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3611,Z6970,Z3611,Z3611⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4787 u100 100),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u32 Z1200 32),(R (R Z5249 u100 100) u107 107),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 Z2498 108),(R (R Z5782 u115 115) u127 127),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3803,(R Z7200 u116 116),Z3803,Z3803⟩⟩,⟨⟨Z632,Z4883,Z632,Z632⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z5368 u115 115),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2826,Z6705,Z2826,Z2826⟩,⟨Z4095,Z7404,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4404 u115 115),(R Z7703 u116 116),(R u1 Z36 1)⟩,⟨Z892,Z5029,Z892,Z892⟩,⟨(R Z1949 u46 46),(R (R Z5478 u91 91) u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3425,Z6889,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z305 7),(R Z4720 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1073,(R Z5152 u115 115),Z1073,Z1073⟩,⟨Z2207,(R (R (R Z5679 u100 100) u107 107) u127 127),Z2207,Z2207⟩,⟨Z3665,(R Z7014 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z481,(R Z4805 u91 91),Z481,Z481⟩,⟨(R u28 Z1291 28),(R Z5276 u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5817,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3835,(R Z7263 u116 116),Z3835,Z3835⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4909 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1726,(R Z5387 u107 107),Z1726,Z1726⟩,⟨(R (R Z2873 u115 115) u127 127),Z6749,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩,⟨Z4180,(R Z7459 u116 116),Z4180,Z4180⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4518 u107 107),(R Z7789 u116 116),(R u65 Z70 65)⟩,⟨Z941,(R Z5055 u127 127),Z941,Z941⟩,⟨(R u7 Z1990 7),(R (R Z5498 u91 91) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3489,Z6909,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z330 71),Z4748,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R Z5178 u115 115),Z1108,Z1108⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R Z5699 u100 100) u115 115),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3715,Z7056,Z3715,Z3715⟩⟩,⟨⟨Z520,(R Z4843 u100 100),Z520,Z520⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5307,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2682,(R Z5853 u115 115),Z2682,Z2682⟩,⟨Z3882,Z7299,Z3882,Z3882⟩⟩,⟨⟨(R u7 Z714 7),Z4933,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1773,(R Z5408 u115 115),Z1773,Z1773⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6786,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨Z4259,Z7503,Z4259,Z4259⟩⟩⟩,⟨⟨⟨Z165,(R Z4611 u107 107),Z7824,Z165⟩,⟨Z977,Z5082,Z977,Z977⟩,⟨Z2030,Z5548,Z2030,Z2030⟩,⟨Z3545,Z6933,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z363 71),Z4768,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5208 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2429,(R Z5742 u127 127),Z2429,Z2429⟩,⟨Z3763,Z7137,Z3763,Z3763⟩⟩,⟨⟨(R u108 Z576 108),(R Z4863 u115 115),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5333,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),Z6313,(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,⟨(R Z4014 u107 107),Z7363,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4960 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1828,(R (R Z5443 u91 91) u100 100),Z1828,Z1828⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6817,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4312 u127 127),Z7581,(R Z4312 u127 127),(R Z4312 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4356 u91 91),(R Z7641 u116 116),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z5014,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1920,(R Z5465 u91 91),Z1920,Z1920⟩,⟨Z3375,(R Z6867 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z268,(R Z4675 u115 115),Z268,Z268⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5129 u100 100) u107 107),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z2082 u100 100),(R Z5664 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3620,Z6979,Z3620,Z3620⟩⟩,⟨⟨Z456,Z4791,Z456,Z456⟩,⟨Z1221,(R (R Z5253 u100 100) u115 115),Z1221,Z1221⟩,⟨(R u57 Z2518 57),(R Z5790 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3821,Z7220,Z3821,Z3821⟩⟩,⟨⟨Z641,(R Z4888 u127 127),Z641,Z641⟩,⟨(R u32 Z1614 32),Z5374,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2834,Z6716,Z2834,Z2834⟩,⟨(R Z4104 u115 115),Z7422,(R Z4104 u115 115),(R Z4104 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4420 u127 127),Z7770,(R u1 Z40 1)⟩,⟨Z903,Z5036,Z903,Z903⟩,⟨Z1957,(R (R Z5483 u91 91) u115 115),Z1957,Z1957⟩,⟨Z3443,Z6894,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z317 7),Z4734,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R Z5159 u107 107),Z1077,Z1077⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z5684 u100 100),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3672,Z7021,Z3672,Z3672⟩⟩,⟨⟨Z487,(R Z4809 u91 91),Z487,Z487⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z5287 u115 115),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨Z2623,(R Z5827 u127 127),Z2623,Z2623⟩,⟨Z3861,Z7267,Z3861,Z3861⟩⟩,⟨⟨(R u94 Z681 94),Z4917,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1744,Z5393,Z1744,Z1744⟩,⟨Z2878,Z6757,Z2878,Z2878⟩,⟨(R Z4195 u91 91),(R Z7466 u116 116),(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4536 u115 115),Z7798,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u91 91),(R Z5064 u107 107),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u7 Z1996 7),(R (R Z5505 u91 91) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3503,Z6916,Z3503,Z3503⟩⟩,⟨⟨Z334,(R Z4753 u91 91),Z334,Z334⟩,⟨(R u94 Z1116 94),(R (R Z5186 u115 115) u127 127),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R Z2347 u105 105) u125 125),(R (R Z5706 u100 100) u127 127),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3722,Z7063,Z3722,Z3722⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z4848 u100 100) u127 127),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1469 u30 30),(R Z5316 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2690 u60 60),(R Z5859 u127 127),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3886,Z7321,Z3886,Z3886⟩⟩,⟨⟨(R u7 Z722 7),Z4941,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1790,(R Z5414 u127 127),Z1790,Z1790⟩,⟨(R u57 Z2936 57),Z6793,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z4279 u107 107),Z7531,(R Z4279 u107 107),(R Z4279 u107 107)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4631 u115 115),Z7831,(R Z189 u100 100)⟩,⟨Z982,(R Z5088 u91 91),Z982,Z982⟩,⟨Z2044,Z5566,Z2044,Z2044⟩,⟨Z3551,Z6938,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z367 71),Z4773,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R (R Z5213 u91 91) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5753 u107 107),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3778,Z7144,Z3778,Z3778⟩⟩,⟨⟨Z583,(R Z4868 u107 107),Z583,Z583⟩,⟨Z1553,(R Z5353 u100 100),Z1553,Z1553⟩,⟨(R (R Z2771 u113 113) u125 125),Z6415,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,⟨Z4024,Z7369,Z4024,Z4024⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z4965 u91 91) u127 127),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1837,(R (R Z5447 u91 91) u100 100),Z1837,Z1837⟩,⟨Z3231,Z6832,Z3231,Z3231⟩,⟨(R (R Z4324 u91 91) u100 100),Z7598,(R (R Z4324 u91 91) u100 100),(R (R Z4324 u91 91) u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27327 ok27327)
