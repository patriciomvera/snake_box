import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s30039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8264952078723155656732) (lf 57349) (lf 57349)) (node (lf 128654404575394) (lf 9150611983537613340730) (lf 128654404575394) (lf 128654404575394)) (node (lf 8707800064226900869260) (lf 1130512369530224682) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1728691) (lf 7453205266386399789082) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 8633886968994110799916) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930791) (lf 9150639015030982262860) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348821) (lf 5903588682303826657288) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 93465468403754) (lf 3227913) (lf 3227913))) (node (node (lf 5973155873) (lf 8633895980591412068404) (lf 5973155873) (lf 5973155873)) (node (lf 104466222612640) (lf 9150639029324633423974) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332690018337) (lf 6051207673089068548108) (lf 53332690018337) (lf 53332690018337)) (lf 3440955)) (node (node (lf 15100813469) (lf 9150485880549023481910) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964805) (lf 1130511268676403222) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738633) (lf 7305649324896429572116) (lf 66527500738633) (lf 66527500738633)) (lf 3506539))) (node (node (node (lf 872488965) (lf 7822257242551085383708) (lf 872488965) (lf 872488965)) (node (lf 1062944631225090188) (lf 9150539933640156676168) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396576851988690042896) (lf 16442523696) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986667575) (lf 87966836195360) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 837764097147093036) (lf 12013707411) (lf 12013707411)) (node (lf 8120639543) (lf 9150611997831264501844) (lf 8120639543) (lf 8120639543)) (node (lf 66526963769417) (lf 6051207670890045292552) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277079) (lf 8191246182614638837816) (lf 3277079) (lf 3277079))) (node (node (lf 12550627475) (lf 8265060178308352278580) (lf 12550627475) (lf 12550627475)) (node (lf 14161633475) (lf 137997836484616) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 7453223273088327909388) (lf 7181492323) (lf 7181492323)) (lf 3342663)) (node (node (lf 55528894341157) (lf 9150539923744552026166) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852041) (lf 1130504671874973722) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411765419) (lf 7231979442191768993812) (lf 131407411765419) (lf 131407411765419)) (lf 3539321))) (node (node (node (lf 13221798021) (lf 918820094346887196) (lf 13221798021) (lf 13221798021)) (node (lf 167129056133136) (lf 1026930674659786824) (lf 167129056133136) (lf 167129056133136)) (node (lf 14430134467) (lf 1130534361105285182) (lf 14430134467) (lf 14430134467)) (node (lf 136905708437688) (lf 828752498369429540) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117110136283269) (lf 8412670155297269645356) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911276715) (lf 8486529212276024311894) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675210) (lf 7453250292487068925960) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277089) (lf 891820484265033796) (lf 3277089) (lf 3277089))) (node (node (lf 86322065875085) (lf 8265123228703135580212) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747322053) (lf 1130496974353940492) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603338648727339044) (lf 7674674273965792755724) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3473749)) (node (node (lf 10846928735012479320070) (lf 9150611981338590085174) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99739700883462732043010058) (lf 1130512368859136032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 999880487445659668) (lf 69826438324327) (lf 69826438324327)) (lf 1053941275965161483))) (node (node (node (lf 80999653353768227677749252) (lf 8486529180390187106332) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339638579237) (lf 9150548943038434689100) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653250196) (lf 1130525565817438282) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8523735103) (lf 8781478932684030279718) (lf 8523735103) (lf 8523735103))) (node (node (lf 1543675913) (lf 8486529189186280128556) (lf 1543675913) (lf 1543675913)) (node (lf 12684992669) (lf 1117012562812010586) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 5903624713299868942348) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 114356189331536) (lf 3178801) (lf 3178801))) (node (node (lf 1564833) (lf 1053941277307781172) (lf 1564833) (lf 1564833)) (node (lf 56630687899719) (lf 1130507970007253012) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798918) (lf 76972793987084) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375461)) (node (node (lf 11141415048) (lf 8043735281518988918842) (lf 11141415048) (lf 11141415048)) (node (lf 1495239061920104460) (lf 134701180977188) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 679987) (lf 82469278056470) (lf 679987) (lf 679987)) (lf 125352782102539)))) (node (node (node (node (lf 286731) (lf 9150395794262824747036) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 9150639005135377612858) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 138000118513706) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 6789149501329412243482) (lf 2007253) (lf 2007253))) (node (node (lf 3288473609) (lf 7822239236948668891180) (lf 3288473609) (lf 3288473609)) (node (lf 93696104703966975552176150) (lf 8412679184486756958292) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348809) (lf 630578720528236552) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 107758045659184) (lf 3195149) (lf 3195149))) (node (node (lf 10330573028833030733832) (lf 8264979113515059462196) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1597507) (lf 1103458883646619656) (lf 1597507) (lf 1597507)) (node (lf 12986944728738332016672) (lf 7305586270103599759372) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3162431)) (node (node (lf 2886000675) (lf 8265060179407863906358) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874311) (lf 134700241453078) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621361843598311496) (lf 6789149498030877360148) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 7527172387765978988572) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 8412679177889687191624) (lf 3288719403) (lf 3288719403)) (node (lf 15101206733) (lf 1130525564609478712) (lf 15101206733) (lf 15101206733)) (node (lf 16577781975) (lf 891800693055733792) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 8633977040986658373676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515703) (lf 1035944470984310868) (lf 1515703) (lf 1515703)) (node (lf 1794139) (lf 675614716802023432) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 909828285704781880) (lf 3522841) (lf 3522841))) (node (node (lf 981886983818403986) (lf 9150503893848021368884) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 46734412128323) (lf 1130514566271811592) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789603) (lf 6789149493632830849036) (lf 15369789603) (lf 15369789603)) (lf 3375437)) (node (node (lf 15369281699) (lf 963870384271835190) (lf 15369281699) (lf 15369281699)) (node (lf 99135754527523827993837576) (lf 1130514567479771162) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9224435015574619766954) (lf 7453367392674450538516) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3359103))) (node (node (node (lf 581639) (lf 8634031075386093895708) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 1053952272424058952) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 1103503967650562116) (lf 1744981) (lf 1744981)) (node (lf 2056379) (lf 936838888352776228) (lf 2056379) (lf 2056379))) (node (node (lf 954862087049461892) (lf 954857687458938924) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150619963546) (lf 1035945570495938646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 828737104132898824) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227943) (lf 936856481612562500) (lf 3227943) (lf 3227943))) (node (node (lf 103914654638221) (lf 8486511179185817124916) (lf 103914654638221) (lf 103914654638221)) (node (lf 125907571875973) (lf 1130514566540247052) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307497435301) (lf 7453340366678639755276) (lf 130307497435301) (lf 130307497435301)) (lf 3408215)) (node (node (lf 88859811120685952352403462) (lf 9150639002936354357302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 137999447425056) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040935654) (lf 6789122477532624715798) (lf 16040935654) (lf 16040935654)) (lf 1116994970222805003))) (node (node (node (lf 112710479093893) (lf 9150620974244193681436) (lf 112710479093893) (lf 112710479093893)) (node (lf 11363446580124630417428) (lf 981896877409255500) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48934106488855) (lf 1130525566220091472) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040505) (lf 882798990016774186) (lf 1040505) (lf 1040505))) (node (node (lf 3825475607) (lf 8634112148975479734316) (lf 3825475607) (lf 3825475607)) (node (lf 1432179320012849198) (lf 1026943868799320160) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 69825498701903) (lf 666609713886167052) (lf 69825498701903) (lf 69825498701903)) (lf 3309873)) (node (node (lf 1826971) (lf 8043618185729653817398) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768226848774) (lf 134700107366420) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 7674521155976508391444) (lf 135805726941383) (lf 135805726941383)) (lf 3506533)) (node (node (lf 32438747504683) (lf 954865384040333370) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510062301387) (lf 1130496976098770982) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007267) (lf 7674728322658879438870) (lf 2007267) (lf 2007267)) (lf 6715389547731715719196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822239228152575868956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 8486421118188385828936) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 138001863180336) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 882790196339834906) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 9150404810258172526636) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 981901275455766612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 6789068426640514777096) (lf 5973401673) (lf 5973401673)) (node (lf 3326221) (lf 6980042800) (lf 3326221) (lf 3326221))) (node (node (lf 10404368996933625331722) (lf 7527172400960118521908) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 5033746499) (lf 1130488177992351752) (lf 5033746499) (lf 5033746499)) (node (lf 123709958095056) (lf 8191029985643268849676) (lf 123709958095056) (lf 123709958095056)) (lf 3309887)) (node (node (lf 15235063971) (lf 9150503894947532996662) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 134700241584150) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545429098570) (lf 7453250299084138692628) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506547))) (node (node (node (lf 10000343173) (lf 8633977032190565351452) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 9150566955237920948296) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 1130514569895690302) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 6789149506826970382372) (lf 2039929) (lf 2039929))) (node (node (lf 5704687637) (lf 8043699245025388494892) (lf 5704687637) (lf 5704687637)) (node (lf 1531963) (lf 8412697199984778100822) (lf 1531963) (lf 1531963)) (node (lf 1558297154224209946) (lf 720650713075810312) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293467) (lf 999900278654959672) (lf 3293467) (lf 3293467))) (node (node (lf 15944730714125) (lf 8486457135990288580660) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 134699302060040) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 765688908372852748) (lf 15772442819) (lf 15772442819)) (lf 3539277)) (node (node (lf 11611185285) (lf 981884782781349942) (lf 11611185285) (lf 11611185285)) (node (lf 114912455598217) (lf 1130534358689366042) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 882786897804951572) (lf 15906726061) (lf 15906726061)) (lf 810742494416699403))) (node (node (node (lf 13490004101) (lf 9150548916650155622428) (lf 13490004101) (lf 13490004101)) (node (lf 12148170899) (lf 8412670172889455689804) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 134703462678598) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 828753594659766310) (lf 2007277) (lf 2007277))) (node (node (lf 5838921751) (lf 963864886713696300) (lf 5838921751) (lf 5838921751)) (node (lf 12685107381) (lf 9150593986731289870426) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 7674737322161552801800) (lf 14832853149) (lf 14832853149)) (node (lf 3162411) (lf 936857580050448454) (lf 3162411) (lf 3162411))) (node (node (lf 6936696433977169445004) (lf 8486529193584326639668) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125908377182341) (lf 1130525561656688652) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 8191237151226128269324) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440987)) (node (node (lf 127005875298467) (lf 7896107285733515526202) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053962173263995074) (lf 137999447556128) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15973843152) (lf 738672808166719510) (lf 15973843152) (lf 15973843152)) (lf 1053954470104891403))) (node (node (node (lf 112161729912964) (lf 1116978477951549468) (lf 112161729912964) (lf 112161729912964)) (node (lf 99517816152213) (lf 9150593979034708475980) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 16442523736) (lf 118211661586583) (lf 118211661586583)) (node (lf 3252619) (lf 828755796904312874) (lf 3252619) (lf 3252619))) (node (node (lf 5973155863) (lf 1053936879261270060) (lf 5973155863) (lf 5973155863)) (node (lf 1564859) (lf 9150639026026098540640) (lf 1564859) (lf 1564859)) (node (lf 123710025195735) (lf 7305577262904345001996) (lf 123710025195735) (lf 123710025195735)) (lf 3473717)) (node (node (lf 999903581619568790) (lf 9150422830154240180278) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 127008023044291) (lf 1130493676490096662) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846502) (lf 7453205263087864905748) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211625)) (node (node (lf 58827831861283) (lf 963872583295090746) (lf 58827831861283) (lf 58827831861283)) (node (lf 121510062301381) (lf 1130507971215212582) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023651) (lf 7674755344256643710998) (lf 2023651) (lf 2023651)) (lf 8264916049926136627228)))) (node (node (node (node (lf 1335443) (lf 8633895967397272535068) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 7896161336625625464904) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 16442392624) (lf 7449862223) (lf 7449862223)) (node (lf 8523800663) (lf 738678305724858400) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 8043618180232095678508) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 9150593983432754987092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 666607517547266056) (lf 6510288981) (lf 6510288981)) (node (lf 3260687) (lf 7453367412465659838520) (lf 3260687) (lf 3260687))) (node (node (lf 14698127515) (lf 8412616116499787612212) (lf 14698127515) (lf 14698127515)) (node (lf 15235326147) (lf 1130493675550572552) (lf 15235326147) (lf 15235326147)) (node (lf 123709823778976) (lf 693631314334793740) (lf 123709823778976) (lf 123709823778976)) (lf 3162439)) (node (node (lf 12013887651) (lf 8265096208204882935862) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745221) (lf 1130493676758532122) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407546245323) (lf 81370840170516) (lf 131407546245323) (lf 131407546245323)) (lf 3408249))) (node (node (node (lf 11074117765) (lf 7896125283639350624284) (lf 11074117765) (lf 11074117765)) (node (lf 1369121227842879504) (lf 1008916276150272072) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698586323) (lf 1103503967247908926) (lf 14698586323) (lf 14698586323)) (node (lf 66527500640313) (lf 765702103586127908) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 117110136283283) (lf 8633995055385167888428) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814563866) (lf 8412724221582542372950) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 121510733373595) (lf 738665111585325064) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490077) (lf 936853182003937342) (lf 3490077) (lf 3490077))) (node (node (lf 1279038238836817932) (lf 8043744285419708792884) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907571876035) (lf 1130491476795719692) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139264581) (lf 999876089398820876) (lf 57731139264581) (lf 57731139264581)) (lf 3342673)) (node (node (lf 15369281669) (lf 9150593966940080570422) (lf 15369281669) (lf 15369281669)) (node (lf 114362699776136) (lf 137999447097376) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906676941) (lf 891794097059708948) (lf 15906676941) (lf 15906676941)) (lf 918833285130780683))) (node (node (node (lf 352267) (lf 8486511165991677591580) (lf 352267) (lf 352267)) (node (lf 12550824099) (lf 954875279644983372) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653364932) (lf 1130534361642156102) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1941693) (lf 7674674288259443916838) (lf 1941693) (lf 1941693))) (node (node (lf 118209782145171) (lf 8486511174787770613804) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548461) (lf 9150621008329054142554) (lf 1548461) (lf 1548461)) (node (lf 14832804045) (lf 936823496263729160) (lf 14832804045) (lf 14832804045)) (node (lf 3440941) (lf 936859779073704010) (lf 3440941) (lf 3440941))) (node (node (lf 8117414155484147122316) (lf 8634112153373526245428) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670170696942895236) (lf 1103472078591655956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616135) (lf 909804097522712588) (lf 61029942616135) (lf 61029942616135)) (lf 3277151)) (node (node (lf 12416508041) (lf 8043699252721969889338) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921869) (lf 1130507971080994852) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 765694403246637078) (lf 974931) (lf 974931)) (lf 1117012562409111563))) (node (node (node (lf 647185) (lf 7822230229749414133804) (lf 647185) (lf 647185)) (node (lf 9002857885867424759956) (lf 9150611993433217990732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 134705073422430) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3350935) (lf 909820589123387434) (lf 3350935) (lf 3350935))) (node (node (lf 5972860937) (lf 7822239241346715402292) (lf 5972860937) (lf 5972860937)) (node (lf 12819341473) (lf 1035953267077333092) (lf 12819341473) (lf 12819341473)) (node (lf 123160269373654) (lf 8191020978444014092300) (lf 123160269373654) (lf 123160269373654)) (lf 3408183)) (node (node (lf 1297089471455658000) (lf 8043681236124437119030) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 126458200129735) (lf 137998776008726) (lf 126458200129735) (lf 126458200129735)) (node (lf 9076870067985174806694) (lf 738671705970737172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359083)) (node (node (lf 102815948431523) (lf 8486511182484352008250) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323533) (lf 1130525563401519142) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056403) (lf 82470352125974) (lf 2056403) (lf 2056403)) (lf 9150359765465805717532))))) (node (node (node (node (node (lf 155653) (lf 8412526031313100505116) (lf 155653) (lf 155653)) (node (lf 128655344107691) (lf 1026922978078392378) (lf 128655344107691) (lf 128655344107691)) (node (lf 8707854109071898132620) (lf 1130514568553513002) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056518695862450) (lf 720660608680460314) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 9150395803058917769260) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1053954471447314508) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 6051162634893771505672) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293449) (lf 1071950177185234986) (lf 3293449) (lf 3293449))) (node (node (lf 5973155849) (lf 9150404814656219037748) (lf 5973155849) (lf 5973155849)) (node (lf 12752224416) (lf 1053968765098475622) (lf 12752224416) (lf 12752224416)) (node (lf 6510288977) (lf 6272568601973985820684) (lf 6510288977) (lf 6510288977)) (lf 3473723)) (node (node (lf 1335331) (lf 900819989488533558) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 1130512368188047382) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004680) (lf 738671708655091732) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539307))) (node (node (node (lf 1409359877) (lf 8486340029205837201436) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763674252) (lf 954873080621727816) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396644407632502259728) (lf 16845176880) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130791) (lf 828750298272432160) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 7527172396562072010796) (lf 14161191059) (lf 14161191059)) (node (lf 8120639541) (lf 1026937271729553492) (lf 8120639541) (lf 8120639541)) (node (lf 6510288969) (lf 675614714117668872) (lf 6510288969) (lf 6510288969)) (node (lf 3293463) (lf 891813888269008952) (lf 3293463) (lf 3293463))) (node (node (lf 14698111123) (lf 8412634130898297126964) (lf 14698111123) (lf 14698111123)) (node (lf 15235375299) (lf 1130504670667014152) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 738667310608580620) (lf 15504023779) (lf 15504023779)) (lf 3490121)) (node (node (lf 10773348923200854310916) (lf 954863185017077814) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 1130507970409906202) (lf 57729796874249) (lf 57729796874249)) (node (lf 129207851638955) (lf 7674701299961603538964) (lf 129207851638955) (lf 129207851638955)) (lf 3187075))) (node (node (node (lf 73735) (lf 8265096193911231774748) (lf 73735) (lf 73735)) (node (lf 1466419) (lf 9150620998433449492552) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1103490773510832196) (lf 14430134419) (lf 14430134419)) (node (lf 16712106168) (lf 7674701308757696561188) (lf 16712106168) (lf 16712106168))) (node (node (lf 810733704834072708) (lf 8486457131592242069548) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015911211163) (lf 9150611998930776129622) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 765686709349597192) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293473) (lf 891820485338775620) (lf 3293473) (lf 3293473))) (node (node (lf 88521223348365) (lf 9150566944242804670516) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840344261) (lf 137998104920076) (lf 125907840344261) (lf 125907840344261)) (node (lf 1603336999258325028) (lf 828739303156154380) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490133)) (node (node (lf 10847144907794593103878) (lf 1026920779055136822) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 1130514567882424352) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324303) (lf 81370840498196) (lf 69826438324303) (lf 69826438324303)) (lf 1116991671687872523))) (node (node (node (lf 81000833945388945089052676) (lf 8634103132980131954716) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 963882478899740748) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 138002266128458) (lf 1761367) (lf 1761367)) (node (lf 8523604031) (lf 855775194571587622) (lf 8523604031) (lf 8523604031))) (node (node (lf 3825393685) (lf 8634103141776224976940) (lf 3825393685) (lf 3825393685)) (node (lf 1564735) (lf 8486529217773582450784) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 6051198665889813790732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211569) (lf 1071971067906162768) (lf 3211569) (lf 3211569))) (node (node (lf 1826977) (lf 1116991672091082804) (lf 1826977) (lf 1826977)) (node (lf 98530627489893313900199942) (lf 1103489670777962516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214755541699262988326) (lf 1071933684510818316) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391845)) (node (node (lf 12349390984) (lf 8265096210403906191418) (lf 12349390984) (lf 12349390984)) (node (lf 1495237412451287052) (lf 1103503965503078436) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1666396739890462770) (lf 82470351798294) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1117021358502264843)))) (node (node (node (node (lf 548875) (lf 810733703289798684) (lf 548875) (lf 548875)) (node (lf 26941055131685) (lf 1053944575842664506) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1130525563669954602) (lf 5436465223) (lf 5436465223)) (node (lf 2007221) (lf 7453250302382673575962) (lf 2007221) (lf 2007221))) (node (node (lf 5435957257) (lf 8043600165833586163756) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957911) (lf 9150548947436481200212) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 5534689829625983565832) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 108857557303344) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 8486340042399976734772) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1130480481410842632) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 7453160222693544607756) (lf 123710025212113) (lf 123710025212113)) (lf 3211583)) (node (node (lf 11208532131) (lf 8412634131997808754742) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 137998776336406) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621361843598295112) (lf 747678907909849108) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3359091))) (node (node (node (lf 4630618117) (lf 7822320292945868685340) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 9150548940839411433544) (lf 3288719399) (lf 3288719399)) (node (lf 15101206729) (lf 134702523285560) (lf 15101206729) (lf 15101206729)) (node (lf 16577781943) (lf 909815091565248544) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 9150485875051465343020) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 9150639019429028773972) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 693629115311538184) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 909828286778523704) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 918833288486420532) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 134699301928968) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772475619) (lf 7453232280287582666764) (lf 15772475619) (lf 15772475619)) (lf 3440973)) (node (node (lf 125905692565667) (lf 8265123229802647207990) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614661) (lf 137999044771866) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941739) (lf 7674728321559367811092) (lf 1941739) (lf 1941739)) (lf 3383707))) (node (node (node (lf 1122313) (lf 9150539909450900865052) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 1117002667207360584) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 134703328591940) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056429) (lf 999889283538681892) (lf 2056429) (lf 2056429))) (node (node (lf 7822230220957683957892) (lf 8265105209906579554348) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9224218816401005428890) (lf 9150639020528540401750) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305051) (lf 7305793433487435923464) (lf 15101305051) (lf 15101305051)) (node (lf 3260711) (lf 107759119564868) (lf 3260711) (lf 3260711))) (node (node (lf 121506840682637) (lf 8634085131775761973300) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377247941) (lf 1130517865075179532) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260036) (lf 855760900920426508) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424599)) (node (node (lf 12282290339) (lf 1053942376819408950) (lf 12282290339) (lf 12282290339)) (node (lf 119860459299010) (lf 1103503965234642976) (lf 119860459299010) (lf 119860459299010)) (node (lf 16040960209) (lf 720658409657204758) (lf 16040960209) (lf 16040960209)) (lf 1026930672914726923))) (node (node (node (lf 112711552966797) (lf 1035913684658733084) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387137825643986964) (lf 8412724216084984234060) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 138002668781648) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040481) (lf 93464394334250) (lf 1040481) (lf 1040481))) (node (node (lf 5972959255) (lf 9150620983040286703660) (lf 5972959255) (lf 5972959255)) (node (lf 1432213954964668462) (lf 8634112177562782056544) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 52232909938767) (lf 6789068428839538032652) (lf 52232909938767) (lf 52232909938767)) (lf 3375413)) (node (node (lf 1564823) (lf 8264979114614571089974) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 137998642249748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 675621313871790100) (lf 135805726941351) (lf 135805726941351)) (lf 3539301)) (node (node (lf 58827026571307) (lf 8043744288718243676218) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724082829) (lf 137999849750566) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 7453376400973216923670) (lf 2007251) (lf 2007251)) (lf 7379472334386467536924)))) (node (node (node (node (lf 1204357) (lf 8264961085922410414108) (lf 1204357) (lf 1204357)) (node (lf 1351106279510458404) (lf 8633995070778330677320) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 138001997414448) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 936833390794637338) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 819749698637578284) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 8412724220483030745172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901719) (lf 7010429355525432049672) (lf 8120901719) (lf 8120901719)) (node (lf 3162383) (lf 130849266401328) (lf 3162383) (lf 3162383))) (node (node (lf 10404369013426299748362) (lf 7822320306140008218676) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 13356277955) (lf 1103469878763061256) (lf 13356277955) (lf 13356277955)) (node (lf 123709958095008) (lf 5903651734897633214476) (lf 123709958095008) (lf 123709958095008)) (lf 3350935)) (node (node (lf 11476983971) (lf 918834387998048310) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 137998776467478) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098538) (lf 765693306419363860) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539315))) (node (node (node (lf 11074084997) (lf 9150485866255372320796) (lf 11074084997) (lf 11074084997)) (node (lf 4228243495) (lf 981894678385999944) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1130517868430622782) (lf 6107603027) (lf 6107603027)) (node (lf 8121032793) (lf 747687704002871332) (lf 8121032793) (lf 8121032793))) (node (node (lf 46732801187861) (lf 8265060173910305767468) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 8634058128869695373398) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 720650714149552136) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375389) (lf 101162049798200) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 8634031088580233429044) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505150469) (lf 137997836943368) (lf 55530505150469) (lf 55530505150469)) (node (lf 15772442787) (lf 765688909446594572) (lf 15772442787) (lf 15772442787)) (lf 3178833)) (node (node (lf 15369347237) (lf 8412724203990356328502) (lf 15369347237) (lf 15369347237)) (node (lf 114362699792580) (lf 1130494776672829472) (lf 114362699792580) (lf 114362699792580)) (node (lf 1941733) (lf 8781532965983954173972) (lf 1941733) (lf 1941733)) (lf 837764092583575559))) (node (node (node (lf 13422895236) (lf 9150566931048665137180) (lf 13422895236) (lf 13422895236)) (node (lf 12550856883) (lf 8486457149184428113996) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522401300) (lf 1130525565549002822) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007261) (lf 7010591501604692099110) (lf 2007261) (lf 2007261))) (node (node (lf 10256777044238822162438) (lf 8412697176895033917484) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685107373) (lf 1008926171754922074) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 891787498916200456) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 936857581124190278) (lf 3195179) (lf 3195179))) (node (node (lf 8117288054694580748428) (lf 8634103146174271488052) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8412670172896167502018) (lf 134699570495500) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099008066820014244) (lf 891789697939456012) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3473755)) (node (node (lf 126456052375714) (lf 8043681238323460374586) (lf 126456052375714) (lf 126456052375714)) (node (lf 128657491845314) (lf 1130494776941264932) (lf 128657491845314) (lf 128657491845314)) (node (lf 1949904) (lf 6789149499130388987926) (lf 1949904) (lf 1949904)) (lf 1117004865827602443))) (node (node (node (lf 112161730035853) (lf 6715425585324827770924) (lf 112161730035853) (lf 112161730035853)) (node (lf 101716973625493) (lf 1008918475173527628) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 16845176920) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293443) (lf 7453340383171314171946) (lf 3293443) (lf 3293443))) (node (node (lf 2214764553) (lf 1116987274044571692) (lf 2214764553) (lf 2214764553)) (node (lf 1564855) (lf 1053965466563592288) (lf 1564855) (lf 1564855)) (node (lf 15101321435) (lf 7453151215494289850380) (lf 15101321435) (lf 15101321435)) (lf 3506485)) (node (node (lf 1318945) (lf 837769594705231926) (lf 1318945) (lf 1318945)) (node (lf 117661167575234) (lf 1130494776001740822) (lf 117661167575234) (lf 117661167575234)) (node (lf 1071983720075411622) (lf 720657310145576980) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3228009)) (node (node (lf 90067113590792198824411146) (lf 8634058113476532584506) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323589) (lf 1130512369261789222) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023635) (lf 909809594007109654) (lf 2023635) (lf 2023635)) (lf 8412490002516081475612)))) (node (node (node (node (lf 1597587) (lf 9150404801462079504412) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 8265096218100487585864) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 16845045808) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 6272640670563140157472) (lf 8523800631) (lf 8523800631))) (node (node (lf 5570256915) (lf 8486340038001930223660) (lf 5570256915) (lf 5570256915)) (node (lf 1515577) (lf 1008922873220038740) (lf 1515577) (lf 1515577)) (node (lf 66526426865737) (lf 8191020976244990836744) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293455) (lf 7674728341350577111096) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558611) (lf 9150485879449511854132) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 1130494775062216712) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 720652912099065868) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 15235113123) (lf 8412670160794827784246) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 1130494776270176282) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407546245291) (lf 7231952420594004721684) (lf 131407546245291) (lf 131407546245291)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 8265060165114212745244) (lf 13221601413) (lf 13221601413)) (node (lf 167129056133164) (lf 8486529204579442917448) (lf 167129056133164) (lf 167129056133164)) (node (lf 14295916739) (lf 1130525565012131902) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543862660726840) (lf 90165859450916) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 99516339626117) (lf 9150503889449974857772) (lf 99516339626117) (lf 99516339626117)) (node (lf 1414162721943142426) (lf 8634085150467459645526) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066955) (lf 6789149491433807593480) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 999903577189843006) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305586188) (lf 8265105214304626065460) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747289283) (lf 1130493675819008012) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139264549) (lf 76972793659404) (lf 57731139264549) (lf 57731139264549)) (lf 3375445)) (node (node (lf 125906229436549) (lf 1008906380545622070) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 1103486373048336416) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 7674755343157132083220) (lf 15906676909) (lf 15906676909)) (lf 954862082686615563))) (node (node (node (lf 614411) (lf 8634085118581622439964) (lf 614411) (lf 614411)) (node (lf 12550824083) (lf 8265105227498765598796) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364884) (lf 1130517869235929162) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1810621) (lf 828753596807315494) (lf 1810621) (lf 1810621))) (node (node (lf 14429905047) (lf 8634085127377715462188) (lf 14429905047) (lf 14429905047)) (node (lf 1548445) (lf 1035947769519194202) (lf 1548445) (lf 1548445)) (node (lf 14832803997) (lf 74773770731528) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 999910174259609674) (lf 3457325) (lf 3457325))) (node (node (lf 8117414157133615890572) (lf 9150620987438333214772) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8412670172895966150788) (lf 1103475377126588436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 8781559983183671934988) (lf 61029942616103) (lf 61029942616103)) (lf 3318163)) (node (node (lf 12416491657) (lf 8486421110491804434490) (lf 12416491657) (lf 12416491657)) (node (lf 42336231399437) (lf 1103489671851704356) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 7453250300183650320406) (lf 974899) (lf 974899)) (lf 1117015860944044043))) (node (node (node (lf 647215) (lf 8264952087519248678956) (lf 647215) (lf 647215)) (node (lf 9002857884217955877012) (lf 1026932873683042380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 138003608305758) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3514795) (lf 8191264189316566958122) (lf 3514795) (lf 3514795))) (node (node (lf 5973155861) (lf 8264961099116549947444) (lf 5973155861) (lf 5973155861)) (node (lf 12819308705) (lf 9150639028225121796196) (lf 12819308705) (lf 12819308705)) (node (lf 1843297) (lf 666609717644263436) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 1319069) (lf 8265042165009354391606) (lf 1319069) (lf 1319069)) (node (lf 126458200121538) (lf 1130504671606538262) (lf 126458200121538) (lf 126458200121538)) (node (lf 66527500755045) (lf 6789140490831622602772) (lf 66527500755045) (lf 66527500755045)) (lf 3391851)) (node (node (lf 129204227498147) (lf 9150593969139103825978) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793800333) (lf 138000118186026) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056371) (lf 1071939182068957206) (lf 2056371) (lf 2056371)) (lf 774704906270769180))))) (node (node (node (node (node (lf 286725) (lf 8486313007608072929308) (lf 286725) (lf 286725)) (node (lf 1053944578930204834) (lf 9150620990736868098106) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707854107422429315212) (lf 1130517867088445482) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2040053) (lf 8191075029336124031002) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 810742499382820908) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 1117004866230616140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 6272523563778688778248) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326217) (lf 101160975794224) (lf 3326217) (lf 3326217))) (node (node (lf 10330573015638220111880) (lf 819754096684089396) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 12752191648) (lf 1117019159881777254) (lf 12752191648) (lf 12752191648)) (node (lf 53332287299617) (lf 675616913140924428) (lf 53332287299617) (lf 53332287299617)) (lf 3506491)) (node (node (lf 2617548835) (lf 7822338321638029361206) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 1130514567211335702) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621361843598311524) (lf 8191093040436098662420) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3285391))) (node (node (node (lf 2483101701) (lf 9150422815860589019164) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 8043744296414825070664) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 138004682096688) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130775) (lf 855771896036704288) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 7822320301741961707564) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 8634112170965712289876) (lf 12416639157) (lf 12416639157)) (node (lf 8120967257) (lf 6789077433839769534472) (lf 8120967257) (lf 8120967257)) (node (lf 3408153) (lf 8781541992974418231352) (lf 3408153) (lf 3408153))) (node (node (lf 14698373275) (lf 8486421107193269551156) (lf 14698373275) (lf 14698373275)) (node (lf 8338874188302428700867) (lf 1130507969201946632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772459235) (lf 8191093036038052151308) (lf 15772459235) (lf 15772459235)) (lf 3162443)) (node (node (lf 11611185315) (lf 8265105215404137693238) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745161) (lf 1130511268944838682) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234498250) (lf 855765298966937620) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3219847))) (node (node (node (lf 188423) (lf 8412670146501176623132) (lf 188423) (lf 188423)) (node (lf 3691421747) (lf 1035937873914544200) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 1130512371275055172) (lf 14698569923) (lf 14698569923)) (node (lf 2056427) (lf 891802892078989348) (lf 2056427) (lf 2056427))) (node (node (lf 954848892909928580) (lf 8634031084182186917932) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029098) (lf 1026938371241181270) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 765686710423339016) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227941) (lf 909834883848290372) (lf 3227941) (lf 3227941))) (node (node (lf 103914654638229) (lf 981883683269722164) (lf 103914654638229) (lf 103914654638229)) (node (lf 125908377215173) (lf 1130507969470382092) (lf 125908377215173) (lf 125908377215173)) (node (lf 1603338648727093284) (lf 828739304229896204) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539285)) (node (node (lf 10847144912192639614982) (lf 9150620988537844842550) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410282221763) (lf 1130517866417356832) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503516619794991923246) (lf 693636811892932630) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1116992771199516683))) (node (node (node (lf 81000834017446539126980612) (lf 9150611967044938924060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387139475112869924) (lf 8486484170782192386124) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232775721031) (lf 1130534361910591562) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826438225983) (lf 882796792335859750) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972877333) (lf 9150611975841031946284) (lf 5972877333) (lf 5972877333)) (node (lf 34638576148527) (lf 8634103170363527299168) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 6124985642184786214924) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 122052770775128) (lf 3244337) (lf 3244337))) (node (node (lf 1269911) (lf 7379535399074901999670) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 134700107235348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 5903633724897170210836) (lf 131407143526599) (lf 131407143526599)) (lf 3424613)) (node (node (lf 12349374600) (lf 8486457139288823463994) (lf 12349374600) (lf 12349374600)) (node (lf 1495239061920055308) (lf 1130525563267301412) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023669) (lf 828744800714293270) (lf 2023669) (lf 2023669)) (lf 136347898544139)))) (node (node (node (node (lf 286739) (lf 7379517370382741323804) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 1116994970625966138) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1130534359763107882) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 765696604954247194) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 8486322023603420708908) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 963886876946251860) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 5682263782215928414216) (lf 6510288983) (lf 6510288983)) (node (lf 3260685) (lf 111056580591664) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 9150422829054728552500) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 1103463281693196296) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212065) (lf 7674521151578461880332) (lf 123710025212065) (lf 123710025212065)) (lf 3244351)) (node (node (lf 11476967587) (lf 8486421108292781178934) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745223) (lf 1103503964563554326) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 765693303735009300) (lf 1925227) (lf 1925227)) (lf 3391859))) (node (node (node (lf 4630683653) (lf 8043681221830785957916) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 963880279876485192) (lf 4228259887) (lf 4228259887)) (node (lf 123159329734856) (lf 1130511271360757822) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577650871) (lf 936836689329520672) (lf 16577650871) (lf 16577650871))) (node (node (lf 3557007381) (lf 900814491930394668) (lf 3557007381) (lf 3557007381)) (node (lf 1515701) (lf 1053958869493825620) (lf 1515701) (lf 1515701)) (node (lf 1558297154224275530) (lf 693629116385280008) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195163) (lf 936849883469054008) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236565) (lf 8265096207105371308084) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505183301) (lf 137997836812296) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 7231889365801174908940) (lf 15504007363) (lf 15504007363)) (lf 3457357)) (node (node (lf 125906229436579) (lf 8634058111277509328950) (lf 125906229436579) (lf 125906229436579)) (node (lf 110514274869385) (lf 1130525562596212762) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726117) (lf 882786896731209748) (lf 15906726117) (lf 15906726117)) (lf 1116978477548142599))) (node (node (node (lf 4899020805) (lf 954848891365916700) (lf 4899020805) (lf 4899020805)) (node (lf 12550840499) (lf 7896161338824648720460) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522516036) (lf 1130514570432561222) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056413) (lf 6789167522324991524902) (lf 2056413) (lf 2056413))) (node (node (lf 954862087519248516) (lf 8412679162496524402732) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9224227823600260169882) (lf 1117010363788755030) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853205) (lf 882780299661443080) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 999906876395864132) (lf 3309863) (lf 3309863))) (node (node (lf 103914386137229) (lf 9150593965840568942644) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747289221) (lf 134699570364428) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820260004) (lf 8191210129628363997196) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359067)) (node (node (lf 15503515811) (lf 1116992771602710582) (lf 15503515811) (lf 15503515811)) (node (lf 128656552321218) (lf 1130525562998865952) (lf 128656552321218) (lf 128656552321218)) (node (lf 15973843152) (lf 6272631657866327261206) (lf 15973843152) (lf 15973843152)) (lf 109959619084295))) (node (node (node (lf 94568470126724) (lf 9150638988642703196188) (lf 94568470126724) (lf 94568470126724)) (node (lf 1387139475112755220) (lf 8486511192379956658252) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 103367511432038939215151126) (lf 134705073340504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991329) (lf 93465468076074) (lf 991329) (lf 991329))) (node (node (lf 3825393673) (lf 1035922480751755308) (lf 3825393673) (lf 3825393673)) (node (lf 11732696719070832541742) (lf 9150621011627589025888) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 69825364451415) (lf 7010429357724455305228) (lf 69825364451415) (lf 69825364451415)) (lf 3391797)) (node (node (lf 1826967) (lf 8486340043499488362550) (lf 1826967) (lf 1826967)) (node (lf 127007083520195) (lf 1130488178931875862) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143297191) (lf 5903651739295679725588) (lf 131407143297191) (lf 131407143297191)) (lf 3359079)) (node (node (lf 58826892337187) (lf 8265105217603160948794) (lf 58826892337187) (lf 58826892337187)) (node (lf 121509793849541) (lf 1103483074916057126) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007219) (lf 891795195497594902) (lf 2007219) (lf 2007219)) (lf 7822194192156302082076)))) (node (node (node (node (lf 1335429) (lf 8412535038512355262492) (lf 1335429) (lf 1335429)) (node (lf 1351104630041640972) (lf 9150503904843137646664) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 138002265882672) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 999883785980543002) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 7379535393577343860780) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 8486511196778003169364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 7305577260705321746440) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 855785090176237624) (lf 3211535) (lf 3211535))) (node (node (lf 10537361555) (lf 7896107282434980642868) (lf 10537361555) (lf 10537361555)) (node (lf 13624713411) (lf 1130491476527284232) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714698912) (lf 6272586616372495335436) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3547567)) (node (node (lf 12013854883) (lf 7896161326730020814902) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874309) (lf 1130534358420930582) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630363545428901930) (lf 828743699055116308) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 900805695837372444) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 8412724213885960978504) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 134702925807678) (lf 6107619411) (lf 6107619411)) (node (lf 8121032761) (lf 765702099828031524) (lf 8121032761) (lf 8121032761))) (node (node (lf 99516339626131) (lf 8412634126500250615852) (lf 99516339626131) (lf 99516339626131)) (node (lf 1414164371814629418) (lf 9150566962934502342742) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610379350219) (lf 6272631650169745866760) (lf 122610379350219) (lf 122610379350219)) (node (lf 3391773) (lf 1071957873766629432) (lf 3391773) (lf 3391773))) (node (node (lf 1279039888305635348) (lf 9150539922645040398388) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926681115943860034904068) (lf 1130485979237498892) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8634112179769926238370) (lf 882782497342357516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211601)) (node (node (lf 12148056197) (lf 8486511180285328752694) (lf 12148056197) (lf 12148056197)) (node (lf 936859236700815496) (lf 1130496975696117792) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941709) (lf 891794095985967124) (lf 1941709) (lf 1941709)) (lf 918828887084204043))) (node (node (node (lf 106507) (lf 981870489130188828) (lf 106507) (lf 106507)) (node (lf 12282388643) (lf 8634031101774372962380) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 134703462809670) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007229) (lf 7231952430489609371686) (lf 2007229) (lf 2007229))) (node (node (lf 12282159251) (lf 9150566939844758159404) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 9150612001129799385178) (lf 12685107357) (lf 12685107357)) (node (lf 15101305037) (lf 891787499989942280) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 108858631192646) (lf 3309867) (lf 3309867))) (node (node (lf 8117414157133615939732) (lf 9150611980239078457396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7822338331541218279556) (lf 1103464382010146836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 909804096448970764) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 12416508069) (lf 9150485882748046737466) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 1130496975964553252) (lf 1679437) (lf 1679437)) (node (lf 1933520) (lf 747680007421476886) (lf 1933520) (lf 1933520)) (lf 1117009263874179083))) (node (node (node (lf 918828892453707908) (lf 7379508371979579588652) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915996881045) (lf 8486529206778466173004) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951430) (lf 134706147213400) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3318163) (lf 882798991359115306) (lf 3318163) (lf 3318163))) (node (node (lf 5972959253) (lf 7379517383576880857140) (lf 5972959253) (lf 5972959253)) (node (lf 12819325111) (lf 1117015861346893920) (lf 12819325111) (lf 12819325111)) (node (lf 15101321431) (lf 7674512144379207122956) (lf 15101321431) (lf 15101321431)) (lf 3522869)) (node (node (lf 2214830097) (lf 7527172402059630149686) (lf 2214830097) (lf 2214830097)) (node (lf 126457260597442) (lf 1130496975025029142) (lf 126457260597442) (lf 126457260597442)) (node (lf 1108012517094375590) (lf 8191075026037589147668) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3309929)) (node (node (lf 90068884478223274941366282) (lf 9150566947541339553850) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 1130514568285077542) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 8191264178321450680342) (lf 2023603) (lf 2023603)) (lf 8486276978811053899804)))) (node (node (node (node (lf 1597603) (lf 819740902544556060) (lf 1597603) (lf 1597603)) (node (lf 846771849111306380) (lf 8412670170690432434248) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 134705073340464) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798679) (lf 6789149504627947126816) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 8633913990591875072044) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 8486529211176512684116) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 5682272789415183171592) (lf 5973385289) (lf 5973385289)) (node (lf 3326223) (lf 882806689014251576) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 900818889976905780) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 1130496974085505032) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 6272631652368769122316) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 8338730055520019054755) (lf 8486457137089800208438) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 1130496975293464602) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411962059) (lf 828743701202665492) (lf 131407411962059) (lf 131407411962059)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 8412634117704157593628) (lf 11074183301) (lf 11074183301)) (node (lf 1369121227842879504) (lf 8634103157169387765832) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916691) (lf 134702925938750) (lf 14295916691) (lf 14295916691)) (node (lf 16712122612) (lf 90166933192740) (lf 16712122612) (lf 16712122612))) (node (node (lf 117108525670533) (lf 918828890439909420) (lf 117108525670533) (lf 117108525670533)) (node (lf 105016045559979) (lf 9150593984532266614870) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245001371) (lf 765686706665242632) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 104460584681534) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397525) (lf 9150548929844295155764) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311491) (lf 1130494775330652172) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 7231952416195958210572) (lf 57731139018789) (lf 57731139018789)) (lf 3391829)) (node (node (lf 8412526040113556504708) (lf 8486529194683838267446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 1130507970812559392) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 909808494495481876) (lf 15906480301) (lf 15906480301)) (lf 981883680853491723))) (node (node (node (lf 1155085) (lf 9150593952646429409308) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 8412679180088710447180) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098995421161226388) (lf 134703731114058) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1126034063100707004) (lf 8191183122324250886182) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 117659959222418) (lf 9150593961442522431532) (lf 117659959222418) (lf 117659959222418)) (node (lf 12685058221) (lf 9150639022727563657306) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 5534689831825006821388) (lf 14832738461) (lf 14832738461)) (node (lf 3506477) (lf 1071967769371279434) (lf 3506477) (lf 3506477))) (node (node (lf 1319067) (lf 1035926878798266420) (lf 1319067) (lf 1319067)) (node (lf 8412670172896167501956) (lf 134700106907668) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273252903) (lf 936825694213242892) (lf 57731273252903) (lf 57731273252903)) (lf 3490145)) (node (node (lf 101166211170440) (lf 9150503897146556252218) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388872717) (lf 1103492970386636836) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 765694405930991638) (lf 811091) (lf 811091)) (lf 123153758814219))) (node (node (node (lf 9961593105863934033926) (lf 8412526040109193527340) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 9002857885867424645268) (lf 9150621000632472748108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 1130534363252768862) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178761) (lf 936842186887659562) (lf 3178761) (lf 3178761))) (node (node (lf 3825475593) (lf 8412535051706494795828) (lf 3825475593) (lf 3825475593)) (node (lf 12685090977) (lf 1053967665586847844) (lf 12685090977) (lf 12685090977)) (node (lf 53332690018385) (lf 8781316788803793485836) (lf 53332690018385) (lf 53332690018385)) (lf 3359035)) (node (node (lf 15100813469) (lf 8412616117599299239990) (lf 15100813469) (lf 15100813469)) (node (lf 1646665) (lf 1130507970141470742) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 7010501419716539875348) (lf 57731273498697) (lf 57731273498697)) (lf 3441003)) (node (node (lf 129205167038635) (lf 1008908579568877626) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132676) (lf 1130504672948715562) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859795) (lf 6125039693076896153626) (lf 1859795) (lf 1859795)) (lf 6715425576528734748700))))) (node (node (node (node (node (lf 548869) (lf 8633886960198017777692) (lf 548869) (lf 548869)) (node (lf 128655344099490) (lf 1035930177333149754) (lf 128655344099490) (lf 128655344099490)) (node (lf 8707854109071898083468) (lf 134701583630378) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007269) (lf 720660609754202138) (lf 2007269) (lf 2007269))) (node (node (lf 2214731785) (lf 7379517379178834346028) (lf 2214731785) (lf 2214731785)) (node (lf 93696104730989123407855638) (lf 8265105231896812109908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 630578717843881992) (lf 5973401685) (lf 5973401685)) (node (lf 3178765) (lf 101162049536048) (lf 3178765) (lf 3178765))) (node (node (lf 10330573028833030750228) (lf 7822257255745224917044) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 12617973920) (lf 1117021358905032810) (lf 12617973920) (lf 12617973920)) (node (lf 6510223393) (lf 7231799293808627335180) (lf 6510223393) (lf 6510223393)) (lf 3522875)) (node (node (lf 2885984291) (lf 8043699250522946633782) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 1130517865746268182) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760200) (lf 738671709728833556) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3309935))) (node (node (node (lf 4630585349) (lf 837755301054070812) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763625100) (lf 8265105225299742343240) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027432137) (lf 134702523154488) (lf 14027432137) (lf 14027432137)) (node (lf 16712130743) (lf 882793493800976416) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 8412616112101741101100) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 9150621005030519259220) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 7305586267904576503816) (lf 8120901705) (lf 8120901705)) (node (lf 3490073) (lf 7674755362948341383224) (lf 3490073) (lf 3490073))) (node (node (lf 120409073868947) (lf 8633995059783214399540) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 1130512367248523272) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 738667311682322444) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 12148056227) (lf 9150548930943806783542) (lf 12148056227) (lf 12148056227)) (node (lf 99135754527527676485877828) (lf 1130512368456482842) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9224444023324234498218) (lf 8191210134026410508308) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3416479))) (node (node (node (lf 319495) (lf 8486457122796149047324) (lf 319495) (lf 319495)) (node (lf 3959857203) (lf 9150639012831959007304) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 134703328460868) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 909817290588504100) (lf 2056411) (lf 2056411))) (node (node (lf 954862087519248530) (lf 9150539918246993887276) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9224227824150620029082) (lf 9150621006130030886998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224362949183415074970) (lf 74772696662024) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162407) (lf 936856480538820676) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682645) (lf 8412724202890844700724) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111478853765) (lf 1130512367516958732) (lf 117111478853765) (lf 117111478853765)) (node (lf 125909316706469) (lf 7231979437793722482700) (lf 125909316706469) (lf 125909316706469)) (lf 3359063)) (node (node (lf 10847144912193109417990) (lf 1035927978309894198) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314784459) (lf 134700912541728) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943847) (lf 720658406972850198) (lf 16040943847) (lf 16040943847)) (lf 1053944574500093963))) (node (node (node (lf 95118293049477) (lf 1026906485403975708) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387139475112869908) (lf 9150566957436944203852) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232775720983) (lf 134704133767248) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884494345342271550) (lf 936839987864404006) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2214780937) (lf 1026915281496997932) (lf 2214780937) (lf 2214780937)) (node (lf 69823216705591) (lf 9150612004428334268512) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 6272559594774731063308) (lf 69825498701911) (lf 69825498701911)) (lf 3260721)) (node (node (lf 1564827) (lf 7896044233139708969014) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 137998642118676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143526567) (lf 6789077440436839301140) (lf 131407143526567) (lf 131407143526567)) (lf 3457381)) (node (node (lf 1400875) (lf 9150539925943575281722) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 134701181108260) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056437) (lf 7453367393773962166294) (lf 2056437) (lf 2056437)) (lf 6641602571436743295004)))) (node (node (node (node (lf 548899) (lf 7527091322972686172188) (lf 548899) (lf 548899)) (node (lf 24741897609229) (lf 7822338331533634011208) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 138001460478000) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 828747000811290650) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 8633895976193365557292) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 9150566961834990714964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 5903624711100845686792) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 122052099637296) (lf 3293453) (lf 3293453))) (node (node (lf 10404224881745549475850) (lf 837768495193604148) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5570601027) (lf 1130485978969063432) (lf 5570601027) (lf 5570601027)) (node (lf 123709890896033) (lf 675616915825278988) (lf 123709890896033) (lf 123709890896033)) (lf 3277119)) (node (node (lf 12013838499) (lf 8633995060882726027318) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 1130525562327777302) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 6789167512429386874900) (lf 61030076604459) (lf 61030076604459)) (lf 3424627))) (node (node (node (lf 9463472261) (lf 8412616103305648078876) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 8265123239698251857992) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1130512370872401982) (lf 1728595) (lf 1728595)) (node (lf 1117028512710705334) (lf 87967910264864) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5704491029) (lf 7822338316140471222316) (lf 5704491029) (lf 5704491029)) (node (lf 2039993) (lf 1117009264277127252) (lf 2039993) (lf 2039993)) (node (lf 1558297154224275482) (lf 6789122469836043321352) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 936849884542795832) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 8412670159695316156468) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 1130525561388253192) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 7453250294686092181516) (lf 15504007331) (lf 15504007331)) (lf 3490125)) (node (node (lf 12148121765) (lf 9150566945342316298294) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614601) (lf 137999044902938) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726093) (lf 8191237155624174780436) (lf 15906726093) (lf 15906726093)) (lf 1116978477548142603))) (node (node (node (lf 9740205138888510980100) (lf 8043744272225569259548) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148170915) (lf 8265096220299510841420) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522515988) (lf 1130517868967493702) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056381) (lf 7453250308979743342630) (lf 2056381) (lf 2056381))) (node (node (lf 1237015) (lf 9150548925446248644652) (lf 1237015) (lf 1237015)) (node (lf 1548475) (lf 8412724223781565628506) (lf 1548475) (lf 1548475)) (node (lf 14832853197) (lf 882780300735184904) (lf 14832853197) (lf 14832853197)) (node (lf 3326247) (lf 909835982286176326) (lf 3326247) (lf 3326247))) (node (node (lf 121506572181645) (lf 1008905281033994292) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840311429) (lf 1103503963892465676) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099004218327990436) (lf 882782498684698636) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391835)) (node (node (lf 15503646887) (lf 7527172404258653405242) (lf 15503646887) (lf 15503646887)) (node (lf 128657491853515) (lf 134700912672800) (lf 128657491853515) (lf 128657491853515)) (node (lf 1949932) (lf 738672805482364950) (lf 1949932) (lf 1949932)) (lf 1026932871938015243))) (node (node (node (lf 112160656171140) (lf 1053928083168247836) (lf 112160656171140) (lf 112160656171140)) (node (lf 101716973740181) (lf 8634085144969901506636) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511405016791359471638) (lf 138003608223832) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3187075) (lf 828755795830571050) (lf 3187075) (lf 3187075))) (node (node (lf 5972877321) (lf 9150638997438796218412) (lf 5972877321) (lf 5972877321)) (node (lf 12819325111) (lf 1035951068054077536) (lf 12819325111) (lf 12819325111)) (node (lf 12913153249393756520526) (lf 7231790286609372577804) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3424565)) (node (node (lf 1827007) (lf 8633913996089433210934) (lf 1827007) (lf 1827007)) (node (lf 127008023060679) (lf 1130491477466808342) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720846534) (lf 693635712381304852) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178857)) (node (node (lf 58827831877675) (lf 9150548933142830039098) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 1130504672680280102) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 8191246163922941165590) (lf 2056439) (lf 2056439)) (lf 7895981168451274506268)))) (node (node (node (node (lf 1597573) (lf 8486322014807327686684) (lf 1597573) (lf 1597573)) (node (lf 1351106279510409228) (lf 918844283602698312) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 138002668585008) (lf 7449731143) (lf 7449731143)) (node (lf 8523800679) (lf 84669375381530) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 7527109346167288709164) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 8634085149367948017748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 7453151213295266594824) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 855785091249979448) (lf 3244303) (lf 3244303))) (node (node (lf 12550643867) (lf 8265042163909842763828) (lf 12550643867) (lf 12550643867)) (node (lf 14161584323) (lf 1103472077786349576) (lf 14161584323) (lf 14161584323)) (node (lf 123709957996704) (lf 7453178237092054122508) (lf 123709957996704) (lf 123709957996704)) (lf 3227973)) (node (node (lf 15235080355) (lf 8043735279319965663286) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 1130491477735243802) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630361895557480490) (lf 81369766428692) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 7822338307344378200092) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 9150593976835685220424) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 138001460691006) (lf 14430150867) (lf 14430150867)) (node (lf 8120901689) (lf 765702102512386084) (lf 8120901689) (lf 8120901689))) (node (node (lf 117108525670547) (lf 8486421102795223040044) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414164371814629402) (lf 981902374967394390) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 121510733439179) (lf 738665108900970504) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440925) (lf 1071957873766760504) (lf 3440925) (lf 3440925))) (node (node (lf 1279039888305635340) (lf 954862085505450036) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 117111478853827) (lf 1130488178260787212) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 76971719917580) (lf 1876069) (lf 1876069)) (lf 3244369)) (node (node (lf 15369412773) (lf 8634085132875273601078) (lf 15369412773) (lf 15369412773)) (node (lf 110514207752328) (lf 134700912214048) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941677) (lf 8191246162823429537812) (lf 1941677) (lf 1941677)) (lf 1116987273641295883))) (node (node (node (lf 221195) (lf 8412724189696705167388) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 9150539935839179931724) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 138001997692998) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 7305739406784581795878) (lf 1941725) (lf 1941725))) (node (node (lf 14429642899) (lf 8412724198492798189612) (lf 14429642899) (lf 14429642899)) (node (lf 1548469) (lf 1026940570264436826) (lf 1548469) (lf 1548469)) (node (lf 15101304989) (lf 936823495189987336) (lf 15101304989) (lf 15101304989)) (node (lf 3375405) (lf 1071965570348023878) (lf 3375405) (lf 3375405))) (node (node (lf 8117414157133615939724) (lf 1026919679543509044) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412634141899923931268) (lf 1130488178797658132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273482311) (lf 8191264172823892541452) (lf 57731273482311) (lf 57731273482311)) (lf 3539291)) (node (node (lf 11208532105) (lf 900822188511789114) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921925) (lf 137999715532836) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 747680008495218710) (lf 974947) (lf 974947)) (lf 1117012562409111559))) (node (node (node (lf 385041) (lf 7527082324569524437036) (lf 385041) (lf 385041)) (node (lf 9002857885867424759972) (lf 8634103159368411021388) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917328870719638) (lf 138004682096728) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326211) (lf 891806190613872682) (lf 3326211) (lf 3326211))) (node (node (lf 3825377289) (lf 7527091336166825705524) (lf 3825377289) (lf 3825377289)) (node (lf 12819341497) (lf 9150621013826612281444) (lf 12819341497) (lf 12819341497)) (node (lf 14967070935) (lf 666609716570521612) (lf 14967070935) (lf 14967070935)) (lf 3359031)) (node (node (lf 6509830173) (lf 7822320307239519846454) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575462789314) (lf 134700241125398) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1108016365720617126) (lf 6272631656766815633428) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342697)) (node (node (lf 90068884532267569981440010) (lf 981886981804605498) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301325) (lf 134701315194918) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056419) (lf 936831191771381782) (lf 2056419) (lf 2056419)) (lf 8633850931400998748188)))) (node (node (node (node (lf 106663500726404) (lf 7379535384781250838556) (lf 106663500726404) (lf 106663500726404)) (node (lf 1062952877763674276) (lf 8634031099575349706824) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 101553310987325458780586000) (lf 138003608223792) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 7453250305681208459296) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 9150422824656682041388) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 8634103163766457532500) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901717) (lf 5903633718300100444168) (lf 8120901717) (lf 8120901717)) (node (lf 3227927) (lf 891813887195267128) (lf 3227927) (lf 3227927))) (node (node (lf 120409073885339) (lf 7822338320538517733428) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 134699301601288) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 7305649320498383061004) (lf 7181475939) (lf 7181475939)) (lf 3293511)) (node (node (lf 1351717) (lf 8634031089679745056822) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 137999044444186) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411962027) (lf 828743702276407316) (lf 131407411962027) (lf 131407411962027)) (lf 3473785))) (node (node (node (lf 13221666949) (lf 9150503880653881835548) (lf 13221666949) (lf 13221666949)) (node (lf 1369121227842879504) (lf 9150611991234194735176) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698602707) (lf 138001460822078) (lf 14698602707) (lf 14698602707)) (node (lf 136905708437688) (lf 7674674287159932289060) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117110136348821) (lf 8265096202707324796972) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916399583387) (lf 1008923972731666518) (lf 103916399583387) (lf 103916399583387)) (node (lf 120410684874907) (lf 7305676339897124077576) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 7674737355146901635140) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397517) (lf 963869284760207412) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 1103475376589717516) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727339076) (lf 7453313345080875483148) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424597)) (node (node (lf 1368103) (lf 8634103147273783115830) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1103489671583268896) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 936830092259754004) (lf 1957999) (lf 1957999)) (lf 1026919677798285323))) (node (node (node (lf 42334217805837) (lf 1008892086894460956) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 8486466156383682871372) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 138002265997386) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523735135) (lf 828753597881057318) (lf 8523735135) (lf 8523735135))) (node (node (lf 2214780949) (lf 1008900882987483180) (lf 2214780949) (lf 2214780949)) (node (lf 12685058205) (lf 1053962168028708954) (lf 12685058205) (lf 12685058205)) (node (lf 8265136760400524181660) (lf 5682263784414951669772) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3522861) (lf 999913472794493008) (lf 3522861) (lf 3522861))) (node (node (lf 1319063) (lf 9150639001836842729524) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 137998641790996) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 999876089399148556) (lf 61029808136231) (lf 61029808136231)) (lf 3514795)) (node (node (lf 12349391012) (lf 918836587021303866) (lf 12349391012) (lf 12349391012)) (node (lf 1495239061920104516) (lf 1130517866685792292) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811059) (lf 891795194289455126) (lf 811059) (lf 811059)) (lf 1117018059967332363))) (node (node (node (lf 1140957193) (lf 8486313016404165951532) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 1035940072937799756) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 5460866824533992112136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 999892582073565226) (lf 3211529) (lf 3211529))) (node (node (lf 5972959241) (lf 8486322028001467220020) (lf 5972959241) (lf 5972959241)) (node (lf 12752224440) (lf 1117018060370149476) (lf 12752224440) (lf 12752224440)) (node (lf 6510338137) (lf 5903633720499123699724) (lf 6510338137) (lf 6510338137)) (lf 3391803)) (node (node (lf 1843361) (lf 8633977046484216512566) (lf 1843361) (lf 1843361)) (node (lf 44535120453701) (lf 1103489670912180246) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 7231862348601457147924) (lf 66527500755017) (lf 66527500755017)) (lf 3457387)) (node (node (lf 102266125508770) (lf 8486529196882861523002) (lf 102266125508770) (lf 102266125508770)) (node (lf 8117504253868195217548) (lf 1130507971483648042) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859763) (lf 720660605996105754) (lf 1859763) (lf 1859763)) (lf 7822230220953321111580))))))
set_option maxRecDepth 524288 in
private def p30039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5840748b968cdf07a41048f8102c205ac0b38b9716da19bc5ce49bf848e09920f4c1e904123e045a28bfe92030634102466f9fc6098e0738b1083d30824322864903d23f9c1018b9c83d30b8c0f48fe71fd2098c7f58fe303aa2c445cd8b9f008602247bb863f8cde1b1a131c2090c9e179c2fd85f70bde192c3228b99041e2cdc4df827712020a440e7863f175e1534131895312b215ec4af426397420824327826292032e8432786451202098e18082631f362d5a4dfc5e70bee192c322854d055226fc0d08fde9fd33f9c171864f05ce3fa47f681d517360c0c141815f16d93fb61718feb8c9e0bfa7f4c5e70bf617dc325864517323c8c4b081a10a9a2bf27f3c2e31fcb193c7f0c15d06052d863368af2968b08247f08b4502ce2c445b08b37041a2e7a7f1c1db173e082c5cc4b6196c205ac5b64b619f6e2d845ab8f9b172e03ac5d54b618c9e1934055816102a92d161048ba3164a05945be8fe5168a3edc7f1813f16c2037c5de4fe5841a303a7f0cfe117463f940ae8bbc9fcb05940738b7c9fc7191c324809f028204a27f0c16702d605845b680e7172d3f7e15482ad12013f7612482e7056d3f6e1fa80709e173c2c5884bc5978a3e8a7ecc16b05293f4e2fb85ef0c8a3ebe2ba85c89e4308a41158be8978b3e043228bc51f3205840b5816702de17247cf8f2103b215b47e78fd316ea2c3c5b78b8f0452010c7d78f749fa73f3c0228fd3176a2f345e08229082a3dd27e9c0451f8208a47ba8faf01ce2cba7e0c0e716393ebe20a8411164e3f646264f218c8e17dc2f7864516e62fa45d98bf90aea0114114808d1e4a3dd42088bf497e710542088bf2978b3ebc7cc8161037e3e042fb85ef0c8a3c840418091011a172459c8bc51f8215d27d7cf9902c23e047e78f21845606fc02385f70bde19140b785c902ce15d47cf835f1e423dd47eb841118153c8611580470c8a17242aa8f211f5d2f561238fd28da31e8c3684b3b97aa2cec5a04fd98c8e191479280e717053f5e323864518063c946004fd58f2a1b225eac211041a2f52340c7950d012fce5fa8f2517e51a7e022807d0d3e034a7e9c2651ebe0ada37ec7ab0df93f46103801d07a52d1e32386451e4a0f3c5a383eb189d3f3e046808916293e963698fa504792ace2338ab29677082c59d4fcd8062014a7e5c07d0d2619be33786e104811a263d286889f931a4c03e4fc78a823e0e2f18f830ec13f1632f8ade9f8700e40364fc1805e3efe1d780529f7b06041834fbb808e3eba7dcc07d00c61a4c3d186869f6f00bc0364fb5805e00c40ac46798e4201f433c869c9f431a5c03e467180fa1a4c34b866f0ce219f438d8fa1009d3ece3ca871a9f63060c1034faf8312070a7bfc6470c8a3dfa7d6c31108d60daa20bc6470c8a104c20b8c151e4a304a7d5c0e716f13ea65d38f2517513e9e03082390d123e963d286e29f47193c374c161060d1a7e34f87950d2d19d633a86e89f43001c1b24f9f80ae01645ce4f9d8b8221fa7cdc1431ee51abe3c286ae9f33192c2e74f978c9219147c94f95843e3e4e0c982069f230eac1ab4f879f0e1b1a7bccf7518ca3de27c7c7a30d8d3e363d286ac9f17193c32586490c8a088c1138f89831a081a350c6a10f0a1b2a7c3c7a30cf93e161d784749f071eac3c54f818c9219141014f7f87d60f3a7bec6750d991dee3d3877a9ef71b3403e86750d353de60b18c7c9eef06240e04f75847201f437087a30d253dce01b806c98cb191c32284150822316662c8f2518c93dc632685f90bce0d1422c4f6f836e3c8a7b6c5c90b9d3dae304834109b211627afcf5f0df93da608681349ecf099c7b2c7990ddb1e9c3764f638c16092c13c46418c4e181415586409ec3064400f46f78f561bda7afc7ab0dd53d76219844e9eb70344143478f8f1e178a39fc79d0e7d1d363a687ab0d651a9e302863e8cf719ec3534f59855e190a7abc4af056e3d563aa875f0e093d4e39d8f518f561d327a7c65906053d36302863c9e97178c3a8879d0f1d3d2639d87478f561d1a7a3c649058e0b2412c82009e8b099c7a1c6b70ddf1e743774f41886a12ba79fc019003614d279ec19b04013cee310848d01a211b277bc5f70bd23bda79cc2db0cb93cde303854b0cae116279ac4831e6710c42264f318026006c1aa4f2f9e3a3cb60c682008433063410c81fe9e57196c794c16105fd09c613880a10185000620580009e4f0c6c1e54f2586360f4a791c60b055a0b5c13b4cd7813a030a668ccd119ae0e246694cd19e3233641c68cd09e4308f478fc6c70f461b82165c64905a60b2a78ec64905951c263d187089e370b6432e4f19873e0e1c66a4f1786ea18a41b9471d8e3a1e143504191831e06443014f158c8a0f4a38cc5f10bfa11e2000c00700020e241b1871908413c4e13980cc9e23058c7854f0f89aa101a321c6050c851c6638c847d8f461cca23bc47d0be611da786c50f0cb93c2e59484ab165d3c2630581b70aa53c1e23c84770c523c1277fc3151dfd3c161d5831306e93c0e1d783749e030ec40294eff87ce0f2a77ec3af06e506b60dd81ad003d3bee26e82e10cb93be62fc85eb1def0b6c77ac4dd0cb93bce2cd82029de3064c0ff4595877a16523b1c7a70ec53bbe26a865c9ddb0ef425947a98f561ea2775c43b087a007a774c19303a53b9e27184350959) (ReplayFast.packedGroup 6 0x314c6008b83056602640898f75095608345a38c4c8cf3192c2ea841b02e23e5c800864f0c8e19143248679174e314c6008c5708220acc62683cf168e3dfc77f8427041a088c622839d112919e632585d502e23e5c800864f0c8e19143248415081e2ecc6058c7b18c20acc1c883cf1efe109c5a882230cf126ae1b4822d0c8a3e6432581710baa17242b685550d9240047cb8f9f0c9e191c3248b97176a2f445e082b3072219c42078bc3079e3dfc2138223167219e610688948ce3010c33843699f3205c432285c90ada155436490011f2e3e7c021901706d22ed45de8bd117822f34114816b072210545b7807d08d63fca1b4c6c9202e3e640b886450b9215b42aa90011f2e3e7c021815f02c22df44d58c3f185e30ec1c8846b082a19e41b446c98c96173c3648b3d16ae082c0b880fd16da05b45f281d518512db607380fd16e207545bd4b5782e21b247cb804b181605b47e08b74967b192c0b885d50c8a17242b686c920023e5c7cf80430c9e2cf41118f7f16ae302c6008c0302de103c4d58f7496af192c0b885d50c9e3e5c59e82231efe1b241148b6d02de2d5a5b6c1710c8a17242b690011f2e3e7c0218c5318c2103c7ba4b578c9e05cc1814b3d82e6193c5e283028d9305cc0b88f972002193c32686470c961914364840d0832104420a86c718ca3f5c2e4856d0baa313462b83cf1efe3bfc5a3842702ae088c622812f041a0e743f546c9a00205c47cb8f9f00861b247e589aba00e08b45ff46c982e240047cb8f9f00861b240b8816b1f2e039c5ba46c984523f2a363c6470c8a104420a8fa882e305c40af816b1ffd1a6e2558c148b87163c4f94087810e02245dc41718b8605c480080430c8a19245b68b73171e015c3638ff90d922dd4103801d13562e5411a869b0bde17e42aa855f170611e41bd49ab82e240045b685c3171e19145b98ff90d8e015c02185c90aaa259c4b7822b16f125be7bd81c28d9305c42e18b8f1ff22dcc363900116da015c0218645045e1b245ca85c90aaa1a6e0e186cd0eb61a6c03e896781122de2364c17116e608bc2e18b8f1ff240045b686470c8a1b245c284ab0b1e3f12364c6c70086191c3228f2507a62e0c18483150abe2e041c283650e3e1d6c36681c28d8f191432481830312081c5ba45c382de058c7ff41718bf617bc0678b3d17e60b8c14182990d8e170c5e982e3019e40040b88c1f01320a0c119804312ce0acc31f81c1030a3fda31fc6470d9a1b243ad87950d461c3406982eb09ce13b40bf89aa8b872cf45f98283019e17ec2f782e305321b1c1198043011218fc5ab8bd318fa015c11986470c8a19245d88c0b056625a44b985c312dd2ec632386450c92081c101801d04120f4c7ba841318c12d5e02182330506022431f86c700ae40045f8896716ae199420c8ffa96af19143248f7917620824101463f8c8a17242aa863f038d1b1e119900116ae1b1c3d186e120062e7a4b3c6470c92259c4b44bf3a0322fca80dc22b0c8a17242aa863f038540660b08bf0a02f058c0b78bbc8f1b1e9c3c685e297e703bc61b4bf1819e012c58a45c38c8e19145f881c70d9a1d6c34d807d077e170c6308c7d1e4a3f4a5f8c6450aaa17042e48c7c97a7033c025816316292ece5d68163172d259e27080cf0bde19242fc897309da11e44b34b3d81ce2ecc0b18bf917e605845f890011736015c02186450c922cf45f4820304122fac044822d1ee92cf60738bb302c22fc4118816317f22fcc0bd8beb20022e6c02b804301123dd4104820d04162cf47e18bd2a02b08c4809c2b305d1404634086e4a01f0fd4037500d86260dca805c5550b9140262e48c24a00f08c41148c0ea00b15b42e44bf38c8e19145f9500381120902800c04b02ba059458a4fff8c9e0c0a7fec66505d53fee03e82eb0d321c3e3c2870e9ff3191c3228411082a2e147928b8283e71a6c0f986d58eb61b527fbc6450c922f5c7c48bfa97632ec41598c0c9feb0f4c60a47178f2a1c5a7f9c69d06d21c8638987209ecb3d944df447d80fa108c23e869297172fec1598c0e962b2c545c54ff1856607ca7f7c66d14713fb621a84e3095d3fa62718ae89fcf01640f94fe382ba056a37fc7a70dfd1a4639c87130d211a3e36a875b0d1d3f7e33489609f6302b4058884897932d845834b15962a2dbc07f8b0e962b03bc0758b1497172e2c5e480e716593e8e1b7847e8e9f1e9c3a7479b8f3a1e6a5a2c69b00f91cf63d3873c935b091c13347c7848e0ada0f4cb451fca2d145d181e90c9e1f1c5cd82ff06060aa44d647c78c9e3e5c3e38ba185520bfa3e3cba30c9e192c3e3821f173b075417f47c78c8a19243e3889c935b191c322815f02c605fc5b68bad0506272c4d684e5136d2d5e02386450c923ddc0e08fb117392d160f48167173e2d147cc8b9b0456011c323864502c205bc5cb8fd3175a02347928ba900b610447ba4b45978a193c3258f971f46075410f47c791e20b9c44742638f2a1b247bb41e984c63f94131864f05fe2e7c13181e9174519be21485d083d308b4324864503d21f1c1048203173a082c7f18b99162207540448b9b031207dc36987a50dc60902131c2091f02059c5ce8b9f041a2cdc337816102d63f8c5cb826316d919be5d0864f168a0c1a0f4c1e902ce19ba5a2cf9b16ae03ec5d5466f83d219bc0b58b6d1742)) (q (ReplayFast.packedGroup 6 0x2c2a44bc087162122560438b3287f30fe432e41f59f4a07d2445c531003d1e962d7865c8e171bc436dc7890db5054e2d585d482a3054c32d81508c7b189431e46d380ae0acc1198189050607dc36987a50e16404a3d9c2d9043d1c463ad871084c708cc023826320251c9e32d82fe8e37109c1fe46ab8f461aaa03ecfe500f91c3602a8083042200a403046cd80360d6a2f3c64d0bce17e4356845901911b1e04f801e83e701140238b7280fb021c327807d03e61b1c58841f380fa021c32781f30d8e2c920f9c07d0c9e1b1c36682b31ffe01f47cb864f0e1a2e740438b210c9e191c32586491632087c0f9470d810e3c42366c07d1f2e021c3278b1d0d8f076417f469f803a0d6a1dfc36f08f501f67ff816300fa2ea402d83bf0d3d19960af8478877f2e6c5cf8bad0d8e2e8c0438b11008e199432785e70bee17bc32585f905fe076c3568b99174a15441df8b37005e014c5d58baf075e14f45d384750aea15742328ac080fb01f46188fff1f32058c3278c3b09560bfc0438b250bce17dc32586450c92076c34f86ad185a15443668171040e0ebc00a80528d9b2f64607864f0c8e192c5ff821f0416234c29e8c3e8d5b00d4780469f8c96175231fc047203501f603e8f98877f08440418f7483e7082c44c41c3808e070a03ec64b0c8a01f432482071ffe060c00e86650bf617dc2f785f902be058c2e482990aaa07cc2ea857508f23bf20f9c16302be021c58d8b2f161e011c0e18099050618fa03ec5fb0bde19142e4855500fa2fd460181f302be058c14c8b850d9a31820f9cc030312011c60a8bc3011a406a03ec6450b9217ec2fb85ef0c963ffc0af8163053201f40f9869f005e17547df857483e7058c0af85550cca2fa46058b75008e0264141863f038d01f60f9807d0d3e1c6c38641f38c9e192c11185fb0bde0a640438647163a2fec5f48c0b16ea12ac1418feb1116076c59d407d8566199402b864f0c8e192c322864904461ab4393820d010622643d9889d09560efc5fc807d031207ca356c0870c8e192478586ad16151c6e159864702c6021c327864b0c9217e45908c1f09563fac0ed821f17ae22641078b43005e01c47cd80531e023dac5af8c111836112c4f046998d3201f2386c64f0c9a191c32586490446100c38682b30e4e1c6c60b8c69041a12ac44c47278c9e192c11186470c922d0c5a884ab11322cec0ed8fea8e37191c32483d9112e276410688948e1b193c32582230c8e17ec2f7864917f62d046058c0509560f6445889d914d22cec17381db0522261a366c283013208cc02386470c920acc0c4896912e6072427686cd0eb61a8c069469f8bf617bc14c80870c8e192458d8b0f164a3c2c34f426384c61c32364c42b0ba91ab610688988d3f0acc14189688d3708bc7bb46978f4a1c9a349c04300fa1a4c3d1867d009e00144b7400780fa1a4c34b87a30f2a19f438d800706c51a563238f148cf30e5c20f4671885217522e1c0570b85001e003804e8ccb08b41198bea8b870264141869e86bf0084032430984162f120b8c5f70bde19147cb8fae810f40041848089173e0c24045807f011205c432386450c92021c0b0816306be2d1c33c86950d5a199461d8c6118fa0acc2e146658d5a19e4184807f01160d7c5a3808702c2191c32286490d9227cc4fb869b0cca19c234dc6790c92191c3648171061202241af8695010e057c5ca869b13d6119c63b46c98d5a05c4184808901160d7c34a867900fe2d1c043816302c2057c32385ef0c8a17e41598b7d188230c42c78479156630da356c171061202241af86950cf2021c0b1816102be3e5c3238bff16ea302c60686650d362adc2338c088d37021c0b1815f0bde17e423c469586d6304a33cc30900fe022c1af8b47010e058c0b0815f011205c47cb85ef0c9217e434a86790d920acc34d86ad12ce3184332847918be119c4f84967810e058c184807f0116057c36484ab01de31ba34dc36b0d36313a44ac4ab183d1b263648b351efe2e1a1afc5f9010e058c2f7815f06be11fc0b08309011205c47cb86470c92259c44a8b8b183e11ac4f5489582e23e5c184808901162fec043816302c201fc34d8c330566225234dcb43183e3dfc34d4895810e057c184864512ce17e40b185ef06be11fc045807f0096191c3248c69169631ac255846b0722316c4e883cf07de0ed2043c08706111a7634e807c8d932e3c2558b848d5b31f425586470c8a316234ac6470c8a30bc61d8f25095630c233ccfd70956302a338c58f18610bb633282ec882f01f434987a30cfa013a1b4c03b00d90c261b48309181e05840b58fab17710c260b88f9706d22fec8008b9f0c9e1934323864b0c8a19241598309082e30941b585d51846304c1c88415081e307c60a8163079e3dfc5dc842702ae2d0c097881e861305c47cb836917f640045cf82b30c8e1914324830918263c9460a836b184a163c3308a0a86d719148024309a00205c47cb8f9f06d22fec118804300fa1a5c3ca871b0c8e1914611839106d60d9418483111fe90dae32285550ab240221b4d00102e23e5c7cf80430c8e192c32286c91f3217242aa856d0baa106c1b4822d1356057c0b1867900fa1a5c3ca871b0d2a19c463d8b931f5a11ac631836b06120f4a338c3910ce11a5680081711f2e3e7c116804300fa1a543d286ad174e) (ReplayFast.packedGroup 6 0xf1c2024ff58a46152a7f9c72f0ed12fd62a6854b00822fd27f8c62d08e93fae12880b904f53f9e3bb85909fcb0b842de806b04453f5e19c8349003d1b3600986cc9f9700ec03a4fc98a3e15045f9cbf30ed53f1e7388d45041a3a1a7e2c0af1e913f063bc85949f7f17546f4c5ab0b9134366f48d0d07ae341a6f4c3d907b637a23c5c78b0e8611327ddc7430f153ebe2d9865c9f5b171c2e74fab8a823ea63b386f09f4f091405682669f4b091413343bf8c520efa7cfc4d317593e6e17183029eff147c2a04f7b8a3e07bc2c94f79877a12b27bbc4991eb93dae3108f5a9e9310c4243844e9c9f18840688487015e11b47a4844e9bb707bc1de8e731bb60a0c7274f198a3e07bc78ac3bd0b2d3c4e219849901623c462278f0f84ce3c2e37a87449e0310e42634efd886a3bb276ec7790e05387e3b3853e9757182c5d54c8189ca12ba63ec61504920a7c1338c7b852e0a1a63bc65b060d31be0988d1a98d718943534c69807601c20ccc1990336180a632c05904522d12631c07105c201ba630c3cd07a6133c0664c5f80b610443924c5b810602346404c5988e20c741bd4c57831a07fa629c03300a5313e28f8542989b3ba40f04c4587b20f5c6774c4199ee03bc66e468f841a1a3a61fcfd504523eea61dc03d01911a3e030868f1fcd30de2b681d2812b025404c8cde9867010400f4c318a5a18ac3014c2f84960b7c13c4c2d858607fa614c2ef04a60b12612c51d0a81308e2188481089d307e3b68760983714747e34c1789ae144a609c4d30cb930462698458819b10fc26140c7819a004c0634c0f815e04e2606c5fd0a95302e21c8f6a981310e422c4c058b561972601c31b06e93006289816f06012ffe3b2877c97f7177c2a14bf98b6617521aec529035615321a9c353002e0d725fac31506a92fce37a826497e31cb41f04beb8e5a0f8a5f4c4cd0872116a5f2c3c716a12f6639e87630a7e17742264bd78872117a5e9c34b08bd2f46316847e979b18b41494bc1868a2ef621b845c9773058c2884bb5885614625d9c7790b2d2ec62fe854d0a96010418b8354975b10dc22d4bab85ae197236bc7770dad2ea67af89ac974f106c2884ba58e7e1c025d1c4cf078e13025cfc4d117352e763bb87289737047c2614b99868a3cda5cbc0bd08bd2e562948527003d2e4e21c84c0971f0b4c32e4b8b8d722e1e0598138970b1b7c10a4b838dfa1aca5c0c1fd0b4d2df6396875296f7091c15d4b7980b601645bac51f0b2d2dce21984b296e3011c38f8fb31efa3e8400481c296df133c2634789879e0f4c18a8f0e8e3b011423587890e3a034a5b6c02701120e7402745a58a5616925afc4d702b52d5e017806e96a310fc26584f109812cb62d68b2c9117119c06945338a66222a5a5c6590b992d1e26d865c96870c641aa4b41886e116259ec7730ea212b259dc24b04ed2ce601e809d04e6030a59bc5af0b512cd6292854a8da314742a141f7856608c435586d1166a00340fb4b358566043a599c4371ed52cbe39683de965b14942d44b298b5616a2593cedd08323b6a592c24705692c8e1ee80629643136422d414d829a197258ec0f31c3d2c6e0a783f700dd2c662a4865c96230c4c1aa4b0f803a0d5a585c6050cb92b0600c81bc87f301b4038814d029e0fe255bc5a90a4a14cc0de4ab389b219724b7c19103791a06340804e8f5719dc37542218b62087a10ec2210cb208723d3c0a31ed51e8e21385d48293052403641f58b62088a0c3c0590416061c0fa479d8292052c32e431986320c5c30142978dee1baa147c28f0bea0a5a0fac22903e91e5602a8fa68f27011c4b745e78062179a3c8c0591fe119e604586788f1f08b412045c38466170a3c4c4111f590006048800086bf01541af4787810e3c2a3c2c3a11e311dfe01e8f12809f010c027410f80ae043a0e0c0470381019602a80648223015c088411380ae044a1b3c04906cd0d96024836480c3015403043c380b60f0a1b1c04906c5071602381c48393011c0e441c7808e071a069c04501a50f0602d83c080c7015403141f780b207da31ec6050c791dce3ce878e8e971e743a546fb8f3a1bea3b2c79d0ec91ad63d386b48ebf1e543b946c58f2a1b12392c7a31f911c563d187248e0f1c5438346f58e2a1bd236fc7150dbd1aee38a86ba8d531c54354475d8ebe1d723aac75f0ea91d0e3af87428e5f1d7c39747238ebe1c8a35cc75f0d711de63c4877e8e5b1e2439647678f121d9a33bc7ab0ced1dde3d587788edb1eac3b647138e261dda39cc7130e711d6e3ad87868eeb1d6c3ba47598f0a1d62360c7850d81178e3c985e28f171e442f146778f16178a008c677002119ce33980108d37011c34d49f78076403a138c03d04e11536303854c84f7182c13d45a78c8a169a163c649058d116e304845a8987191c26145a98c8a16a2262c6470989131e32384c68983191c260454b8c0e152a2a9c6070aa5153e303854e8aa3181c2a844618c12118222ec60908b91166304845888bf182422f45a58c8a169213cc60b04f109f6305827c84ef182c13b42cd8c920b32164c64905910b1632482c48993191c26449f38c463d324f8c31b06e527ae0438b2e93c3021c59649d9810e2ca24e8c087164d26ae0438b22930f021c5904969810e2c724b3c0871635234e0438b189163021c5874899810e))) (q (q (ReplayFast.packedGroup 6 0x1e64866c6ed0e7a099c2f0844ea06b0bbc81a4425884a1452865c1b30aa5432631284749433122c2508a188743007c12d84430c050e2e1c583a09ea710cc5b98f5308992ffe5ff853ea18f431c585478988521e223a6c74d170d43162f2865c97672ecc3a94d1585a6345486290c787d21752862c6491e360bc42f69032a18719ac3368a0c96f72dec860cf5f137d2ffe5ff8596a17f1dcc3be85969e7b3cf426784c30bd6133c3238f1aa17b0a6c35350bb8cd6258285cc4c30bd6191c5c744078082101a85bc29f1f4942d63b9877ca16710a428850af82ba1452851cae90cd22b9a850c57f15c541be24a8497147d41b61978c4ea0cf41b42294ff7926e19a449a4f9b8332081a79ec16705b23f82779c495092e12045154e4f909a19a44254e0b953219a454d4d9190ba356e334885e9ab319a44a74d2d82e63e6a695c60f0c2a2412690c495092e246a001c22d00051e5604187949a3b00a4837469d808e1a721c2c38520cd316e2678ff6964702145914b1b8862393a3d1c5b50f451e3e046878e8f8313343e0430d88120c323e8c08918b50d7e03f835e8e1f191c3248129003619141e9816700f91b5e01b8b1a8d97167c79e42ed8b6e16ac2da90a1079e0f34856801700e904fe2d5813f0dae1f4402d80551aae015402d85b700b234bc690805500b2016c69785b7205234ac02b8d171a3a356c6ac855b205e080c0b281670d960ac46858d490e1e0a0c1764d219e5a348268ec5b700ae015402d8d1700b234bc32c8ef31a2b0b0c7f04cc1879e0f3421c87b1862a117a36bc13f00b2015402b86570f621b5c1ea87d10b6e33045cd8d1502320f3a5cdc3cf079a00741908b9b0409330666087b10dae0f54857813f0f6216dc36b83d500aa016402b8d150b66195c1e783cd097e007400d8315037a34b468e8d33018614f4673845f203933063d885b70dae0f5458ec201003a0f3209fc7b1216616dc36b83d500e200dc017807300ae016c02c90a31c1633046c8813f163942ce3d886d707aa16dc858c071215f005c1e650ad8cb2195c855c11f214f130c3008f1ca14b015c02c8b7a8fa31f4485290a6a15300e403850a780ae016c02c81691c1542963d885b70fa2429402a805b00ae05a468b50a58dae428e1ea90a180e22e1600a82008fa31ec436b85b707aa015c02a8059079a0f3c00e8017097a08040388d148f9f068410a47c1823e424236bc5b30dae16d43e746d78b6a1b5a3dfcb7903421ed65c287828daf16dc02a80590f6a16ac0d087d1042a1b5c5bc47bd84a60a423ddc0b11e911ee60b983068f6316ac3e085b30f7e2de43c0872f00b601542da87b907c616dc3d880590f061b7c3dd853d04291eee2d987bf0b561f045bc877d0eca147c2da87b90a7e1e043aa865700ae016c19383310f761164217843909661ef282cc35920b20d5a84fc5ff0ae9427629285ad0a99426e12682d1058d426601e80caa12f0cc4627507b81660cc45b14c6fa0f631bc7014cd989a6116a668c61d0c261864582478581f6322a1c5c38b19a10e861c58cd90f0a336a1c5c38b07414256522832d14fd424e553833114f9424621c84c2a11f180c18c83c18a5e007a186c30d07ae0f02630c5a118c1418e26b82e120c542360c581d288fb08b4048847ca11732640768d6aa113121c24684931531421e26e815aa10b136422f5083827e01ba840c433089941fe2e38572a0fb0af410c4d2b80aa016c695507b826604b468c50798be6180414c507784561a6283ac62d053141ce26d8baca0e3136421b845e8d3b015411580830d3941be1088064838306140e0506d8e8a1bd41364ccb871a0e64665506b82c201f2834c2fd0a25419e8338ec1074a3b0a833c39b073a3b52621c38518a20e6c6214385870a0e441c78ecaa0cb06841368cd59f5215121c5c38f07220e2c7704ccf99aa0e0466750638b6e1972830ccd3199a0e0c66d505f841a084465a43a3841e32f2184c30912d10e8682f83a107463b5282fced1074a3b4a82ec38b1b7d416e291854c8aef17f42f8847a8ae715dc2f88572a0b313645d6505781ce35aa5e9c43709b22f4a81bc185206d41560d08544a08b0b5482250538b66152a828c51d0a7d413e16c8306a09b02c4229504b8f560992824cfa90a7d411e5f98c24a023404411e4caf993e03c4657504589a2047c0aa504385a21972820c2cf060540fe268865ca07b02c44d686f30e863d2281dcf0b135940e629185748b4716842d1856ea06f08ac3c95035840e0804129903385a60b1a818c30b07020d8a817c185046a070a3c8c0c901861b5626d84588d6300bc029468f802e0074775845c801b0c541e54005812e04c4088400385660834002810f0006003434740058d621abc36a868d0f2200140304ef585aa3bd2176c23705d91a3e114868e81a70264069502d888240ae1918602a053064c10050278b3a0c8c1e6500182fa4002812c7790b21408e3bc8752a0431ddc3754c29859e30a280fc3bb0b2114e637586f50cee1e8429c863aa03b407405680b11089407640180af125d406e28f852114e9406632482cf0cb9405e3168602a0270dec1db4269865e114c3a087450ece1bd42a185df04d1403e19790098a3e14fa803c62d08f1400e2ec85db1e21400626b85149fff0cb42c0853e9ff7055c0aa803700e13fe610c8b2c9fef) (ReplayFast.packedGroup 6 0x174a25bcb1d171612dc3f8886f0cd221b4302866b22a2216a3f8d10705862c745c584b7100219241dd90ab0fe20b3c89891590a3e068419890970ec21da43bb872f0b220f7c8adc5bf083617428acc85722222192898c83b222220fa3f8c6490ff21fec33591470fe142ae5c5866918521fec4208867103a0684122829f20f72fcc84b4d81848a0a7c1324beb8cd22022400c80b0c9219a4404866b228e20025c5c4d105aa42aa25bd10705862c7425b8d81016619241dd907b1716456402f8beb0cd630a4167915b03420cc48aa83e309961cac4db86ef2261456e57d911115c92fae0598beaa2b3192447888ef0cd6236c8a3c2cf2223132c5854b8ba2722e2c540502b864240aa83dc0b30cd22a0c5f5cafd18520cc45f54d8192c219a4335895f12962e2e3029150896f441c25b4a6b91e619ac46e498991e6453c47546a7833e416a25bd14701662c7487b82c307762e2c83d86a70cd6360432d84cb096e12e41648f1d05c6090c2fa85ff04a6262402f911115ce26cc30d90bd04ce1bc437587790dee453c1428ae3037e15d24c4c66b14e229ac4c491370a3e186c37586770862432452d4d81963a0b3c09290a68d4f41ec1dd82c3163a451c5c580b321ee360432d84cb096e12e478e82430bea094c8ac805f22222ba435382670de21bcc39686b90a0f0f84283813a8d4f0a6c3535159950a29ec53991350de61d0c61190c914c5360683d83bb05862c748a38b8b016604ac8808d8100be44448a6d15715fd361621585109b0343dc5428a7b03420f3400e80170642432406581bd14c636046c284651b0541ee1dd82c3163a451c5c580b3229a456432d84cb09723c7412185f520f619ac7a688dca0f723cc47388df066242f413386f10de61cb43a1907aa2b30b0c58e914707762e2c8a680b30c9245648ad833118520b3c80c8b0b1122429c2f682450c36042c16282e3053a099c37586f30dee1ae43a18287026a03ac229515b8c9223941678b0aa2b30b0c47991578c0a40628aac0b307c61cac398873f0d7611445c3842f0216130a8a6c8bd117619ac302915111652e2e059866d0cd236cc8a6805f22222ba42658b8aa22306841989110971702cc61482cf1386429c85b810b17161bca8a6ca7b1852147c89a86f10ef245326d9c6690166239c45e8c290a3e0cc444990b70de21bcc3b387431b651a9e3538afea2a7121424b8ab8a28f441c8a35151899640628a7c5210b8216428a3c2c30776451c26589471242147c198914f10f5451e8a382c30c920eec1678b0b12aa24a4441851f0662453e02f83e30e521ddc8a6c591229716fc2e7514980be0f8a6acc66d1ab1451e16183bb2286147c3368669110a24ac4a7805f06620f8c39587290eca1ddc7ff8591123a16fc8a2c42b0b99450e3348956a283130c89fc5eb0cb944f6464866b117d44ee0d0805f04291ed689987b50cd22ab23dac66914b223243da8aa2a26719a449b483b908219ac41d485790ce19ac42b4d5b8cda356a5f5c8f12266017c5f586f0a27329bc3358a82a26723c489989caa26f44d43358989226622ca89ac8bd132644ce0d09131848a09aa897ca710cd62a12896caff0cd62b9a535ca6b0cd629ea43dc8850cd621ea490c92b0cd624824a3c9570cd6251a895c2cf04a60bbc16351298c561ef2893c3df0836175258ec2c316391ed60d0805f0f6a2dd285cc01d04010b0e1698adf21720b0c1e6801700de088a14bc285052e3e92892cfa904d5448e3b4876b0dea1d0c890d11904d5447e10f8223223b00e4037511b8366087a88cc5e108a1445e3a18452a223425c81acff307c50b0e56f82c322220f341908e0b099640d2705ce0b222b19ac3368aaea22719b449642c3858644464f98f6ca21f19ac57842c385862b7c883d1071ed9440e8108596a0f7114c28183de85872b7c85c82c3079a006c00b8315019641ec57d8b0712be2a0443683310cd602cc5b1910315e141ee336866915e62bf44b08a8310de41ec88142c38586132c881910b8bd640d609284c2a05b1e043978ba7974e0f7a6d9c53f0c66114a161c1f915be42e41e6801b002e0c54065910b221a0b0c0598da190e219ac42e42c3879a0c540f383bb221e2b9c5388af50a3e2dd4198877d1b5e198c32f8da11b660b042e482c30642192426190350ca626e4122861b0ee610c455e86292059443e3358aff150a2dd4198877d1b5e1cfc27f8452a21b258c335894ca21707e40f383bb0cda19a44a78a7310be2ba419880b316ea2d8c3be8b8f0dde12e485b9035137544265ab8226a20f148c2a59105862a0f32881c4cb171d44062238127098543fe29e8264a1fb2b9c2408ac2a1f710741ef50f986623cca618c64904a630c287bc31b079942e6268811f21712b7e56f90f0a1eb042c25850f38596059c16250f185a6088c1f585d4a1df05cc17190ed85b20c0a3a6c74d16e52e3e3248b8ea1d7014c0f050e985b2089a873c765189d1ec600f80c30f611b1e22c845b062a1b1a558c4e71561439618a8458972f13641a68b96a1c70aa414750e1813e030a79ec15d0a252b7e79e8d151fa107a656f810d03d13d567aa82baa1bf135485950dd8036005c06450db8ef22dd286cc4310ee51106220801ea1af13545854f5f9ebe2c9286ac7430ed1434e81184b2a1a30c8c18a854a8337066c0c6854ca19f)) (q (ReplayFast.packedGroup 6 0x44e43348a81055645944c78a130fd30a7424e82688e3f16d42d9865714ee2bf402f866b22aa2b9419591651479189e05985b50b6616dc45c88e311e20cc4334866b11de236c1559165111e22a414e849d1f4a3c2c22944b78b6a16cc2db892712c2254c440805f066219ac4a5916506a6031c0578cee8653200c31384b7065206842c1c331212e1da43b587430dea02c48904329896e200c16185b70b6a2e6c2d9832910ce215c33488650556459440a882f048a0cac80e849d053a141e7878452865312dc4018627058616dc2da8b9b21ee0bb432b83bb0166017c8aa83290656141c334866b0fd20aac4078555018e33c467c8cfb082a0d942c187750e3d203e2d9880f22ca28ec4be85210c2e453c12282af0efa31ac3b984311451203e2d989b315c6091430d8521229e18f43be90d915711fa62d98657225a361451f45078586195c4018627096e0eec02f9155065602cc2d98a410fd22bfc8b2863d15d22b1461187410e8a1cb435d85068fd312dc1dd82c30cae200c313805f22aa0cac2d98a410cda361457444b78c4e200c16185b70b6a2e6c87b85b3096e20f4420851f034219a441d883f22ca0aac414880f065e091430d8c4f0ec219dc2178431219220e225bc8030c4e0b0c2db85b50b66195c1dd80b30fd221d40d087f3065e12dc4f9866910f512de2da85b710fa0aac453916512ea284412284b7229d229e3358a6d226e40848a7487d8cd216d432b887ba25e361450a4875a1ee0eec3348a790556262c122861b10ea27cc80d915b14e921d62178431219229723f4c0b30b6a16cc2db865714f606843f48a850fe60cbc50b91650c7a29cc5318c230e8a0aac37a91348fe702cc8918c4e8fd30eec3368a730fd22fcc6c28a168fd31d843b587770dea2dd488391348c4f200c16185b70b6a2e6c31387e90ff619a44f987f88fdf445c3b447e98fd21fbc198851f058616dc2da8b9b1006189c32b91010ca20eec05987f30cd221dc43e80b30b6e195c5358891053a3e94378872d174d1fd632f90248fe70eec16186570fd2200c2db85b51736189c88085b30ca221dc44987f313e623ca3f9c0b31b6642dc0f390db0de11fbe16185b70b6a2e6c4018627117a19a44f988ba8fd30b0c2db85b51736200c31385b311ce19a44f988e48c4f16d487b85b707761fcc28f88750662189c3fa87fb0c2e453c3be87650a7e15ec3fc86410c7a1fa43f7824521b1189e19885b70cae0eec05986270cd221ec198851f10fb21f4395877d07be228e2c8841b0b7e174a43ec6ef0e7e11442f086430536099a43dc989205a29aa313c5b50b6616dc1dd88ed10f63d6447942ab84a630a41778627055640a4148487b8662147c6d9857b03ce2ffa43ac5b50b6e22dc45e914f0efa19ac3b288b322ca3e7445147f38b6a16cc2db88b511ce1fcc47080b3229e1df439f86690cd6239446b9165114e0cac79a8451119a10bc8644803858616dc2da8b9b077621d4401887b101619a44f9880890f70eec16186570cb216dc2d985b5173621d4401887b10fa0cc402f83e30e521cc43bb86bb16ea079c853810b181d21f61dd88030b6a24ac33489f3125121ee4ab866913e62552401c80310f621f44058805229e1df43c087650e5e3d648b5487d8662147c02f83e30e561ca43b287770a7e164443e8f591a3d248632f8d3890fb19a42bd895c90f7200c2da892b124a453c3be8765124245947ce8910900716d42d9892312ae2544401914f00be1e04397916690ef18ac324912b185212fc5c281991862007a43ac2c30b6e16d42d983bb10fa21dc442833110ea19a44f9888290eb16dc2d9887d0a3e2d3c43f85910efa1d9429f857d10ea459443d4b9b8cae2e6c856516b8a4245ac198853f07c615ec02f8808a2d716d48b4c92b0cd224a28b3c3e3128e0cac48c91658cae36128b1c2450c3e19da8b0c24504c9457e7d4826ca2b742d48a7515982c2055a8abc5ff1e5d45463039018a283455c6d0cd5b1b41442e32482d5023e45023ded0290f790b0e16184cf221640628a3d15714d544c678787baa22316fc2c8877d0dde1d9413686350a81441e0f38c28a17b10a428a500f8cd219b4859894e859b18041664f9d8afa403a68fc9630b82256a5f9c581201d2f8e1078b749717109c2e64b4f9f3a221258ecbf30a8520061f18ff30a8512e6198805f22a912de3be86ef04d50b0e58e8b8b0c9212dc161884d0cd219ac425914710850b0e25b82c3155a1924334866b15560b3c58584cb152d0b0e88384b7163a43dc1618649077620048988d1f0cd630a416791510a3e45640d0911100be2d3c58584cb0972266478e82450bea2f8c395877d07c2456c2c84be38dde42f41324b4f8c920b3c8ac866b2222017c6148b8b1342382c12284cb214e197408587b90b22197c5a78be322bb00e403a47b98efa1e0c37786bb04ca04dc14d87b8a223295c8888a4ea2b3231c888913ca2a32a848888a929a3f12dc1dd82c321ee2c7440091311716296455788c91546017c0d090f7079a007400b832100ea06f48648d251a3e2a342328d22a26324dc49a866b0c0a454449650ab8fe20f82400c6490c62382c3348c29059e132c49b88c91546268c32e851f0342091430a829f0bda17942f48265058a1bc437582e30ece1de437b82850a8216440df855b0b7e15e455447f18836) (ReplayFast.packedGroup 6 0xbb44f985b50292133430486490cba247c490c4cd1811247e1f385c91695238e1a5845885db0bb446bc8c5079d2336568866b15c1231643b8148918313b42728abc917321ec2fa856e90f7080478e48778c1216d426c9018873f0e7c1cc838d1d7d200e2768ab88f1317fc16242ed829218241dd8439099a1f04261810b203216dc17685b30b6a1e244018955101224a444189630a3e017c43d8b750b22223c400820b1241200e0a487c110ee368430484cd203216cc2da8802916f091445ac29d04c921de3c48149099a182480c85b710ee22dc8b28a6a90ef05243c484cd0c1240642db82ed0b6616d421c84c310ee22d428f90f702160eec0d088b722ca44bc02f887b229e164433585bf0cbe2bb46928845037a062c2b948b78c12133480c85b50b6622ba43ac6ef0eca09ac43a8542916b133430490190b6a16cc45791652259228e12280ad053a3d1409c487b8f061e0435d872f10f521de2668439077623cc5428aff0342017c28f88a28f1305243e0878910ee22ce334880a90ef1e240a484cd0c1240642d983bb228619a428f85b50b6e24ac442805f10ee24748b2882a90ef0cb481a8ffe8f1305243c484cd0c1240642da85b30f82200c6ad47898292133430490190b6a16cc3348789100745944574789887213342618609203216d42d985b7021644041dd87890a3e22cc43b866d14e6237c4dd805f0342091414f826510061bc2459c51f0c1240642da85b70cda29cc46f8aef00be06842bd8801184a0c9c3b4845f0d7202ac09c48af899a10e422c8be9062a00fc1ab48a98a5206a42a648a78b663fd2451c801111f0c9c22c48898c52180a440d15f189d06760e6852f033921f61e6801d002e1b1a43dc05f07c604e443ac3270156117a431caf5229e2bb2422c4cd087220f6020803d08bd189e2d990d08293189c0a482cf0c9216d486342c38b6643441e8414982920b0c31385b5108a20f4705485785e20b12422c5b51a2a43c2421c3310fe520be2188ab482930b0c0a485b5079d1fde3968779212e2f8c1f1478995fe0ca63368ae882930b0c32487890c0a0ca427f862709aa2e3c0a443298f12181419486490c4e1ee48a0865b218d1ee63248ef48f130b0c3fb832905861e2441784ff0f720f3a41ec4ff0f7340043dc483b97d6202a417c6491b420b5441583cf09ba19742ea8eff084e0f4c00e8017037a20bc535912d03422f6c1978839949620de3358a36905f19a43368ae91472237c0d0832f17b520ae6ac910c903301041ac481586622f623dac1cf225118965e48669221d0ca63c4812b0586192416783290c4a2c2c86384de86530b0c194878902561ed4334866b0c4a2bc23dac32905861e240958b070cda2bcc312c7b9079d13fe21483ce829305241e7432985861fdc161812b0c4e1e243dc82cf0f6a0ca432486250cd620541f484271616451c51b84ff225920561678f250c92431c3358a6b225a06843f98327065e0ecc51b4625858604ac31387890f721ed419485d507d218948a3414989aa052428a480f89aa14423ffc89301a223423dac32902560b0c3c483cf0f721ed43fbd0d107a51ed6336866911be0f3c05983bb15d2147c0d0911115d2237c0d087f3065e2e2c51c478985862b7c1e74625859e19241f484271616453452584ff83420cbc3f9414989aa2c2c1e981490f110ca616186490652189c56f82cf09fe17441f484291616443227fc64902560eec2df83d306420c8c86887b50a3e16443be87810e7e1d543dc910d0c0a0aac27f866b11f6250430d8433095a1dcc27682431276189430144ff928a253c21984ad09fe1fd6057844e8f730f4c00b806d0f111ed616786490f6a435c4a347b5a21a255426a91508c4f0b0c1e74329858619a4336894f079e13548074149802e0522161c329058616d42d982ed0b6e2e6c31387b5118a2ab452a8849153e017c3358a9722ca0d4c50f80c71f620cb467747b58c4e0b0c2db85b517360ca42d987b5106e21343f688450342147c334866b1096210c1559165102220ac122832d053a2c723dac627058616dc2da8b9b065243dc32b82ed07761ed43dc851f0fea06843fb805f10020cb43ff82ab102a19ac4078977018e02b414e82af19d5203e02f9165100626643788245101d205602f89a3048a200c378880f84ca201e14d864290071cb43bc88a307c11ffe5108d851c151fde3fa81a10a3e16d42db8a5914ae19ac52782ab22ca26140638a0f048a02b414e82670de21d9c3bc8c4f0a8216441c1865f1b6d1fd628f85b50b6616dc46488af227a231c8b28353114a0aac1968889018e0914056829d04ce36bc3fa86f08f7316d42d985b7154629444608aa10cd6017c54982ab22ca266c1a98a1d018e4074122829d19de33c4133837f17e21bc23dac62706520b0c2da85b30b6e196432b83bb0cd2296455188c900be147c0d087b5214e30a408589a3048a0a7c3dc82650b221bc42df872d21551ed60f387b48e3f10ac2e94627858616dc2da8b9b065216cc17683bb10f2247c49987ff126e24bc02f851f0cd624b48b2835312260cb41f18d510e52197c7f344b983ce2dd225bc42b0a2d0ca616185b50b660bb42db83bb17360ca425b886f10c6201c3fb81a10cd221b4335885b055645947d888190fd220c225bc5b50b6e195c25b80b30c4e1c7c0d084b91506)))) (q (q (q (ReplayFast.packedGroup 6 0x1e2a509c583157e184c6908a1313753c0629781cd0ae912e6788866909721fdc780894e9d570ab413c44b99e221fdc16a8a9b129e182c3dc8eab093e12e279ac33b08bd3c463fb8f59129a0b5477a85828fef19b43fb8f590b063c443de888f8cd610dc26d89cd12c62c1c4798245053a147c0d082650de21d9c447854297371d94377826d04ca02ac2ef8b9b08bd3c4616a8f111e270bbc5d04f118cd63c447ac87f705aa245c4b1810b159a3fb43a88b07086a147c5f589cc9e2319ac7ac858315c23c3e21c8b848fef1fdc780c2d51deb02fc13d84db036a069c779ceeb08b53afe0d381b5003d24b631581cf0a5a22e61b685748fef19b42c1cf59033644b47ac82d51a721fdc2c18af515e223744a6851f03423bcc30085ed0bfe096412989b90f723afc538892d212e047c26884c70ec20eec87b877710c616442df88b89de73d642c188dd0fee25340d08af10a3e2bd469c8ab1125a3afc50989b89d7f091430d85e30dea02c413545839eb2160c5354b9f80ba0f8a2c1cd390fee3d645cf85ed105618940d087b90b0644ba5cfcf590cd62e7c50989cc973f3d6455888cd0fee20ac5858d3895630b5408f891785e20b1a3fbcf591a720b54305862514d6147c5cf87b914e20cc47558adf077a245c08587f715613aae08f8db385e2426a5cfc24d1eb218943058d3905aa19ac6d98ae10f722e7c5424db786621fbc84b4db3849a0b5408f8f2f1e4536be3358a4a9a733d6470547f78ea21d4c3b287f6922f09344968af11e3a3cbc0f3827b0b2e02ac3be873f122d34962eb85408f17091414f86770f1614e43cb82650a7a18ea690c245053e412a3dcc5b50f7111b6310846c9a3f1bc43b3888f189d345678584509297252c37547ab8f5609aa640cf83212d11b6068846c897312e45794c6b885e223a618c245053a2312611c0b1093a3c42607cfa9189d11b623684ae96fb2df41ef4c099f76114225ccad314e612e454d4bff80d2421a5f9c245053a02c41334bf1885e21d25f5c2450c421dca5f1c10b02a92f663918768979300f45604ba789b62d025cfc49909712e6e1938542971f147c2c9470b83420854385826c970b047c16a88d7173d2d3e0d08fc88e971bb4352446d8e9611b2597d02b07a52c7681185909617091414e8f1295cb136c08f8f0095c706848b044b9877a0cc48408f530e82042c3bc84b91e39066e7ac819b049a3dba56fcad30cd2233255cc24508663c4253bc32b0a0d287e21685d4943300dc06449a58162141a4c7c4310f1525de2518a20814f029c06e496187760c9c1fe494b9ea212ba0ddc0bb037609ea4a0c03b02b1231605891308337066c26889608d4f10fc46d419b9056066c4668669058719b4569419b918a1a9c161819a8a0702c47bb419b92ee0b547058625225e10cc1de894b0cd616cc0cd89cd048a250419383490672287c4cc8f1d021629dc7a987530a062cba4a0c5b3114e250430f8b049297189489783bd12ee382c21982d515ea16cc0cd89b9048a186c4c7894120b60d2419c81a913490b0e336866912ee231435382d51c16189446f8a73086616cc16183bd033626ec1228615053e25041938a1915be1214319851b0a422afc755854d15de0754314894a928325042a5810b0a363d2c776419b833630a254fc5b320b529762d9855292970dbc2ba46a79056231454f86a70cda233452e84330cd619b43128a4b092a0cac4a58ab908992976336912e8d4f2a7c4628a1312ee1a9c4968ad114ba2bc256fc6770ee61bac394877d04ca0f8c107859694bb29c451b832b14a229724c7caed131e218a52ec5b3077a11343a0872d224d1a9e33486a715a5286616a90811ea61d043a2810b0e5a1bd450c83e304ce099402e80ab033e056432b854c8d4f10cc3348625137628e452e82450c2a0a7c24d90810b661cec3a286770dea148413286a715dd2ae63968740956329c44968ad11dda2bc253bca7716e62a141de8b068337066c1004a9f92ee382a54bc03503c129de2198c8094df06e42a94a5d94e60cac51c4a5589422a52528c499093a28da51eca9b0942288a51dc4a5153528a60af8f06943317fc294887a925b2b442198a98922f114454c448f891e246c4a684951269123e2478d210942244a247c917093624b2244c48f1de628642444a1f83362692162c9990589123e2478a29143d123e5438a99091e286a514c4850936289a50fca3709062af2244ca8b0912288250ec60f0c2a18444e34a13822e44aa49dc4a5092624ea507c6070b6640624f9c999058d26de24688ce934b0b544cc801f023621ea4cdc493094e289a4ccc25904b6007a4c7c5212169262e3098615134926263038fae92fb0d2c882497789b6258616a89538c0e19247d7494b950a292c1de90fa9283152c8ab855291b70dcc2ba48d782de3d1a462c6070b721ee23dec2ef185218b415487bc90fb0c8c2a547c1862a0f423a5c74b0ea105260a488d6855718c43124149829213341558439098642cc43e42ab8292133421c84c302161f0417686091282231449382ab11b642ec4a548db91b6216c335886e91b7236c89c866b11e2247c4e5494782ee04d246dca6f11b6247c4db494185da1892493c5b7171d0bb60a482ed124e0f3a499c4e51561249e26c83d306424392176c1490872133417690e50799247e02f88a285db) (ReplayFast.packedGroup 6 0x17fc0dd90a6a0c30e14830506b8c56073c06c82949fb70a4c0ea82989def17cc2fa80a8869f16cc1a78a6e96872d0c26e85b30c0e0b6c77b865d0baa152c1fa83e720d52d0e2d988a90c0e3f6c17081b30aa6153411385f70bfe17c4293803b21022d0a8abc62b039e236a8aac527067e152a7dec2db1f79000e0418002a26b154c2a6852706a93f6e2d988a91fb6439489a88a7067e420289ac5b30b9e44d42a591478a4a172289acfdb067e43942d988a9210143962d9835114dd41ae83590e4a01f17fc2f882929fb744d42d991071fb6229c7b64fe79fce19a48074fdba26e16cc2ea8fdb1e62451a8a8c56b0c0545362198450a28f44a4892c17d09ae44928a0c16d0a25441e2d9852517ea441a588c5b320b6148c0e7913903722c4289ec169098d44e63158574a26f16cc50f51358c0e16cc8118a1ea263171c1035129807e0322528c8c114a22b42893c16102a1334600f811b13e52b266688ac8a24b144c0b48150842707bc109512189e203324dbc9b711b925a681085929133261c4b48898a22f0f3c03e50238c920b54811511186c22b32887c6f50f4218ea2d3c5c70b4d3ffe7788ffea20f436484e502d8c0e16cc81650178b661532735ce6f1d0a08346a14e3782d205bc1634d378c8e405a691cd231cd634dc1078e3a9a47348c10582111a61348e691820d1c6d422e7258d5f04223a3a80bcab5202d0c264c3807d0612234a812c3cd0a4e2fd2353c5f30d4d3ffe2b98fff13e1047608e9024a02f10fc80b4f8183de0ad25e2c5b31f5925a67c08bc5041a25a2591c02b164509e6126827881ef422c07b80e3195143960ab815b21ca027c0b3803f00fa440618a801ea1f743ec6b990571931189e29285b30b52189c1e550fba1ea32a40798dcaa1eb037c0708cb09c4f389c66680f31b5943c6103821e861319141018308a1cb00740b386958d2a01f2190c3210795436e21480709bf338bc66d80e71bf142ce85988f2a1b314942d985a9031a42b286bc1ef042920be25c882f151d432608c84c2a18f18ac55a8602a17716cc8568204933712944cd50b5921a07bc4af50b3960e07bc50650ad83fe16a2853c54d0bfe149c294827b016a007a127c24f04a2007a55ac25515693f6e01d8fda9fb322ac46e8495118d2ad612b801e9437127c2528a1a8bb317642264a5189ce2ad24bbca5112ee2a62148cfd90521428e0b0816702a9426e53983bd15a5421e316844304ae180a840c4db1dd6007c05b845a947b421c8408a3ca0eb05bc27c816d20e9421e5258aaf092a2bd2840c49b092e28e2825c0a10146180a81ac5b1205b191432e498b8c1e262a4b5c247048a25aa812c44709852b263088ac8a047135c32e501b8b62191426b8f1aa01f406c24e900ea0372a342488a22a01f121c5164fe79fce12742438a2aa003127c25388a49fff18a42b84fe7951612445104cd599aa09927d8c6691f3b0a844824f8388f605b423a4f538336235e0be819b09ae235c2894f4b879a131a79dc8eb0342256a787c51f0b213bb60f18c5303bd3b9e3cc863a9a3f0ab41804c29855a0c1a607c36f08560eca5d9c51f0f152e7e1228b4e916b0cc445a4269816209a25c2c18109ae146246bc2d5022e235a509c4e10a25262e30c861b134d1a5e34b873488db10d423648b5865e28523fbc1a110c512e621984351515096626d845a833709640cd84b91eb2428a3a9c2a3054223f225cc66d0971160e2458a88897309647ac819b225909667ac862504b2160c26d87530972094c12186010fee19a446f89bb03420a7c4c54863981e099212cc58309b6147c3a984b904a6093412186011eb20b5446e894d1372068443a872b0ea21df457a861b10ee22d45388a1315a210d41de8abd0b22218c2df865f04b212c422f810b064e2e7c0ac4a13897218045c245838fee160c3a984b904a617b41218f590cd2382c46f89bb0f72068414f907b14e51fde25c824d1eb220aa3a9c7f70ea5223e0d09125189d1fde33687f684b7164481184b084b3096c12c85ff0bea02f400f856f86e215ba3fbc7f70b0612e4129824d1eb2223a3fbc51f0972094c12186011eb22e143fb8891119e23543dec6210f791fde7ac84b904860934129851f0b0618045c287f709b6068443a87510cd623345668ee710ee0ef489747f7920624f431089430f7b138c21a878d0e923cea25cc4b90ea73d6431244b994263c3c26d84b90fee3d6428f87530cd21ef421b8adf11be0a8c43b81a1173629cc3be83bd0b2e079c61489bb048a262e68f82648f7b1d4c334851f0fee284c787898b0f7a237a4c5cf59185244ac0f3810b157e2b7c43b843514e60ef45d98eec8f7b12e40d087530a3e1fdc5098f0f1eb2262c3348abf15be26ec21a8d208ea7147c5098f0f09b612e43fb8f5905aa237456881a10ea610dc57a887714e20ef47a58875048a1ef44dc4f4b8ea21df42cb859103ce197c87a8f1c8ea712e43fb8f5911ba06845098f0f15a2147c55e84350ea626e431088b48ea71fdc7ac8a131e1e2b4455e8435185244ac0f3810b15ea230443b84af14e21d4c1de90da916b09142f186f511693d1621d88da9e2318a430183c18a5a0f0238dc5b506821c6a509cf590c4a160c7ac8a131563127c7054a138a3e160c25c87f71eb22ac43348e0b15be237c21981a114261ef44dd878b8c2a)) (q (ReplayFast.packedGroup 6 0x181470540fb998e03ec6b780ab01ca03d407c8b130d62241a589c6530caa056c0af8b90920f060458948218cd2288a408c1810a2503ee6b7881101f60aa4615481190221814305849f016202bc40448118c12182c6b785ed0caa204405688f901ca03d45c88bcf02c205941638c3d126e0b9c483481181ca03d430488110bda19545c88bcf02ca05841638c3d109a0b9c410506f8a3a458a7ecc0b31065123e30586050c12123c3038fd903422a848378ae6a3771814305849d123535be6b786650caa415c33285e50bd6195423c919782d60c0a332c5e50bd6058c332518b82d202a28a0c4a51525434e2528a949bb70aa45e6484b909602c44044d7386de3e0a6b7c6050c12182c319893d01622a2a663c65308562ee45da425b84b60ef42ca85dd21a5096e1de825a998b091c65fc1ef057532e615682fe968f18241708b4699532dbc653c1690981328e17182b483f307e41654b0f802a2c3a650c1b30b761532471c4d911c5325621f832092b3010c64a490b90fe242c0f78958992b01140248ca693a7182432384cd0cb9273e32b865b044520c626d9196905b00bc03848298d2a0c5403e481f9f3e134c3f5c03f08b11b9e173824905691b0e21a8f788d8300f413880c3024e0b1a2d3c52b0b4d1af604f80a309851a3626d845e8d03171c2d24549850208cc0e34547811a105400743a38c523c048d1801e871f07bc4e783bd13a5086615481cf03bd04ce196853e825f33dc6b7812f1ae50186269806102e63252030c17309a6144c03082d920ad044636086e681fb03f408880eb01d23322088c0fd194a04046544061874604cc8dd84fb0d861a340b984d30a2646f4030817323761a041d18b1508aa00fc09984d30c1209cc0618019013e469c15481d506960d142a4880d105204443f590190cba0864263881f1ff20bdc4168ddb106101860b9808123761a041d18b1509a6115409984fb0c120df41c783131e2e1b0c0bc80610d7a151c344870d19411b0e36180ff01ce3782361ccbf1945151e13982710322151c3014061810205e435e868902e62c5401f830701fa0b5c16780c31a3e006482580610a8e3282088c173010246ec34083a3162a134c2898519007e04cc27d83e71dfe441425484bd115e32742d68bab02f2030c35e80931f1a04421c7c38f06fa05cc28c84fb0d8619641f9830722821a363468ca1994203fc8c5468d81021c3434686c102f11b0e0b98b15007e020480c8bab018600640bc86c30cea07fc11c8cb8871f0e3c0738cbf81d6331a65cccbf01fe039c6ee4ca1997203ac65040fd81fe03f40738de4997f330c65f838d1989377e00c80c2871f3784651838f1bbd450601f82730a92225a82bc16f06053256289805d02d21afa1d1c4d302e64502030c0290e1a0e8c03046bf85b6055a340d1bb02e6134c34080f50a2605b487d4681810246ec0998c9520ae008427d81790d021afa82bc17323a132567cf837d201a46ec82b8c9501fe36d282bd1bb02e6415c8e8d0e102da474282bc4d302e6144c1c7816d20ad474664c8c8b81d6322a8e7c17321c3134c2894239841a08a411c4d1f833207fa44bc3570036030a099c173112e19640998d1f09a605cc655c16f0a2504ce099803f025646ec870803f195537161d5900c912f134c0b981330a2600fc09791bb02d2225c5d58cab825e04ac061809d193b32ac07f80eb193932ae65580e71b8904ce0b991bb026604bc269851302d2323407f8d6ea39b16dc2da88ab00be28528e1c0132385472e12482b6a39319d43c751c78082007c19f91a68a8f151c8d351c599d2338c0c38ce68fff1ffc02f899301a2298a8e1c01b06ad1b4e6768cdd19be33943698ce6a383007400d825d063146fe1148240a377134c0b991baa37b05bc18251bb8d5a1462817c03101912dc606e801300a5161e18d837a86cb156c81786cf0e26161a007cb7106ca002c0078792a37316cc2e751b785b20bfa3d9c5b70f6546d632c85d4a3670f1c5b751b1813a03728d7c0b31f4946b61548290a3570224808804ea353091414f88c4a3433d6445dd1a111751a7e020869f0379469e02081bc85a30b4413d4d8589a636128d2c0ab19b1468e29683710ae9468633488bca33f18042fa8478a33b231c24c88dc917f129424f88bea337152c85683e7220d46662958570a32f3bac22c519585e60c1259dc2d71675464e1e484c0a28f2a7c2e791470a9946467ac8da0a2f70b3c7f082c89ec70a947b14b3b854a2cea880c51f0ece1de48bd85409d470104880455f8abe156c75140118e42004220bc043082d40c620a903085f30be432e518f87d601bc00b83caa31b1334848518b81ce37425c0c52b1701462608587c6a30f3d0c09a518585aa0b1a8c1c5a107993fb60868feca303136c79c517f868a414a8bec2470ced45ee5c7819f03ce087a8bcc5b70b9d45de0378226970316c45c051758b663fd61a28ff48b4f16ac2d34c2985ae30a238dc4d90e3545ce2d08fd0a24316ec8654d1d8106347262dc5af18b510062659120823b134408e435d8b760d7213cc2d104f10ffe200865707fd45c62698518a2df02b44d6427785ba06bc13b516d886a0434257516b8a9622a47eb5167816626b28b2c2dd0cb9457e7b48f431359456e2e485cca14f03dc6ce8cc901c237925a1c5b3168606ee16f81b70a9a) (ReplayFast.packedGroup 6 0x1dc67081c7075a33ec6778cf70ab6141467e82e9050233c403d8cf50202339402383650b0e118c1b386990e4a1d64399841f07aa3c9c25484f709de33e21b3c28119e20c6c0808ce5046608bc6768ce702ce05bc630436580f633d40808ce5008e36ec20f87330e4a08ac67441c7850233c40e3837485d3016402d8ce706c633ca140c28119ba05ac676807b19ea102c0e0428199ee01ec67a840b0202339423480eb19c200240ae816118fe337c676808b0b8501ee03d8ce8838f005c029407b99f6034c63f807719c20404672822b011a071c1be83af076233dc6788cef0aba0c2c007807b082a1b3c67c872102da0d9c2348cdc838f034c63f807719c202340808ce5045633ec0238c5319c6071c0c286ad00a6476c52e80170f960a0437286e11faa1c940e1807b0aaa3c0c678428199c202340808ce5045609020e3ccfb01a631fc0e38281153e33dc782838d19e10a0601a8cf7071a33c4806831320b1071e67d8cef073233da03dc07b020233942ae8415038e33e40b6816f19ba0a0c67641018202338403b815f188231fa11ac6570ba904060698c7f03b233ac0808cf68393338403b8c7e838333dc0698c7f00ee3384075810119ba33ac0b281d919be33946748057008e062604684230dc21e3a069ccf7188203fc0af8ce0812b15b41bd407782be337400481d919d603c467b400999ee0024672809519ce08bc0c4815f02c605840ae8cdd19f233b466f86d308ce0a0c069858d2015002e78f869a8013002467b803500a61ab41d68cf5001633c2004ccfb19ca33f42ad823519de33dc1cc81c103b633a467586390b121dbc7c78549038601dc0048cec8383338c8ed8364812b0584676815f0466058c0ae8cdd19f20a0c04a81c90d461c4433a8f7d0382338c0c68ce905d20ac40ff8209047507264458cf680ef02346708077038e070c0c28ce303b633ac140816119d9034e0e486a101a513f67c3804e88fb19a44604423845a1c9218cc31918650d8e2d085c88123022c027400b92ee102c02480910016058c0b08cf919da13f423e8ce8812325dc205809106c611a40af8cdc812325dc2058fb30e6e33a42e280910845171627e816319f10b061f391048013156c004816f19f2106411580470f262d1481b8f75030606243ad8ce30412339c2e2907d185a07fc2c682c110f525de1c38cf6896f2ea43e342bd857a0b840ff431f92ee032e2538a1a80ff15b403f837b0b0e0c7a03fcc37019605bc0b0863d096e01fa61bc56d18060dd418fc31f1652172203fc0cb05e601fa1b5c49f2281065e2db91ba80ff15b461b81970032005484680cb02ce05bc0b085c90b1a16ac594836b075e3c142138f27192a24840668de90cb601bc10f8c290f2201fc45f91c51963382c41580b31b410dae2b68fbe819715b46ed8c030b0e17242d5836b01962ccc6e78f27099a2eaa657ccaf1962388c0768dca995f32bc07781031b91032e2b68ddb0636300c2c385c90b56167471a80cb1cd200540e982a701b6092c5e64e698ada376c18d8c030b0e17242d5859d1c6a032c1278e69211a3c8a803c8f311be125c4644d6581de03e407f8d649cd30c6c12780db054a2f3271ac54d20a60d2484681d5200d373e2b6858718062ccc21b8f2712422fa426684f7068e1af46f480c29a0329ac3348c858cda237a641c2d321e51fb63f6820f041634123f6cd01041a373a065c56d1bb6161c60180cb09ee4322065cddb0ada161c2e485ab0b1a300c31e87ed0d9217543d183af1e0a3c9c64a8de9200a30dc84680150032032c0378de9043a320c8e288bf917e4672641c21d0fce40746418e3501f2417c6424c83843a1f9c07c8c829c6b38d4736853d1cd147168e28d8d19ce08446bb51c59af2320c674808923891fb66ed856d18061fb4864c7a31e4d401e06d8879956a2f323f6cddb0ada161c2e4843f174637a43f69005186e423400a806f04391fb62b68ddb0b0e10fc6f485c9174616ac2c68c0300e617541d79005186e423400a8019019601fe69187e71b2632646c18d9719ee01fc0c347e790f21fb405887e690f302b40578878a00b036c8034de989a243226edc56d1bb60dec18f8b29200936ae21a8b1c988b31146d54dbb9bd236ec1ed8cf49bd30f741eb8cf29bb715b46f4856d0b9216a42ff819703a6036c6ed51ef811a061a8f6c04106b547ae01b80caa3d300fc06546918d2210828ccc5c72331143e287842ca3cf211c0588804a3cb02c4057880aa3c72eac16d80c697eb0e5476844b597ea0d4a1f6c3ed096a00328f0c1a92139348630a8d20a3bf073c0f14c6f8862121422747f588661fd2097cc6f025d47760db8a9ea28f0d145a04b1d877a2c742564b8b8b6a2e2a6bcc20f041a35e21f0c3e1072a0f8a77dc5bd1df532de02f83e4996b16cc8a34c87996a320e65b8c830416321a65bc20d041e32da84fc5f5213d476e671853d19dd476626584c6a3af0b3c1644cbd8dfa1f1a65acc85196a084465e51d5803a006c12e51d38b72152a8e8c435077a2fac3be85909fd70b5c7f5422580de08928ddc2dd035e087a8b1c6691239331e663893483bb06fc0ee4d6f8ca21752663c331125107160c281c4987b19a45514c2b87ca3fcc2a24b138cd627322efc5df04c9241e334884c81f703ec05886050c16126424f91bb198e253207dc60901f6))) (q (q (ReplayFast.packedGroup 6 0x2abc24c8af4985f224414e888284fb0b740d7827c8fdf118c4cd848d146d0da626a842906d10a9e1538c2e8a7f0ab47de440386621fbc29f43fd933628ac2518abc86d3100c1b483fc981302cc218833118113ece3118cc0826715f428e81329f5f443c4d64f9b86862cd2674c1b314ba0d7484e8bf913ee33a27c8d1e5109a02b449b457786ea15da7c7c10d19df459c7a18cee9f0f06940d8801e800704c40014f7d9e6247a27b1c4371821284e0b98a129ec340ec7ae484b909602bc05689349e173c2c1354f3f8656108a79ec40109e23cf22fdc5f50bf618047cd4f359232131a307c6150c1e26a2799c66b15993c7e4c5862113993c165288ae08473020c11c46a78bfa1a9a20fc5bd083d14b6314852c9e07136479a48999f16226277ac62923453b762329030959318c45644eab8b6e43a25c9c4cd17253a5e0a187f6966b16b459a46818b561a0240fc437103d39b626984609cd316dc8784cd185aa334271ec5ab21591a9e22286a69c73039487a43098c920c22564c60f159128be2dd911a944b134488542ed8b1a0bb218ec313063a117a273ca251466139c5174e35859e27ca711c03d1ec1387e06180c7007e248270dc4d50a31383e01e801f018630ec0de833f1061381e11b8ffc9bcf16847964ddb89a614426ecc0bd016e0f02679c51d0af612146794cad9c0e385c07f8cac9b9f0c4c7c84dcd8b6e2d1a6e5c2e31ed533ce6798f329b93042c2634d6784923daa5f1c0ab17c534ee0e790e29a670dbc314843708e9204626b881099fb28a4608495f9fbe3d644af4cfb80e6002267cc5b71e352c4658888a6982718246094cf789aa42f267ac34b114d33ce70f874084eb09d40634cf18166114a677c0b3026933b62a08fa9192933ae314847a84bb029412e4ce9844e0874169820699cf06cc54f909d0b91339636b83d299c70b64670c6e905fd337e2928b4319bb0d0c8294cd5893e2a32657c4d908b1244648887ed1a0528a62888a290a253296068874a992b091c1354c91886e2eb422c803f06ae0c4c7c1408f8b5a023a63fc2e7113d1e36124878c8bbf06843b186ed0bbe150262dc3650bfa46ca620c3270156223a61bc48121f130ce2998b2896fb0cc45be4c2d8da61722602c5ff04ae09545cccfd720a514d631185351e7e00540614b818a3a18742f14b7d848e33525a2c439078e32a254dc52506ca16e40478c5b0072086c0364a878af6411a48ccca70251244e6868de6922301743f68dcd0422376205dc91912220cc448940b5817602d41e04a6f84e630ea498d1e7015e02b44984a1b8166419a119c2310466386a4bbc157006e0552460c03d00720562220c0a30881222e2c98edd056921ee16c85b713a51fde01b806e8e9702b414e81070e963e923e5c66d14e51e6e223844503591e4e305824f0d2a180a3c2c16f08f11dbe5288af48eb713cc6f4475986460f42399c5b51ddd1c862db81b1044d1c4621b843b22ad168e2d586810b4e3c9c2d146d38c8a3012367d16b11522e547eb8a6e8d47171c5c0453f866214fa350c34d210915be2e38b8a8a5b14b42b7469b9d2e39c41598e0e8d330dbc81c4693854a0bfa33dc5b70ba918e61b784768c47006c00b80c28b8742242e1849f094a2a1a306c49f21a50b461688d3b1a4e082c69945c58cb20bfa2e1d089157a422424c8a8a8a930b3c18040f9a14e03c42a48d6701f232922a4c0ef01ca324229dc5f30c020a4a29cc055045208347ba4505877a2df4361423d8dc208f207ec0fd195d13f612381a1198a07bc3e7813104d513be21b88e2884702cc81d8452883f191c26783d38c1645921ccc5f10be62e621bdc1ef0dcd0b7e33485ef0bca0b7c268837b05b63eba1bdc2df09a218a455f84930c5626ec311860d0bca17bc574837b153610c41c6894f048a0a7c1cc87990c760f4c29c90fe873318ac4dd838d129e0a7c1228ae905be13442f285ef0dda107a1bdc2df0c5218ac4dd86230c1a17942fa85ef0be60e641bd894e873313441cc868d064e0f4a20fc26505b6068432e85b711bd0f4e14f824505b619742d585b70c4a1fdc46f4399853e091455f84930156034413386eb0de61bdc33d8287020e0b8c0b982e8872f16042a242df95a60b7c4a7838d82f630a21bdc2db1de90b7e16f877d0c522afc31589bb0c4617942f78245053e0b6c4628a9b09b619742da85b30b5616dc5398ae90c4a066c46f8f1913f90b7e3148abf086a18ac4dd86ef0f360b7c4a78beb0c5626ec14f82450c522afc30684930c7609940cf853b153e2ba216fc73f0bea0b7c1bd8ef515350dee3148abf0bea31bc0558eaa86cf16c40fe85a886cb0f1c59b40f78b7606cc82d40f181ee03c4081878485d30b6c18142d185a239b41078e3c85a308441068e388503059c89341c987d642c20e3c2d71ec507161f5807283830fbc6344101849a0b42069c18b063102460138397012100960e2802509f9023e29285508117167403dc3d3079a133c2614077840e40cc10040478ace4542004c0d318fe00241be807b19ea014c01a8cef072a33ea004ccf700f633d4004840d19f205b466e816301d63382004c00919c20704676816b19ba03ac67b400980f633d403b804702023394004815d02c231fc66f8ced00ae08cc34940778116023c0e440478aaa0a04678807b19ea040467280d318fe) (ReplayFast.packedGroup 6 0x10c45c086671e32290c2df8579148d0f4e2588a310996191c12482e70c160b5c5d5873307a61b4c8e688b5142a22ac52381ef0a3e1b9c44587030b7e1cb43f883e48963092430d810d08663f7438087050ee61d5428e851f09622dca236c00f149611b441b4671a1822c92258ca431d9a291a236c2db001e26044ea8a4b05ce28fc26b81811f7a0a6c29f891b096228c423686090da6291c8e2867111562b8c0f78f5e8d671bf459246718c121b4c2db8b4702ce3e2c4bb805302de01ac28dc3cf0f0d12c652589d51f7a14fc48d829b0302135c16d898105ce12c445784eb82161afc4bb90db0a3112c632390630bd61d6a236c00f144227547de853f12360a6c0c08a3108da0b9470d910a88db003c29f838f8162246a172c4331a2a26b2007d141001d0a265d281611851003e334800e850f16d43384107886e134c67e400fa376289c4eb82871fde18244eb8249106a134c007810705c6124c51684371f3e479c7b18f3d015628a451984e1105233bc35b86b30dde3d4437e90b709620aec48e82d707a61b4c39988ad071e2922083c83513ae124c7a48a2c801f20d44eb8cb905c6003c7cf91e71ec602ac67786b70dde42dc144400f99720b8c4eb82e5106a2904516800f146621ec5f48921015646c401f846d01a21a94083817300c2386c03a8d0e801f20d400789d688db1bb47d38289974a2472007c0d104921854086843508da13ac28d86f90e921e64144846f0c7615740078ba502ea1d2c48e451b84921bfc3a7878d057612cc28d851f03ce0eec5948a48997320d44eb8cb91e933e7c8f38f630156472c38286b919df04d403081389973275c41a8a2d04923dac06886f90dda1bfc7d391cb123a042c0868a33231a0ab40b68de4850f3fbc5118a41093e20d4511828705c602bc5d2891d235e3b1421186f314660cc43a18a1719723d245164cb9a3ce33bc0b984f119ed2e9616b8cb8850f288c12488350c2a43e437c8799050e18ec067857b148a359c5d28a2d146618a48f4c4f1201943e637686ff0e7a46bc8e5891d021a479c30582d7146628b432390f90e66285a8f3c10b021a10045194e1b8852386a513ca27228319a41508982944f289c58ac6691fdd289e51391bb0cd2275c52091c505c6092416d84d70c121b4c52481810a7e247463e8a2d1f3e3d8c05588110a320c9c356816d111e2c546e688ac98fb09240688f6b18fa1be40559140944f46ec3348a26a3c7079c3d94a2793ae288c5138cbd85c64712513c249093e14fc48e91a91d8a02c45168a3304ce1004375810b1979139627384e509da289a8edc2e100d613740ab4feb833e2dd47f583bb1e6947160c082e8a37719a44c145a58cd229022bcc5790b493ece7d983cca34b017c8d1c10d114545461238ea783de3a9a85fc19904093c6613286f10ef245448bc4bf183de147c78c83bd0efa2fc485f519d8a3e1c0438187650db61de42a187cf07b6165a6e4c3bb1b91460619386d4a1eb02b47d74fe3848a2a1a7aac60923013a9e1de8435021a3d542594e999b9a182426d8e989d3710bc8d24e9985aa43d2652c177091a32924a5c10d1295350628d85929a7f188c1e64ae5848e2d3a1eccae51a7e0f641eb8d3c9a7f3a641ee8d3e95cb350475383db1d3505667f18158915f27548c48bd4854f22bc57240bf817e0a9a48ac91b092624528c9c1cf1dea431a873d0e70e0146268c4891a8e2317f43885189834222aa8b5c4d705aa418c3698f52888b131422283cca2cb1d0c637457993e215e2604ca151456290c419861d0a3a30228a8c5bf1e1d205640a8ee6a2831bfc8c48154a24f02cc14f8f6092f719b44bd4ecd87761a02762c0b1053a3d825d2c10d0fea2e948e5427d855a06bc13e8fcd03c90ade17182b69c233b3476284ab1c21446e0b78ba28f1307f43c48366a23301d47e5803708bd443e03a8fcb0072023a885ca21116a28fa882cd0d2326007a299c5330c053f667ec8a208fdf133c3d243fd8fde0ff274bc65923c51e9e19d8cae82873a5c0a180c30f4e031a87fc5b5156543d6369819aa1e7127c0578402a1e3017c10b50e388562fe2869c4df0cb92f5e2668bd6a19312a41e550bd82aa318c0a850b1a232099a856c2e100d6429e2de822687a716dc1e95089868a2cd24a0c4d317691b7e01f894089fb1d843b586fd0dbe1bd427e50859a3e16a283ec66913f93d3e124824711f53b8626d84609dab02bc637492f8c12412c22a8e22924714a40c5854c865319a419440bb817624bc19589229d970bcc1804df58caa0c1a6f7cf4f0b9d371e33487fa9a0b017c00448dd91ba19a446f4bf5806a014a1c1c38317e90dfe7658ed506fe3b82678ccf101663c2a25dc05500b6345a190c4bb0641183e309860e99ff16dc36440818102371c0418cfe810302340408d049bd737d46f584111bdd37d620a840f1be937c632386031a1b111c222801e922734344898d0b07ba37c282fc4ed0a092ee65dc8518a0b342648f48550a08f05dc4124a119422294c1978a74a02302248088b6c8dd3196c37487269007200c574503b89ca138c516503787ae16427b2cf650c752ace3048ab2a06305b414c4b9382922e4a1adc03506b5403621f84789d6f16ac2e7455f9d6e157c72f500b8012364c1068d969ffb3ff4243849f134d3ff64ca8493134135e66bc80089fbf)) (q (ReplayFast.packedGroup 6 0x126c1d080b5153e067c4538327168616cc06981b717f2106c16088b1050e3cc45d888c311ce19a431a85e1089a1d043a2872d0dea4584495880b196e2212473c669135224144b9881d11c7091c0da48c389963cd2458c0b5114e2a7c0db849b064e2d0c3ad48af953e229c02085b3143e1e2e2d988a9067a34340918b6e874302d42918629153e229c02085b30c0e1e2c32482cf203222a411a83a107e23bd428781d5060d1e2e05a8a9f114e0c9c5a180d3036e2fe44fb87490eb718c4334866d0c6a20ac6ad842313f91d263148a9f114e0104303828706aa3bd48e081d7113220a213ec6690cda26ea080d1670166459437940b58c661d2405a81010cd209f43ad4749820202d40698581001e19a43a48a2d1492260c13b843117662472080c289020202d4334875b81a62b143a487732352270a080c58101a6003c08082f1174904062c086690e9222bc48e40b58eb6182c05a82d9035e16dc0cb82270d6207840e68f931f2e093408080370882011c2e7475b81a619a43a487730546127c05888b1093e034c2c0800f1492260c28f866d0f161d6c2198a33024a100205ac0d3118619a43a4849f11c6270c15080b511ce2bf450181ef055a080c73748e381a6160405a800e9187034c33487490ee618cc15180b1115e22c64e18a41048a19b41338ae90de61d0c8268287065629ea457c0b10c66160452488ad034219b46db8a39050e285a452d10903c1213e452857f118520de01c803d02b51f0629190390626236a2fbc34b23a50f4e1a28c1107a610ec21e85a286330a8c058849f20cd0c5e26b8f3884a718b430386450a4a16b484e8b35092e328445485a31d460c6418b82532109168e0dc81a9003d153e051912887a7153c2a985fd07a50bde17b865c8a5b004c1a8852d22aa181c2a585fd0bee17c441b40d381a609d61798e1a834f226403e40d3834e16cc06988a90d9e004c13a83451dd6168c05b868c8b4709d406981a70b661b3c00988a91dd60d143e08f090b451f0613a80d3034e30141a2917f0be229741798fda892f181c3228525210d121624b848514b509d60d380d30b661b3c60282a9196a0bcc17f830505b609d40af815d0a7602a238ec6310cd219b4705882b15be0b944fe45a38b4611722f0c433086224e42f08433086233c442740d3834e034c89b466f893629522d1c09d018600f4296c5530a9a0d445ca40d3834e16cc06983690b6622a415491b919c62fe42e48525232a466c0ae912a86d30d2c60688e2867b007c5ca8299867a414a0e8c5270aed034e0d38631114e2a7c02085230c5615542d9827f01a60a641b4915511b62ad40e881d7129624b400f85a309f21f0441489d9012627ac1b9828d13a21c74458436996220a664538523067a455a069c8a7153e010429185b30c0e034c14c9155086e431c179882885330d545d88ef5115e14b2069c8a7153e0d2c18f80d318a62782069c8a7153e010419e8ab50c0e148c69b862b210e034c83a8298822719bc2da811306d13c4e324916a9513124c24f8a889e23160485041138b7e407a04bc09702253c2e19b90809d9b132c32e4ecb859e3c4a0d3c2f3034d32e665c8ebf8cd233520d3c1a71c370aa40bf8304834f069c6ecc3290af634563348cfd8cda2bba675ccb90b4933565208acf8afe2be2401c803159d32e62bd858118f719a45224c0982be0a3a5d5c17b05b6134408c8ffa970310dc7838b4096531fac0614a9782de376a549c17b05d128a621c84cd1e6a027c263429981b60bcc2da862b233e11dc14c856d0b9d1f9e0d087e6944f219c473805f14f527560bf851692ef132c5dc494b8c12191c21c8602925b182477590c68b07160c54946c78cb2173a060c7eb0d8d02e606080b8916b136c2fe8dd908b519be2da866e915f15b406d8cea8fd71fac22d48898cae173a422c81f06ae3d8a41bce2308bd1fc60208a968f6b129c51647a9892633523c6c4d702fa2ed2333c42b1bb6058c4a041a78552338c10c91df18a600cc15481cf0c5624b40d3866703791dce48e858112ad1d6e574858114711d26511858115451ade24984a5157d09e621c82788ccf09541484129813e04a22bcc94b135902e605c801e8a930bbc2a44571899613cc289446d8bfa15c2227c2db03020aa476542798c12191c422896e84970bbc15487b4838f19a443341a78496071c0d3809d052906d621880b31e16113a0d3cebf167503163148c90816b0ab413c824d1e46069c0da82770c161924220846d1e2202d429580b9018911b6220888887a7195c22c40c5849a0b3c79182ad036a3cbc13c809f01890b1617882c484ef0934156827685af003c525898108da20dc41989d50492292c173861b147e0f4c2698579146221ec79e88ab1456034416b891b053a31ec57142d793aa0f4c4198579146221ec45584390c8e134c30482d717561b4c8e68a4703de1b9c38186db0ef23fac10a457984920b9c0868fdd0e0a1ae42588a2b09da10d47ab44b19f3e3d8c0558cee87a720cc12482e7144212c451883d312363f642bc88ab231209ac37586fd1fba2c9408581e703de10045238c5b0b4e30222bcc3d312360a742588a3109960b6432385b70cba17a42f285eb07a6246c12482e70c3646bc37586f50f521bdc37e82851fba2c940df810b03ce100426184c70f6628ac27083bb033e) (q (ReplayFast.packedGroup 6 0xa7c8d786f30e8631bc0078633048a0a7c3348507064e14f41948c0f1589031605a80c501a618cc05986691386272c6db8992818b034c33488930342270a05ac7a3001d026e33488c880eb18a434c400f801e06dc03a809b001e031405a878b0b6606ea062c0d305ba16dc0cb81af1dd21d3c11340b5816a003c06284d30f1616cc8aa852d049e3dba05ac00f016a06de0db90170bfe3dba05ac0b50afe1604007809b153a21844708a7506a60cac02f8635055a01cc69e40b5850e16d400780b5069e22a419e82511edd04062788106801f003c0809162801f003c5a1833280eb026c675400f80ea19cc03a8101061e003a03ac1010cd20da403a88ac86d319a4080883480eb0ccc1b480750ee6003c08088050cd2017c2f0874b1466468c4eb45e18bc2042c45148058cd2040450b477382022c5203ac10106d2003c19985b322aa1824069897f110e20344ba90e51152017c03a801f0ee6134c0568009013e17844bc83d1077a345c5a4810d0cba0b3c4b2477381a604044bd4369866616cc1b4800e86670ccc2bd87728667026c63d8101801e026c2c0857f020225445a185810afe2544339857f100a16044a890e5102e01d4319857f10fe249402f858112a216cc45483330e96242c1028d30866715fc19948178afe0a1c19947cd8b720da2080c1010f9a19cc3c547cd81361e2c06287cd0afe205c3348b02902f026c40b866910d5205e143809b053e19a44768a7f00be3e9c3a58cb50de2281c0cf86db21ad1f362bf80d30cd2271a3c5c09b0b023afa339c5b719d119be0598506801f003c2db809b1ed902d604d80b4801f026c007866f0ce631ec2bd874b0ee7026c75f4673962a19be319857f0b02003c04d866f12a21d2c2bf8d148cdf15fc2c0800f0136031433784d70c920b544c4866915f119be33780c50afe1604007809b0e962a72337c0c50afe1604007809b01a619bc14f82450ce61d2e2d986070c920b3c5fc8f0d05e20c0a339c57f0b0221840598507050e0cac508466f902e22344de80b30c0e16cc80c84d5018e263427fc0731a0903162bf809b1a29003e06280d3001e026c1f0c5c92371031631980c50afe026c334895c818b0314080c09b0cd22d0c2c08cd4818b026c06283e10afe1604080884f13ca211c55281ef04060a1c529807309fd04063348245053e0a1c33785b3204a19cc435829f08460404893832b14ca2d4452f46739046276c0598a768cdf21844ff8f3f14e90f862bf80d312da267440b824701660a1c4c6832b0c6a141a062cb15013615fc337809b018a2d0c05a40c58afe026c06283338cda2522062c09b016a15fc06980c5053e46e42df866d152a2bac4fc88d910b207bc21180b3216e0c9c37890530ef23502062c66d136902d63368f108137026c07b809b018a02d4187c0d30b6e003c169864918262c520f6c4c70156042c09c409b8136477431981ec842f28a45f441ed81361d2c3c541eb87c22ca45f441759f3e188c422409b81a603140078f5301a60314007809b049a0b3c6148f2302ba3cba04dc0c50f1602d4069800f10ee208430484d3203219a431a813f148220d445687cd0ee6292450b824515c6068428f805f10c61bc43798d21114602b4199830f0db61ae404d870b0276085c0f581ed02ea090433a86729043034c8dd478b818a2c52287c5bd156513fe02f8d30818b031407b80c50a1e160405a84d30b6e182443d867b1e3613fc03e816f1f16059c35887870cd22b5a287c50f01ee03123a7c6b103c10f8609385e0818b0f8406291dd0c661d2e54f80b50c1216cc26990191202229c5a185230bee3f2c0cf80d30e92173c2df897d0e9e2fe420d878b0cd218d43a5886f1082202c3fd882710aa45840f78fc10de11d2e3a5895f128a243c4958885077a1ffe0f7805f1a5d1d2e19391610de21bac39686fd10420f9403087ff0e9520868d08a8314d2277c0868cc48f17148c2fb80d30cd226a448289b112e6264c40e889322a2272a3a7c4d30872329c2f0474989ea041a1f0c0c5016a229c1a885b322aa2a7c3a4853f018a2a7c0db80b50a4617dc4538631168619a44be83e10cda2b7c6ad882b14e6237c8d289fc8e930b3c4cc8f2d10ad14fe069827c87c310e4266913d09810dc642283711f0503162c083e1018a14fc19440c587c20b6c05a84db0c6a19a42c080d30a1e06043b989c315fa091414391c514f60b8c0628ac51ed631f437c8a030dda1d3c13380ab02aa41140858efd15ad0f8614486350cd2160405a80d30a1e1dcc43389c315fa0a1c53d8a271f4e228c378810b0e5a178456b83bd07c1178626984391f66131a287c58106510e860638008816b0e844108633074202d454f81b7114e067c1938b430cd218d441a8a1b12390e8605a80f7016a2a7c45380410c622d0c2d9860707420b3c80c81b7046a0fc428783551efa0c1c18186ad03aa05ac77a8fe721f50e8605a88a701a62a7c1d08bf90582106c0db8327168617843a4878b050e22bc3348937151a2ab442688c913d22a4452c82451d4d22be4cb89851346267c82f89948f1718c47054749953e16cc45488a700822d0c686878b1e62230c45745e1816a229c5fc8631168627dc06987491c150e8605a80f7093602d454f88a7168616cc30383a1059e40640db823507e2143c7be83070606076c0b590fa8743) (ReplayFast.packedGroup 6 0x2cda496c32b065e29e2492c32d065e295a487c07b0991145626985148f4b19143d245a78c8e3b32295c5a70a561a042e38ffe9217191455943c9803613341e48f3492133fa456b490782fe0c0a482c62f2095239e0b1830291c3302418248d9a25e19a43e548b98cd62bb23b7ca510ede3c142718acc916317d43008fa2915f19a435b48359e4a3e0a1c2d061070a332c41a40039d22385c7408ebd1b86000c6b0488d85e2081a443cdbb188a36a243fd001093a231a430c4590cae154242bc9cd0cd626e22d2c5a5147d21563348a26880b16bc20244a38cae287a1fec3fd1336128a202c4d90809156e2698f1a8207040c72d80ef1ba5040e08180ed1ba915662ac855b0aba3a922acce570ab23982427ceaf1d3a0f746a2484d807e0d62422c12f1b41210658a883887d30fa41e644e786e64182272c4e509ce40ec51c4835870a333a411cac315aa13b457f44a38946124455e482181a226e240bc1ef118d204e0b5830088071474201480d89262b12402c7630ef640244b08f0e842b067c10a48038bba11423fbd15f142615e23f7c4cd228d1e2e323903e8917293c2458a4c8f1331ac33b477382d205523adc4391e95176e13285db0c751c8605e80b717290dc6314843706e11c766e18cdb01e638ba0eec04b03b9074629181d08d83191c3f746998c263c7a31ac4cb1e79022e2fe808a8bff193c74b45fb865244b22a7c4550a9d151e14e8fa68a7f0b4c3c442998a4e0a6225dc057097514e621d8f028a5b16cc8cd40078092001a11ec0850479141e041853888ff00d4840444585520c12191c4cf1689022e191808a874718541228f670c750dbe2db8c1286db1fdc1134325879a28a216ec6690f510ab6318899b19b23f9a141c2e71acd09de0d981e4849f13d4408423b849232fa0d7c6291ae5065e4908c0b042e0cdc1e6417196ae3132090c09f1c3d002e6cb8da51ad6362c6c9823b0506002a08cc5f31e023baa04dc5c90ba501de3248e9880df0d1452e400f8136141c00787a3013619ec04d81190b6e003c037807705b245e4671812109b622d47aa8a930bde428c05b85e70b06075445c8f8682430b642db852d034a44c203bc2dd02e101be007809b023216dc32482d31eaa14b413b82f1034a3f840908077044e1804037803b0fee1172090c1b11dd60b4c0908f8707820db419b8325079e1b045eb4119801e1e8c12781190136034c0d781971dd20ab40ef424f8136093c33d430f86de0e8a13dc9331005093e08c809b0a7e0b84007827702e316dc0d78227032e182c2c18f930bf60ebc2b9827b02e2339208cc09b0a7e0b8400780d3023216dc07b81b3219628bc774867b0762078208cc09b0b6e175404d800f19fe376404d853f02f643b40b7824f09a20462127c00f013633fc318882b013614fc0bd90ed02de05ac00782f119c618c467f830f0aaa0a6c2f082e101a6093c2a381d5088a18a41b783a3088611fa222c6310cda09f47058adf1d8a11122a3c5b706fa1ecc2c18f93075e38cc71d8e191c8a392c1158546849f026c007853f0b6e05ec87682f119fe0b840cf8e690b060ebc1278f008bc30b8403387208b232d5c0f0453f801e14fc04d458f824a131a2c1cf9503c114fe67f85b705b2338c3d182ad0a5a0694103864905e243b47f081632066052430085ed0992434a0d2c015034a45da296c2d90b6e447a090c2d30036004c09089f28a0f17248bc44459212278c4f6896b11890ed68a98582871b10cc7bc43698c1a15ec1b5433d893e2a8a04dc09b067a003c1a7c42b22b6195c5dc433d81360f8404d8dd8822b079484681e2816b059487b84768137003c04d878d01360e34069800f022a026c1999175016a19a4307819b09b618c4336882b0652189453989fd11be3d3c0d08bf117562b7a199c62906de0c6621b8f82858b16cc3038f38823304642228de8822b026c08a878d001d0456007809b033602d416d8ce1055a0b1416d8ce1055a0a6c2d988a70d9e0c9c634811502f62eac0a880ab0e390c3e2e1836f05b605ec18182df82de05ac23b42c58c6219a4336882b1c160ca453988df03420cc418c424f8cda0b7a04dc289013507b62158a96838f124c4f640c58bba150a04dc09b153e003c453833906920c9c8ba85b30d923cb406286310c661d6c70540c5859e0b1204dc0c50136003c318866710550316062809b001e199c6ad41b78cda204a062c1b7048a0a7c04d80b5001e18c433386690cda0ca43128a7311be147c02f81a115c6348443186f10de610bc19386db0e5a1de435c87cf018a16441dd909b099a07b45eb41b7801e026c333853e818b16fc2c790aa8137031489980c5120e031461e80c5016a003c318809b036e0a7c8b086f10ef219a470588c9155a2964215805f0a3e174c69085bf085e16441dd83bd11462a4408591d8836f034c33489a28137068404d40c5818a22cc06291430c6606dc05a80c512be19a449591e51b6d06de00780b5018a067c3188669110a24ac415805f0856174c06391e500123f2c7db83b50ada0782062c0c5016a093c06981b7038e091414f8669108241ec437424f818a071c0d08dc6836f19a440e40c5818a06dc059829f235e1bcc3a1866d016a003c3198c6f053e19a48338f5d049e0cc41948ad704a310ac4bb424f94c629a453984f1037710ac4ea41b78166)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c43348a270f9507763188289105602ee0f5859501a62cec65a8219080602ec19e81dd0c6d0cf6269860908561c7c8da8c2c83bb0a6c151863103ba129c48a41dd959219a448e892b127e29d44ae832d06c21d843b4851d0eda1c8c2b181dd075102ee0f58b3b0b2a100c10c8cb50c62031c3d883531fce0cf480e8dad054602ea3d8c1eb04321f9a19ec2a30cd20cf2201c595053607ac59d8cb504321ec420186378546450a201c0d3054618dc3348f91126e24ac201895c8b2b07ac7658b3b04320aa40698cb50b2a1ec456487f5228619a4433880d21ea280a3fac1eb16760aa42ca87b104321d3c3f38ac901a619a43da877b1dcd1f9e2158fbf0e3d1ec6269862d103e2eb421b8cd70c4611e40b788788b2b07ac15480d3167632d40638595203a367a2cac1eb16761d3c15480d30b2a031c72087e71b3d1d3e15486b585e646da2cac1eb01a62cec334893712561fd4405417185b243a40b8821e8b07007400d80170f610dc614d8ce283d707ac1448250867b24fc495895d126e288c67942518cd227920f5ccb50d6a09440f585b705b23aac67f91790d62171c48382f10b0507ae128874f0b8e07ac19e842b0d9246d432b890702c22ed219eccb50b7e0a24534833d06e201cc307863b0f321bb4334859514bd1d3e1288289196a1c7c2e785ab00e629a453288ed05a20cf41b8860f05e228a219ec6690679094612887b31d5633fc774874e9113116c3f5889708b107ae65a81eb0d6b003c2d586c90b9e171c65c42ad8c620e042c08ace83d70a24265864703d616dc67f887b1e36031c2f585e518e2132c15691e909e2059406641eb84a20a2465a896f0b8e07aa19eccb5018e3e4419e83531b0e36c435a81a1111125be1448cb50b9e16ac0f5c07303d6031c3348f91067a361c6cc800904221ad21e4c43907911d6e266875a8d33118c34c45ff8cb617fa3d3c43b0f4d251621b8784917b0a244b746b7834246720a1c037028511fe19b847e84a30a2465a8631145e094435b8289196a29a42158fbe8ef71d8c45e425184a232d431885fb04a2287431d87990dda0a24318866914c61dea128ca1d0c761e6437686b70b7e0a2465a8251148a10ac039815314da19a42cac5950ef7224c3fd8547110916563bd85df05a224ac4a2895f03ce1652522c28914da287431d87990ec629da128c251143a18ec3cc86ed051232d45228a1d0c761e643b1828914ef19a445eca750bbe22f253ac92b12ba04cc48e46b7851232d431886b7145f17ec31886690cda20ac13e88df145e2bba476c2f1040522f647688bd115929b650e863b0f321bb4522c66914bd1ade38f86b7051232d453482f100e63adc52248bd826622f2534c9e302ea2902522ca1d051228a410182d09113288c49546b7851232d4318807314ca1b1c181815f02c605742e785d3111216ac7a382030cd2291416886b71702401a532c17f1bdd298e2ef882a94bf219c4ab85471385296e0ae918c94b319a449541eb918610e426681ea94ab19a47c84a538b863aca528c49b13fd28be0d08fe2902b097c19885450ed61bd440a48c389a610e40cb89ed118628ba513ce0b0fea356a49cc6091271266e252899a927319142d8855a902b3e4413645d98662176440a473d9f52415235ac893117a232424f8938867b270c5518867144e0cf430a863b0f321cf435a8ed51589288e198832d1445293e1988544949b47548154a45943a18c431d87990dda19a4336827d105617ec57188de948319a43dac4930f6916a629285ad001a16a2390c5fd0e421a3251cc65b06050c9615491b6842f085c5f48921062a0c92519c18109ae0b6c7fd4a2f93da2f5a514c63b0f321bb433487fb114245bc442455383ca44d401a855294370bf432e4a1782f64652509c2db0f15284614d8fbc86930d2419c8cd093ff02cc4fcd003219e18ea2f1c4330bc527ce8de851293db188c19249e9929e0a7c4dd49e585463e724f1c66913c3129c24f8a228feb43cc24f85d710291ad605786b50e7a04e43fa810b08022b5a4efc4cb098524ce2d589328a67191429949b795862b5457d86c314f1232e46589b693b729e456a83bd15f5275e1de880084b7043412d49d187762cb20e3c4a5038d267e4cf8a70937b19b453649b5a1fa2a82310c621134e18744e246218c3e188456349b1919e017c53048cb894a124c46549a9972a2e624cfc48114c1267659a800e9337124c55d439f95320cc45384159873e05624cbd111149526565fa81e0931b059c8ac48c39982470c4614925924a442a4c2c3cb1c79260e02f8c2a8ac3158457d497f8afa2bb24bec543189e1474580497b802a074a4bccaa109322b9a220c01f0882027423c49759a3632240738d0e845f08c41178e6292db35e46bb49658c56073c8cc496180a622524a8c16f1799252e0e5829092930434259439f80760e7a49cc6151029242e2d7890a925b291c50a83bd1461093612681fd1905244648880e1190d0e0e6018375003a0e0a40bc1230151158650081ef11c9150668684c2873f01c40ac439388662aaa1c4c51d0ac2307c2a043879556205c4f343838a6238f2102c5a104090e065228a4b0af629021bfc37f073e0e0476483871d850dfe1bf83831d8e0e24760438187260e047694925924a24b455049338b8e4512413c82713be017c45041ff83fe) (ReplayFast.packedGroup 6 0x2c1237fc97f146d18ce2da85d48917122c306c29b0af5095612a81bc89170a2431882a310551216242848a8b0300f40de457b82fe46522b1c30502be34ea12ac2551295127e7858830880f1bb437f856280d313740348406887b06f40c68ab681970a2406542e989a204748824251893e28ea065c2510196003c2c086310a6e18ca128c0cb001e15ec12891790b8e3452128c2510196003c322857b02e216ac1d18f550c1a19142d58f5507462a4c5d582f10cd2281c3918aa9138e3b1456d425182e2165406585810f462c52065c0cb04a20a6c7de817084a3032c0e3c66d054610f2065c17104a2032c0bd86c08197032c0b8825105b6071c2da90ff1df22e5c36a834100a626ac17d8828838f05c4128859502e2032c12881c716660b6c174896121fd0ba605e8bfe838f071c1748170838f032c1288877019605c4304825109ba0b6c3d2817105b6094406587b10156183c0e3863b0f321d8c3cf85b520123be48c047b189ba428a299ceeb0a65071e31881c71336232c572893a8f3f257c2ef8faf11391b0603584dd0d7e059c87640cb8d8205c406582508ef717bc86240cb8b6a137416d87a3019631cc638865c8d8305c4128859583020aac67b4563935a2f8c3e342ab82de4712128c2510c1205c416d84db0da60aac43d8dcd079e01f485180b70cf6179c44a42ab82e209442b180770c120b6c26d86d30555158e0b88251030225042b18dcd0bc22582128c59502e20b6c12885b70d8245e42df86690c6209f430a8b6122021e7c3bd46c184a205c48e281810b6e1b242f08053112a05ac8318b91179e039c598459582e218c41d18a1d0bb219a42ca827d0d821dee558863a8d8318c43cc86ed17e6382a2ecc181238a135c655425184a205c42b1819b055719a42ca8c850fea0aaa2b1c171238a059c519425184a211442ec425187462874334877b13c23b9a0b8c28904a205c20f4c2d90d8106de0fe917a82e305c40078581036e18c429b86690f460e8c1c04171851219a40db856302e21ec42de82d910ee06dc26c86090cda356c32e89d313fa1c3c0f48ad28ba337245ba4171836e1f9c0b841e9821a2eba0b8c5d10ac607a433481b70ff621dc4028245169e22843d188ad015a129c0b8480591262b944b945d1836e158c26c81e90cd234ac21485b50f46174448e85bf094e201477347fb8ff62e7c40e47f5969e19b44b541e98cd206dc3d885bd0ac613643fa886f10ee18243188a0b0c4a0b6478d85a703d11fd62b187b1036e0b6448545638f621fd433481b70fce18c42b187a31479202e0cf91e28d83133c1e386c10bd632a23fac7b1036e18c441587e782fe43b40b78cf68f631ec42ecc5d91ab11ec614381b68bb319a464281a10bb11db621489768a7f0f1c1b3853f0bfa446a0dbc537036d1a7e2e39178836f0a2434f81b70eda15ec00783a313791a7e34f876d8eda0a8c3d847cb89fa3dfa3d8c7cb0eda06dc05d819f0f6209143348fc915051f2e1d1876d05461db40db80bb033e1ec41228a870cd229fa3d8c66913251db652c81b7836e15ec3b6800f074634523b6c1b70d3f160400786310c670e8c2288669070106de33489e5036d10f615088fa872f00f456080c2836f19a40db80bb072e10f40cf85d98cda18c413e8245150e3f24252caef0746189221ec4a50879151658791a6894b02ec25282d919fe16dc62988951825129605d819f0bb215141d184a5048a45847e486f111e21d9c82a832d0cce2922252c9cb094a3dfa2a2c9c7048a45847e486f116061d9c22890950a89176661284a58ed61bd4056826c887b02ec0cf8815134609145438fc915520e8c55643978cd20e5c2ca43b98fd606f21cbc3b9072e199c48e43978176067c19683970ece1e7c69584a70c750ee605d819f087a33fc215915d0d3e213c0ed83b8887b2474511843d072e1da43b387430f3e176431d861511f111462d586c8887b247424d8936836f19a40db857b001e0e8c43541b7916619a425286691166114405d819f087a06dc12286331f9219b442d46338176067c459866908a210f40db8245150e19b41d18858887b02ec0cf881d048a099405d84d3033e1bc43b38545064e3044230843d007a030a228c451094b0a7c40e44518176067c228881d048a45847e486f110921d9c52744518176067c6ad881d048a2a1c8b086f10ece15141988a231266211a0f5c4ed1b550776198845082e318547d740bb817632d419481dd0c6607740f580bb0cd212943b687b310f6338c0b881e7055219b4539885f15a62bcc4dd83bd0a3e440c2a3476d817619a43e580bb03ba19a425286310cda368446f805f034201cc69344a5851212944a7417199c60aa42db83a302e107760ee857b0cd2003c05d85ab1f5a33f2391c28912ba0e8e2d58fac83bb1c8c0ee80bb0c623684671829b055202b41d1827c8e4719a405d81dd0c6219b46d088df03420a8c05685df04da1e64378863b0ece34922cac66d129d158e318866d1b42382c4f489fe88070a246ac41eb83d60aa406980bb0c623b2c2018ce303be01cc45f8ef105a1100e0ee82a303ba07ac06980bb051218c43348f9113f2382a0f5c289017632d40f5800f0b56173c2e3817100e618c42fd80c70af624c433480090f96321402f886a8753079c2c985bf22f107ae1448251017632d431885fb0176)) (q (ReplayFast.packedGroup 6 0x8d4040858b0ee21c4c7c6810f193a37f47008d131bfe3814208869c810312ec4ac8cad021e1abc15e8de31bae37ac0409076857b03ac0778cb2846b08d42c58df8846b1dc47c6810f193a380a102c2d503362cd40c68235069208142e942358336063415e823520590b5634b84d718ae192416a89890d1e05f441b469798ae066c34b86b4870b0dd41c246b58b56287a34bc2d509ba2d0c08b88c10d1d066e0cd89008d1f063414481bc87cb0cc484b819f0cf645e43d98eab083616fc0f3805d171e2e741f242cb823e1e2c2f682ca87af06841eb467983421b42204c6070b510f5e1448902861b0f5c34b830c87af10241eb86788c8309ec48440f5a1f635943068e3901ea327a306cd651916323a070cd93198603846ee45a98b723bba29dc15f02c214ea2b1c31d06ed0a4611e856305520a4411e8541996a314c0f14291847a150414845638552338c1b1454183ae32d2148c23d05520a4413b836385521502148c291047a0d8c5a180c686c708f413a86b4852308f4154829104ee0d8a222d15d1f8d0d8e87182a9092d0a4611e8641055201b41488fe71b3a0d8c3208b4310950a46154823d0522134c0e581e503723bca148c641055201b41fe8be9088908f613a8045808a08f414880c6888b01441b1c0d31d650a461548a16847b0aa432080450b8601b46ce8eb301a6285c425405189f21dbc75840458552011417988e0808b0aa40228363088a0a4417981cb00a2127c154830502be01440e58eeb088a188c0b1815d098646dc89582a9201e072c3d189850479111615486e88523014477981cb08b617cc148436385e60aa40f182a906c6111407c8a17018d111615491b705521c9c1b1853b03960ee40f243638552057c182404585e611140bf80448483006400981bc808b19041b182f305520ff403686b11a86158c74283050106057c12080451bc90d8e32083fd055201b466480430b523a1404482f3048301b4742827f1d2a0c14116816304820de475886e10cea3a7c3848c5f082a381c7548c651d6a0d8c73745a985e6158e154856280db0a240364583868a1c842a5457b94aa212a241c6230d1d01b61b8806c8527290c2418aa680db1834036425b928620244418929121a257c85a825a83ff19142d6831680db16a4149806d03fe0a6c2c18a34852719b414942998f8e16cc3f98298892f150424b42938c8207fc2bd8ae700da28dc14d85b3180a1b3c36f862d01b20bcc149457b8dbe0a6c2bd85b30dfe1fce36780130036036417988788dff01b43208dae8dbf1b7c2d4c29b0af615062d986cf002622a48dc8ecb0f46081417983050e4e08f40b18b350b52048c2a046df80da19040ff8497147d01b61be829b00da160e2c184978dbe125a036c06d03fe0ca22c1ccb5053206e437f44978b6622a476591b917f21ad429685c880db160c1be806d092e19040ff8ae705361f1e4538a9f00821bfe0e78ef5156a41ac2d144978c8207fc57382998b6632d48dc84970532287a24bc5a3092e1722036c58306fa19044a681ff15ce1ad403646df8c561f1c45345838c8220ac2c1837d0af61b7c37f85b3115210fc30386471d9632d48dc8bf9037214b42e48523232514b6292852c8f8f073c3e046ff8c8215ec1be806d8b6622a45a184891d9632d48dc819f037201b410286ff0f2b212c063900a8dff231c46787f911c6227a102c2030b3e081485d46df86fa15ec35ac7cd226d15ee320857a8b07190441586410af60df45a1866b15c221c47658cb502ee02b4506819f1ed23d0c64a457b83fe17ea2a4cf43027514e643680b3155513fe55380b310d10a3e0048d790422363206dc2f301b60a3a18ec6230639122e115879487df02b43fc438189fe24a20ffc29b0af607fa175c10d0f8d09562d88255192a067c113821f00ba079c09d8b831649095637586f30dfa1ae4592813b03ce01740fa41ff8536285c14d86b5051214dc14d81ff0c5608648ef803304a907fe0ff848b0c820bac1c082891096031c1f7438185121904765884b0f4614dc4158e0b0c4a368453581a10dfe1fcc335832f07021fd2175c29b05d616ac765862d0c8a338c2e782f301b6465417f853b051e0be432a8d1f00fd0fbe4158e0b1b4244bc53581a10662017c0048fcb22ba35fa191c66b14190be606d81630a762f42175c29b142e0a6c8ca81ff0c82170c14480c70916212c5b28323053616ac0b18dc105f20bcc32082890916212c06385c31b2e0a6c13f91b71b4a01cc11680090106090437087090cc60baa17cc645099e2e8c17c815f0a750c8e0ff848b05360c8c16d830702f60c8e32085c30512031c42584f90ede37020ffc64103fe0a6c19143838c4614e2191c2f3047b158c118c2ff0b921b1a0ffc48b053615247658323051214dc13f82f312ca1e8c8db91950706058c0af815d0a760a3c8078ff103963bc40ff876f07fa32bc73f8e151d763a3c1f78eff234e08c480a8d5f21163b7c384823c8a93201414d86df0b0644ac0ae85488b070bcc14491b70e4e46540af853b051e403c0e58e3d0b062612406c659060d1b7e14d919502c6296a346c4db017a1b7c34648058c12136c3fdc2db0da51fd64798b0710e2258c3e58a0c88bb2c841ab845c8523180414847cb83421f2a37fcaed13f61bfc28e8cec8f632a141988aae8f3f22e45824723932e) (ReplayFast.packedGroup 6 0x31c67d418b8512256c17a886911d6094c4e28349031610045f2810b06cb247c53e418b8c0e132c1a485ad203214941e4818b06c90f2612988eb05ea0a244ad83490c0e16b4292864710d229f4887805f079213fc211c009120a41621e4c2f504a60d2430384cb0b5a4064292864707922fa4490862f125e4272207c869053a151c37586f71ace0b9c58243498512256c17a886911d6094c4e28b01069228142a386eb0dfa0dec58243d998622a9a1b1c7010dde151a1a4c4cb0c8e0b3c4c442f586421e7c2ca82f506c62b1c57b8253138a09143cf88eb053a2b8c37586f706910d8e12f82f515ee3cec3cf833906c62a9c1f686f10ece25f453e82f515ee097c79d84630f3e0ce41b18aa707da0f6426b87fa87db094c5f989c487b31bc437987670e86150c2ee81dd01f611321b1c7490f3d0ce61938f6321250bd63cf84d705b623ac0ff8b0106722a9c17a8253138a0a7412286ef0df63e940558f9f158e0d2665e8f6a8673094c4e283390dde2fca19cc79f03fe2c0447584d705b60bd638082f512a628120ffc60703fd0ade47581ef12b6091421c851f1e7621d4380877d0ba208ea129cb051172113c12942998552413a129cecb140a21a41298a7d0512256c1238339056e1bac37e86f30d720a640868ad902162c143358aed08020a4219cc869051202b44ad42b7856e23ac7658a050512256c123806d04ca067c0d08cb515ed0ade7658a050512256c123825314fa21a403680ad135a1bac37986fd0d720a64085810d15b221ec553903d158e10043cf4299856e0ce2129c289053219144348ecb140a01b44ad825305b20d2456c90ff154e13fc2198f8f1ec215e428084e121be2bb21a4c25303d20a621a1c1e70685094e7658a0512b6091c1298af7053221a40368f3b137e1bac37e834903ce3bc45bd82b5021604341718ad9099e0f1c8d984c50be61804818434985323b2c502806d06922b6462d8365021605945ea82e30552403a1a4c06d1d96281443489bf0de61ae47658a05021a02b44a3827515d90d0e16c819f04410a4e4348349064e0d0c1a58aa70526108a1a4c869011e2a6c0cf8ad9137e043421a86eb16f63d440f389d10965094e129829980da3b2c5028b0105120bcc4ad836306920f6414c8af687b323ac0f7895b1e762e3c81089be85330aa41438299092d0d2643482f30512256c1a485bd05b23b2c502806d0f6643b4111819f02e601744df80ad0a910d8e5808363064a23aa1b1c5bf160a3b2c502806d03de0d8c4df86eb0cc21aca1b1c1a123722bda1a4c2f31d960c9410143419f122cea19cc135027205cc02f90ed11d50c86144895a85eb091c0f78cbd05690ba6144891a85ab418c21642bd86fa0de2157c911051f0a3c4b6427b802a377a12ec4a909f1094e1448253052108d61448290845f01a480b4205854601b414e8980835b3d7c4d641ab886a13b459e419b815a05dc8af419185ce222a0c7c1ef12d226b20c5cc57213905465168f5902a1055e1578ce282a319a45154123a0ba36d2070c2511fbd0306334890d05ce240a005c66918fe2242001c0030b66173481390530a9a0034020800b099612f4857400b89e6277c0d48d0c800716cc0ac8525166a42740ab800d062a000c21584b5231a048c2d140038b66056459a909d008200340ab8525018245fc0cd800b0006038475182e902a21af43bf872682b7267c52b41518be6301406a881681c316cc8f0815880072cd484e80410c0e0c542928d37180a45fc3228f4d02b6180c6f88447097e062c0c681ab20f2057c61d85c302a2000c09780d30f2a1fe2005c5b302b2149484e8b35001a0c54020819102b6002c59a909d00821494070415b8f361e4a070c15b133203820adc607035237c2070c18f04b9002e06085b302b22cd40c88f4d213a055c006819b0a4a45fc0208315201a06b48f08d0d05d2056c3c980e1166a14948bf83b1001503868c185ce8017170c070822f1b42002c056884b015e444a005d00b001506b618a85250c8a181c82581ad1875066e0208c69223a06ac1744191818216cc0ac852522fe2cd484e815702b606a41d5907f0be601040068ea305d2048c261819102be28e20c8c4771dee18bc3bf864282b7062c5e281d2818316cc0ac8b350a4a427400684b50872055c8c684cd035203020acc3cd058221f20abcb35001a12f484e804107da149432283210c0e058c27984f7085a45fc8dc85c71312318c0ab8f59008218bc0c88ea3209642f42e1884482af43b41b1411d8092016c2078fa08237056c0ab809f205d038e1ec888701c6244a022c081019618ac022411789b60564770404589b6045c22c8289019614dc21b87110cce011208bc0cb039e045c08d86012359046e29b8609019622d40e791390236136c3f5411b86260d5c86383ad1129045e08b80cb116a136c304811b06820d3419d8711218e193c44a88290d62263208dc609195e17e430084390e222cbc38d411792ca032a040c0d3019501a60c682d5010216d421380690d1e33742928200821f1dbc06580938c8209ec562408181021a3c01e803918ae05ec08b81508103181c2d980812046315a040c2d50c0e14dc1be812b031a066c3228b350a4a0ce47eb8093040a42a41d583b118ae0ac41a4811b02d6058417a82df050205bc825811d07960e8c317908d0c62))) (q (q (ReplayFast.packedGroup 6 0xa6c144893d01a2051c48d8191126a212c0638fc5090e2c6c3a284e10d52045414482a1053a0514036829b009604140b9904f185e3edc004805f12521354212419185120a8414e8807028e0cf448d4147853a0a844038289127a03440808a11028a0df42488361028e134c2b1828900da0a6c6718115185e0a1c3588b711252017c68441479096031c15e8db4828b051414e82a1051220220a2c06d10360a8c14487fc827b02bc05688f881cb1ac408d4099853601b408a4091803a005c0de40858a421704024406582ca05b405384c2809307bc12481908057027401882b6802344f427c400184f2387403280011cb200442158e5b04f238747e680908023000472c86ad04f238740728d891f9a00c41d782891cae3cac0818011205e027413c8e1d02c6396c23b86430b85004613c8e1d027a382472a830b0092396c0428d290056015424f818302c6057c72e8dd31dba02640084103818e030c051845881cb0bd46e980e51cb50006000808584f2387404286b10512396c0a180919b1203940af8dd2810b09e470e806582be040c65d40019ca2019472a8d29010a015413c8e1d051202440f180351cb63bb40ef83ad1cae012420582f51ba603946c4854f0002030c06380191e560d141dc82091eea08b40b08e52800309e470e80651caa396c0728d89075a395c234840b0092397c1448d2917da2fbc09585071c9a063423f90dd028a0d6c1ea800105c905160a3814516310bd613c815f1c390b96042869100c502461be8eec80cb01941ca8e5e80cb34a40328cbb07ba021413c8e1d05ca02443428739084101966948065006600c47188d891cbe14f41ee802b05ea1c5c19a844b1cb50bd613c8e1d0d162c8c09882f480cb0a2469482791c3a39440ef806505eb0574704406587ba021413c8e1d00ca1084172c40d02c63972032c3dd0056021439b87350e2e1a245918065025604c4104820d1b123934063868f089214dc19a427984f205cc0b58304856f0a2406442799cb603ac6e9425596d62da432e4253848e06847bf81ef1f921d8414d86fd19460bfa0f4d0ad1f123f92091c123193106de3248fd08317337c313410183162814178810122f204040c58a0503d206dc58041e98b7e0a24080825321da256c0c58a05138a05ec43486730a8e2bdc378851f0ef2164c0f3917a831707a40808673031507a61908101031616ec0f48aa70477160c5a141e98202062c2dd860703d2284c56c41e98316040412989c5053a02c417283272241062e190825515da07a456c81010476062c3228dcd154e094c58589c484ab176411dc1e915b2040457b8253138a21a4086823b154e10cc3cf8b051fba1c0439f87e714fa02bc0ee423b8202062c49c879e83d304040c585b105b207a44e98aa683d30c84080818b03d22c1411d85d9117108ee12989c5160a0b9c53e8af70892424c080825f0316092416c886909fe08ec12a8279033e05cc3a28eab21da114c5ab80c702d6183213cc18b04a6271412481010dea1c1c13583430dcd062e1908af71602062c55382790efa147c12989c50492040415b82f5033e0ea43d942f584a6271412482f50f46424a17ac253138a0a7443142b795ee0404521832f19c645e414d85bf10c6202c5c7427986421bbc1f6418b820216dc3cf86090ab605de2e48f98827302b42a381770a9104063cf82f504a62714144895b048a062c57b8f3b02722c0428f810109fe08ec1358a7d0de21de4089410182722c04144818b15ee23ac12989c512b6091417a84d302020a4c563827915b20adc43b8a0485273e7c6208f6284f3147c21a8beb0efa044a080c18b15ee04e4580851f05123cec12989c512b6091447582f510d229f402f810115b20ef4400832706722b1c3108e6d086a02ac3d5410191d60bd44348a7d09a6062c57b81391602147c1448f3b04a627144ad8245020210e410b8ac7223221d436c862f22762e4c13c816d01a21fb209cc28903162bdc79d8253138a256c12282f50526281409c8a7d04760d2456c810106c50d2617a88eb10d20a244ad8253138a04e453e805f0526468c502413985262814144818b15ee3cec12989c512b6091417a886906920d9456c810d079209ac09c86f3086a1ae42588ac6879302b4434436585262814144895b05ea094c4e28be506c7103c563413984d61bac3798f510d7212cc09c8cef0776017420243498512256c0c58af71e760bd44348253138a091427f826b0dd61bf41498a050eda2c1456c810d1fb90a4e144818b15ee3cec4ad82f5059e0a4c53e890b154e13fc12989c50f461fa45214293859e0a240c58af71e76094c4e2895b048a0bd411d860909a61b4a11dc3d5154e13fc849826b22461bcc2a187431005062e144895b05ea21a447582530c0e0d242d9823b16021914292818b059e406420484d314fa443c27f805f0845062e0c58ad905ea21a412989c50512256c4758a05021a0d9417a823b16020d245638253138a0a244ad829d052508ee0c58ad904a62714144895b05ea21a447583c9140a04341b1823a879316cc1a48ac70c0e0a244ad8253138a406426983d88693062c56c86070512256c17a886904a62714056829d069213542dc84ef20322a9c50284330fed0d2617a886904a62714144895b015a062c56c88eb14fa017c451810d140a192416785b31826) (ReplayFast.packedGroup 6 0x147c12381ef137e2dec43186f10dd600b436d87790dfa1f3c10985930b2e2c94041813107b608dc2098fb8845f091c0d089bf0de21bac3bc86fd1ef619847c0418b8b56181c292822f1426062a15bd07d1eb227ea151c9b110a10a86425828b82e24072097c943025e24f213cc06d185d04be097892884ef250c4298547135d098619189fa84b7208455e4147828e224211fc2d9206904e602f8138846702b442e41b980da032a0dac3d5017502fe05f80ca82b30d144ce411785b6045a097c6c312bd01860af919680070184265817f176a01842d98287025e000c26584f30981000e2d990d1000504be21c8bb080070a1c00183cc823b0a2c06e40619eb20182054cf6b02a10186054817f00c2145a054c06102fe305c0dc8003050e06d40ac823305120474054806102fe031c425823f04b603d40b2816b025e43b4039425b8366359407f81651aea12ac6b6423f836a0a2442580c702b20474054806102fe326c64c80f5036605942558c8c82b316cc143800302b206d4144811d00c205fc11f90e1018e212c64b423f8b660a1c0018159036a0a24030817f047e4384063884b1ae108fe001828700c20a242d9815902fe03cc07f90e1018e36f2119c86d10a60ef441f41b5851202a4030817f168606d487080c6836b02a408e8003001e01840bf81b513c61c720dcc061036b05fc87041b3951e1274518411d81520184143817f0b66314c2a68a5d0a4e00d4356851506a902a60dd8061a1c613d42d988a905120a1c00183cf09c205fc303853717f23d6465a85cf0836142c5a1819f223a06e40d985bf13e640640b4816f02da17240298201053607542aa88a71b8a1f0484f85f304c23cc405480ab00c22904193825b047e06d413686f10de61cb435c8cef021a235465b8a6680c325d46fc8061001e16147108e251c5638a4119875f0fa20472130d1c7213203d211fc83f10da21442828852836b28244ee89ef0a0a27d20cbc95f0b82258a0c8c6170c3a2b32088c5270aa1000e001842917f10036088823e800705fc0a2800d213a181c36980031ff100360bf814521c614942698ca1220d000e2d985250a96438c00184b5001a05bc0b39090828b0bc482041258ab2157a090c121028a049462d41458242133c0a28191024a0b342c74191899e05bc09284c4828f0f5c4e04145899e16d40908647028e052425e9019027b19542f68f1c824304f41e384cf0b6a051409041478c16410a0a2c647057e12f432e860b02910486090813d078e133c2da83c5028a080400a816f1c690516323890f029217ac821413d899e16d480c84cf0bd6163a090c12105a616d426786470cba0b4c2f68e3682430484267864705a616d489f84c0824314fc20f814880cb0194144882a8133019403680990242201c4dc412180da0a8c14488fa81ef01b4065875281330a2414d864300da0264336890281d3136c8a3409980da0a8c5894065942201b4032863d028a0a2404c82d901ee0a8c1508121018e04f414380e9017504863a4806481ef019431e809905b20a24508828701ed0266032863d0512026414d8a11050e03dc0bf904e820b081448d40f780da30bc0a28073020a017c07b410580da24a414e899081ef1d24071c84b0741026604c80650c7a0a6c1448a11028a01b40b882a3054218dc47a84a701c609dc43980f700e623dc02f8d610afe003c1d188fe81ef181c26a87a50b5203b6007889481c7314c65a409980ca0a6c04c817f09ea145c18083af05bd02660bf881301f9019614480e3100e0a6c076829d00ca338c441406581da038c403829d127a0344508814500da082404c89351096031c2438b1b070224f426a896309da250c0328d6a81330a1c40380ed053a038c5088145013224f406880f7121a0924486892900be134c104893d00da0a6c1d1895f216a3a9c4a1843900ca230c0cb91191a063bc42a040f7853603c616782f105fd03b607180991422201c0a2806d134e240c05680ed09a603c44e080f719ea30bc4c8805f00e600245078cf50746240c4b88247132227244f68ea7135d03c60368a1106e230bc1d1828713922644039851f00be002431180f102421d6a078c991139227344d389af07a213b40f583bd0cc2355c0b78d4881db01b40718807120628440a289a705363ff44d080ed138203c4671889081e33f143a0876707ae03c4143899081e30cc45fd81b481db01b40718807120601b407188070132148c5088145134e26847e287450dea02b4076819f202d03b60368c950e9625c2074c87311ee457468240e385120a8c0368fb08133284403681050512038c0b882a311fa03a447c8cb507a6314c04c40e98512041403680e3054628440b888fd0536112487180990b660a1c629855281c7201c080806d0c420a2408289031422051405680ed1ffa031c4d389a108623f1439d87470e8a1aec0a380e300da370c2ab855d0cee362c130908d1b05038e144806d120602b44d38621053611bc06780e9027601746da858701e20eb41d780e307fe26420a3c06d1ffa269c080898106c20de46da40ed9422201c0a2828900da041448180ad134e040414d84d3067a26042b1836101da36e42be89c1022a439402940ed900e0404082806d134e0cf44c083610922284426982890ac646c46f680ed1f9a334a082c80700da0a8414e8a11028a)) (q (ReplayFast.packedGroup 6 0xd2c89b405580aa00561448ecb0552005202ac05b00060154334807080b70154065805b00a901c633687dc80b719a43f04059800614948448cdd09bd015e1f5807080ab3d6404d8125017e01543f1809b16f21e0c3c0870700ae1edc16c80fd01f21f243ea86490239015e08a80f080ab03c406d87af024e1edc02b805500b2097c09f805b059e1f2485287030e0a1b6c39686b90f9e2e1c3ef87d500fe0854047405b824e1edc0b8864501b61ebc04d805700b6015432e85a709a61f643a687d482e3015402c860b0ca2182432a86070f861f543ef80f90dba1f3a093c0db0f5e026c02a805905b224e42d887d501f21c1407e87c903fa05c42d3860b027a2cfc3e1812723d602cc5ad41718f5e015c02d80550fb22dcc3ab86bb170e09343e140fd85b2015c02c90a505720aec3e182e304921a4c3e240f981b61ebc04d805700b6015435c8755170e2dcc3e187d90c16169a06dc0fd01360a243e180f909ae060416d904f05360bc43e480db0156428a07ec7b701fa1f8c04d82890f860454092c0030fbd045602a80590f7d03f63db809b09ae060416d805500b207fc3ef828904ea1f0c3e287cf0db21bbc571829b180103e68e2809a81e30a243e140db9752429204dcf59013502fe144813e81371f9433587da80ff0c9c02d805500b21f3c3ef914906961f4a022c07f0c6236840dc80bf0cd2026c336804515dd02fe04d80bf1ab218c40d08a870cda0914123830b1d960ada04dc28900fe18c46d080cb01a601b43188ecb013619a46ac81a10cda382c83e8b7d14e5026e33480cb1d960b6c069806d0c6235640d085df0cda1e6483e8051048e094c51e8a870c4a15bc577407f8cda19a4095817101a601b431882890426068476582b7048e1f2c54384a480a3034c036863b0bb6175c7d5404782ba36ca019c0cb065100a607880158002005413a845107460454629805312f6077a00ac001002a3adc671829101b600a4778807e805306448ca4015800200a403286430746338c0a981150dd21ab47db8b35002a029c62b80c7054236546c780091b3a083445f402985b605ec183400180021ba404d8ce30c86019401485d50d5a229c02381df1dda00cc04887a308560ebc0de83cd00323c0418785f30022116426085c3032a0142023c04701370004671806503ca078c4d581cd0052173c2b5856701360bfc182865502be03e48258e0e813705ac0b080fc800300040f1811504620a340e581e519c617248dc858101f100060c180650c86338c10181a30f4620b400081d701360ebc2e481248347314c0c1c04703bd0006080800f1d0e35147388fc7045208e444d88e90dca1b8c0f88fd50d12070c00081d71c823474386812b036902de0d184db05b202dc0bd8154816f060c21b86d505b205dc0d1868d00a606bc31e874f0c1202dc3d3833f06260b5c16a838a816f10dc16c81a30d1a02dc00f86d502ee05ec8ed835d161d060e21b86d5016e0b640d1868d03060c4c7c185f505be46120d7c4370c8e17bc322883500fa05ac3c241a3a0e616dc0a082d90446059c26d8609206a2d1c0db807c82ef0ccc16c8609035e1b4c0d78bad0512068c1a381f901860d140bb82d90c1214d482585b70ef506be0d18337044a06bc7c342258cae1d3c0fc81a3068e2ccc16c82251dd222920d7c1a308ae10dc12b85f50cf606bc06b8f0684af19ec1d580d708f507e60bb8dcc83a702ac0568259064106be0b6918a83472d0414481a305361ba20d1d1211eb20b645a08bbd034600f45d38271033e02ac3a784371ec624843c8809f0cf61b5c4e7891703ce06bc886826d0dd61bf41308247056a0b8c1818173119a457c8c841af819617ea0d1c2d91682195c5d38b3306da2ef20c1c01f133207e20bbc645086e06bc0bb414b877e05b469940f78142030a06cc2650425028606c862d088611e415480d904ae254200ac1df002a0792023c0470142075c00a8b3b05fa14ec0b190050521028600a82a92329005600a804783b23382018c14b18ed00a62e281611019005605081d305b20b3c77882db0cb200c40ec828903ae3d6400a81831246014c7db865901ee002414780471af636546c78d9f005208e437286c5034614f42ea83b11b3503de32d82a1067a1182051c3ef110502860e680310cb6028c16c82cf1de2076414481d70141028e23080351de5028632c905b05b20b6c7db82cf1eb20a8414780471b3a0b9445f86c905ad011e07b82788063076414480310142028c63b8df5060e193c16d85ff05f209ec2a786ad03a6011c5a5419581ee003c52940a380620a240ca80a302f6030a0cac1950cb617fc22c833d8d5a46d20cac1d91e5103264c586991599028601882890c02065405087910062028406480c308fe3f32053c46100620be2052c0a7014a180a19cc42f23010cd639e8ae286330cd418c403b86a60d6401d90a6866b188c1ba43198632031a191d1ed20250c7618e8372843b08747c981e085bb22bc33482dd0cce1ed2190cbe910a50c2e06589b8852f091414b43018cd60ada17cc10308c106de32381b68323058417c411d8c12156a052c0a502390266308819080cb0a6c04c829d0c86019217ac36b12f10b961be887e859b10cc7dd914c857f000c41c42bd9eb2169211dcce722f108de5288d38842735647ac894c810716cc11d402d8342) (q (ReplayFast.packedGroup 6 0xb9c7ad41158d623f345af4069831a0af40348105802a032a054c52520a6405c2d6860703522fe41f890190a5901a60548ecb05d204144c0818d1496186c0348a3104be091408a8a210866081433b86eb0e7646bc419838f0a060b3451b859512490416082818d057a02a428f851d148e1a8c08041158152041416985b70c92304c4204105831a0af445589811496186c0348a310512246c12281a1020a291c28f8115142a24b40d58151023e28841498840823f147c2198c80822b063415e88ab020a291c28f8289123606844c082451496186c0548069146221dc7a98a21106610cc05987aa820b063415e85ab0746040428e8187108202a432482cf13020a2448d8245031a292c30d80691462304c5108925071e0b32054c183057e0b5a034c2e9020a22ac0548115057a06840c48841023e04840ca892506a63c4c034813c832b048415341898312045605484d10c8e0b12054c18d1066060c08288ab057a06844c082d70242285402f820522c21bc437586db0dee44ec42081e7048a228c08591d708020b8c0544105822a0a240824115822a0ba20c8c1810531045608a8189031b000c420418985ae060e13a8840822b06245238115057a061c50a85b7030621ec5128a21124a20cc1f280b30ed21dac3a186f52161062616981870b6e07f4165911e830f0a1c420418382c605120b8c49b1a71056e03289a4829b0244191413f890a056a098c2b710ba04c48af8ad0826308cc10941279d8a34e2092c1670d7d04764df82b68077206401d40bf842626cc05f82b6822b328429185c90b76173a081d11f034a081a07ec4a1092a2a3a07cc27d10ad0336216867a817f0a7c7b240558b66000c50f405184ea01443168ecb017e19a43a780550c6219b446f80450bf616cc30384a701c2210421b808309de3dc484487ef00e642fc6ad8a7322aa18941e5909b0ffd0156318866d01a601b4334874f11be01142fd8ecb017e18ec3088aef153e2f1462b862503de3a02028c66d01a601b4334805100aa2afa028c2dd01f201b406980cd0cd218ec3098ac901fa24fc028819f043103f61528ce281f301b406980cd0cd20b7431d861311a203e4144893e81f3068402840cd800619a402a8ac4817f19b413a82b680ab184c249863a805b015401640a580aa0622003c055000d025e02a8416812b0154392408b80aa3dd2043c52f11b501ee1098671056d016602c898880f319ac0124063893a269202ec06504d1015e3d18a66807319b405f402585123d6457080290552032c0128ad6806f02c4866402580060b0a002c025012e001405240218caa0c0a002c411000a3a3401080371b7a03cc0314037841200e46aa8c5d010e00dc1fc4039841208441068e471e5a39e2010c411000a3a341048021007235541088e47031a057c715828901e636f404e8e0e8073166c62e808702be38ac0798dbd0dae05347b9402184122cb473c820d041635547238039215216bc144843c800b105420880f900f208240108c19000a16342d08c07030e08345f08057169900166388c19184e082479281c905822d3410880051bce2f82010c415082203e4270802100f615b402e407b820643da02ec31b00ba18040b2807a80bb43dc2b285691e4a021c30184270d4d00862cc859d0b42105420880f90096138402e815f0042348c7358e2101e6402c04e8b3914de136c0b286be80bb0c6c10481c507d6015c793816509a2033404a81e0804316342708e6b0042358402e83e71a9e2db433e815f1a36022c0b28d18811734c469180f3201605ac59c8d4b025607da02ecd311ac2348c1048f2702ca463407e8d4f166a2db4045867d00ba402a010c07909c2083474080211e4e0594002918d01fb0eac25a40a59d6e1064012809709c210445938209039202947418d63041a3a4a052c4e1083210542088b27014a3b5c18d8f2518b20fa40b284c2814b082407e8c75014903f62f98165217201ea052c209205211b404381990412080204bc4191bf610446f980250096082404b8de0811729bc1398bc8804b10346fb8087082210542068419041213847568ee31db23b4418d802508e211cc0458dbf02be03cc716408b98ce082404e8e231c92022c301826f02ca318473e820f1aba3dcc50c81c10da9022e10486cb011639f41078d5d02823dca012c415081a3b442088ed9063610647718ead00f227c42c3816b012a0df42aa85690aca3ae47338c67010e05940528e1304fe098c0128e7d1bce392204bc0fd1bba08341058d0f1ba2015e01c805680c7057c715405d8d5612a40b2816b1a32352c1598096800b0174691820d1cea24845b6867d0d560014805809d14dd0016254800502ca3832010c05d1a46083401083d507ce39d45b6867f0d12018c095816516723834098900a8207109c60140fd8b42379c81481e081f308247678e8b01f2354c108820d1c8a379c73b40f98412015c0e480390b4239141058e7681e315542e3800f0b11036e42580d30541036656e886d141245b456540bf842625ac06c409b9542127415e408f89c22042034c06917b501fe494880900be220a038c1db04e6188c59c803d0006016c06387cd04f63bac79b89210206196c03885230be2404c23c8163128a0c0a038cb350eb2148c0ed83850aee0ff427284f91dca3b6c007892c80b709cc0638003068a) (ReplayFast.packedGroup 6 0x6040a2404f865a199c034402f805e0014012804f13ea014c4d782490b6a009c26e82db0da63be456e851f00ae23541bd80490e0216fc3b28b8b00d20a244a181a110ea41b45474057800a137416d86d303d1014e00285b5004e137416d865d00a623540358f8a80a7001401384dd05b61b4c56e85b50cba01b402789f50fae07bc029894306820a945fe40538a3e00b48a5818e809f00143dc8026808b0cbc0344027802a009a017c02115a9009e01780271eb201140038ad5119a3d644d78245151e013c034832f0366056a027c853151e02cc67f88d5034209ac37886f30ece1d0c02b804b866203140ee4045800e001401780271eb2214c4d78ad500960b642db804500ca134c493802513ea02b417381ad03ce0a1c88f404b808a3d6446a81a1135e091414480250c36012c56e851f00ca09dc43186f10ef2199c0898069065a299a025c00509a616ac33383a3203201a408089f50afa14746768e9b183501167ac88cc80873fcc65b402f800e3d64010402b8a4a08ec2fb80a8804f0a247ac80071285008e3698adc8043000c46640078cd20092002c00502a2076c0038151000a008c01081d9004d00866b7802101f6118c0ca4023804600141d78d6e8043008c0038151000a194401081d9004e0ebc2ea402797ee31c42f485e50c0a31442ba81828043001432986550c0a18243058021004e031c08d802b02fa170a015c0050ca619543058609018e199408d40278ca2195401082270046181430480270d9222fa010c6050046181c304865100860114015802116b214f436482f48043001401780230ca6179430286090c1643740a1902f0032008422085130b8500ae00280230ca6195430486510c1609540a1802b179e03ac5c84045800a008c304860b16c6050c0158bbf01d62dfa021c0050ca21ab42ea402796b22d7410880088047010c0038151000a194c32a86050c12182c0ed86b101ca212c01381d9132a008a021c00702a2001432986550c0a182430581db1f9a014c35880350046212c0ae8fb48047194432a82270ca6181c302825516b22d745b180090a7a0844472400782a2001432986550c121944305800702e6076c0218669008a013c7e686b1044e2d4c6108be704aa084401140458c120a6c002804b0c0e182c0698081008a2a8c4ab89c30162042435286ed17e5013e3348043009e31c430486530a220942027c609000a17942f583af18e211d43d44045800a194c30385e50c1217ac040836b094e2a242888f8500d1010e0b18006804723240588884800f001c010c16f0041001e0038023008a182400286530bca1954302860b0bd6046c02181410056130c23c85c318e231b4069810e808b008c30480050ca6195430580e50046194c32a80ab02aa001c6b780050c0e179430485eb075e11d404480d3019605941da8b8901be2f1a011c007000a17942f58023004e35bc1d78475008a013c044cc7918e2315423280fa809f1824303860b01a60a2a022c6050c12170c5b2404396ca194c30386550c1219441b5808104a9009e304860b018d008e003860900d205c40028fcd0c0e1814304860b18e2036c5b240078ca6144a002c1890ca6181c2f286050c1217ac6b78199000a01a4003802308ea310c193835307ce0fd41ea8429098212246288c5d169a10541c88311021e024c3b7804500a20d7c3cc86870ec61c5480483c28047001403481991ade181c304802308520d4c09e4023800a01a40cc813d000a06646b786070caa18241898dc5109a206401d8023030e2d940798665178d008e5f081a316b1001e636800500d206641d28c78800b35bc2f585e5000a11d40ca8027000a35bc213837d0332010c30386090c1631b460c8c3518a202241168415012a19f41db86cd009e001c052802308d62f1c894818c804f06640b58161012e00146b785eb0bca11d40ca4005833235bc002802702c217ac2f28479032a025e5c480e7178d009e2f285eb000a11e46b78027032a30d2013c0051ade0eac0cc802716fe03bc62340279ade00142f285eb08f2109c21586070c0a18240138c71024204fc1988d38804f35bc0cc8005019e17942f58479084e10ac30386050c12009c5bb8c1908ce048409f833101022a2a013c199004e35bc00280cf0bca17ac23c86510b9e109c215837d0ca6181c304860b011208b45b69011012e1a0c10484110eea03c40a6858717ba130429e8092819f2e340778c6c800b35bc1d5819902d6001460e8c4918f230e45b686830cea1e3c0af8bca800b35bc0cc80ff000a057c5dd40059ade06640a880ff019e0df414d81a5004e06a460c8089045a46ac0028096835306a40af8bce835306643288d6f0b9e109c215837d0352057c5db41a9804e02241168b6d012e1a0c3ba80f10c0e181430480e106d213a41cf858a834b0eac0af8bbe81ff0eac0d280ff188d069607f8c1918e22db40b58683239230d20d1c6050c12122423180fa833335bc2f285eb03322cac23c8194833335bc5958b1f0caa181430486510c16065423180fb161a027450c8c3b1612089c58b8211117e0b942158068832b181430485c308563f9a0c6c15f16a9062632a816320ad061e034860902e2123a0c1c55d0201054632a8ce0827b04f41d2839b189504f6623839d18e104861da89b4821f181c302810e80d33d64034411f8c32))))) (q (q (q (ReplayFast.packedGroup 6 0x1445788ecb1392257c167864911de040400180db001a019454081a115c602b402f86f10de6228c38587670e86042c0f3813300960b2403481ed15550146007866b160d00e6032819a804f15f403440218872001a007c039001e0b3c324802100063b2c8dc85b300ee009c4e98ff500b2172201cc1050c6217ec00780211d96199c013400f801e00e40828051065100e613a800e80030aa4000400f8042009c33380b3004e003c05780390042422465a890102b20194318914701d21fbc5e08657073201cc03881290d9e19a46a2809d104e251434d403980ca183c0108027015e056416e863b0f321bb465a819f051200e2007c1050c6208ec00785d90bf5003e3a78021004e05dc3078105047602cc14480bb033e025400782dd0cda33fc05f40958042041411d8631127217ea010c021047600841448105065200a467f82a9004d014e67f8068804318c40758e0b0cd2008407582508043008404a8cb5033e014c122861501d601946c086f50cd219b43d0863b001e26740c583270cde217a04ac02101d603c4028c0510f321bb414480650cda3b2c04a8cb481e309f4075c003004303c401080af0f1a03aa078c0eb089e02ba075c1050512407406380eb0176457442a800881d70a243d1802905520082029c10500a6100a044c62f011102560cf809481bf0e1403440b38f46009a057c631020a17ea04ac11d0425014e001866900a5023e00c8dcc81170b6c26e80ea80d713040034067a31a001a029c28912ad008e19580688033008c32582db043e3e5c856801900ce077a00cc2db0046192c0298289043e193432286490606081c33d80190bce428a029c0230c960b6c10f8f97215a261c02988d312ce06140338fcf0c7e3e62033c6470c8a0bec88b402385b6008c0ed8ce08047008c029c647000e191416d830705fe2264033806b210605bc28d402395261934323864504120bec09281d502d601ac10d898703e63c847e7816f13d60f3c045841113b100362fd80951422014c5008aff0bf6025406f89c105ce060426b82db015e091c20386f9001a2a8408f8749158500362fd809509ae06040298a0115fe037c4e082e7015e0b6c0068023000e091c219808f1eae042c06981550ac203c2047c5fb011e0256057805314022bfc43280f3154202cc04a8007021a10cc032810f0cc615e2079c0f3012a001a079c0af00ca014c5008865015a26b437986b90dd63d442fd8aff021a12dc25886631e822b0a04ac0af04be01940298a0110ca02b44d686eb0dee17ec1238aff0c6a2b0c08f823d1381014e2fd8095051225540298865015a239432482cf01b629e402f8ecb1382151c37986b9027605cc0a240538bf6093c16786491586014c76589c10bf603cc41180d30b56304c26b8aa116362192029c28912aa044c41182cf0c9217ec06d89b70ea21bbc02988651d96151c4e0405380a617ea089c5fb01e705fc2b84023a25a03b401140f1815606b2011c64701ca16d45d5400d812a280406f89c1051225541228a11004603c4104818105b6135c27d812b01e643b40768aff05c60f3c4ed861b080e30545e186f9011a0a14115800d02f1037e0c884d701be025c07286450ac20aa4322806d04062ff206fc64b05b6135c06980db01be3b2c50040df95f623940f782b115fe2eac1018a3313b60f3c0b381691ce6198c73d409b85b6034a04ac2d30c92044c55082d30c9217ec054809521da0bbc04d89c0812b16dc286809513a9026e32485fb01be02a42658007013602be1448954813721940578449053a2ae467f809a82270dbc2fd410f816612da076c2d90b6e03b2084c9c914120b9c58340ff834209b2002c005149903f60028a1a81f7001429940f3800a33e2078c005203503be00285a681db00143c540eb800a1e92073c00505ed0396002831681bf001483140db800a1cca069c0050da5033e0028efa819700143ce40c5800a412a054c005124d0296002908e812f001480c4095800a3c32049c0050cb9022600286028103043425b4079842620244868fed1279018e4b1824714190176002823e80af411c15b4033927a21440cd89ee805f24f40568850804f009c144802100d2000c0198b43005e003c318882b046e356a01bc4cf000d00be0108525194200840178bf9000a2cd484e85b307ce0fc480c90d8806700843e6802f80aa0082013c0210512000c0e34025800a20f445e40218c6201a414480cb004218dc01284a70cd217ec4e18aa30c2a09148d480b1006e018c5628ab90f320cac003863b14f62f94007402580d2129c01980cb051218dc01086691386009412286150b56003c31d87990f2e1bb437b8fa50a8e02ac4338f9f238a372c5624025800a032c4e186150066134c144863700424064501802510ce02b47d7800f07460ab2012c00505b6060418b86d3022a03b2011c1810d81008614480cb2285001e7ac800700ca008401280270046067c017837d000a0b842db821f0bc2287c8758f9720c5008600280230512250c0178a6700422b540138025065a015c4fa824710c62b7480d88cc80af0014324802115aa009401182891286009c8318dcd15a22a3c07e805c804b009c03c8ad10302135c5da80688047233446a805713ea0014012802709ae0a244a1802115aa020411782db00450206508802680af0014789802680a7) (ReplayFast.packedGroup 6 0x4c61ca8068825f1274034412b892201a2093c36100d1001e2618006824713140034105898e001a081c3c7000d03de279800681df13c400340ed89a2001a074c4cd000d0386265800681bf10fc00340d3807e03da015cf9b0055033e0bd814480530a2401440cd82ae003a065c4e700d1023e082812505ce03a2044c32d00d101f61d9837f00d1016615b80eb00b203ca03dc1991f8627dc52e4063848e091407540598c3e091400681a100a214740328139116e218c05d8331007603a2026d01301bd011e8b481a1117500ee37886eb0ece19dc19c854280331074034400f8b6e0b6400c80ef000e1764019800f00d208ec0069179050e447c0c7835302fe0c0c0a2816702de040c8b985c7020215f470840198066003c16c823b0b6e0c7c01d812b0032033c049818f06a6011c065814f0d62389a023ce89051200a403482091d56353c0ed81d5199a3994026848a8077003c144802900660c7c03482d9047616dc2bd80c716ce024c0238dad06a60fec01d831307e23aac0ed8122808f01a4006832f1a7100ce3a78032807319ac0ae4033811e21ec14482d90b6e00cc269836f01a602a4014803905f605bc67b8102807301f41e783830d2900ce019800f051200a401c80471d561ac4755808f10f619ec0f0918f1dd2064c340888c808f003c144802900720b6410d8f8b0cf6143c2164039806621ec003808f001e0b642db87b30446076c33d8a1f07d605bc287870f0f0d00ce007803310ee0332019d1b721da0a6c0b9808f10f6001c1448031011219ac06c819b016500c686182b6801f0a240078051006207f434f80330072176404780ed1526001c179816f02d63ba433d81e1075e11dc2e18046807319ec01c91b700663aac018800f00a21a7c16c80d307ee2d5c1548c4c8073003c028869f00620bcc77480331d560b64069867b07ee1642019c1b10062067c007805103fa079c11d800d08a21e8c67182a9053601ec019887b0cd6036403181a5020a03840ad40338062079c007805103fa067c11d845119c60aa414d807b00b216dc2e7859f0f4607ec006869f0202147416c80d3000e137c0bb8039048600cc33587bd021101ee15b811d021e0b9c03d40898262084a02cc00f00a2338c154829b0062114410d819f03fa079c04780ed15260a0400382e3015601ec02c84991fee06b40744031801e014416c80d30c8a16dc0fa82210f46447c01880cb029e2a4c0b581db01e9011e02380598cd6036408a81051d8a0422023c213056e049c08e40398c8a05dc7758088801f45e4007858d0b91003e11d800d0a3e33fc8bc87a30b7e003c04780ed152605ac0b78639000e06240c68b1d11b1003e2db91790cf616fc20d87a319fe08ec006851f0b1a0b6488f810303ce0bc40a285931fc205cc0af8163008e1e0448b81490eaa1d7430088b109920624003800f025e142401c848d00b100e627d88d90476003428f81b9037a21ec76580070072430a0dec23b001a06cc88a8c3721aa0f920dcc0c90372001c43d81b3047600343359115034a04242408245131d06e627d84a9031206e41de88d8837303243358113021210d41228b3c836f13845c98188801f05743618140801b003c0064079801e01e20dac00f04b5018e007806280af003c02b4033801e00ca0d9c00f1e6500be007802e8263003c098407f801e01fa051c00f0145032600780c8835f003c0e94147801e051a097c00f025d06ae00782a2832f003c0cb40e3801e038a080c00f020106a60078722834b003c3d841a3801e0fba0ccc00f0f2906560078cc68323003c1cf418f801e24920c6c00f105d0626007876e830f003c1c34185801e42ca0c1c00f097105f600787ac82f3003c5454171801e269a0b0c00f13dd05760078abc82b3003c49e4151801e295a0a6c00f1321050e0078a608283003c538413f801e20fa09ec00f0ff104ce007890c8253003c4814125801e2682090c00f118d047e00788f2823b003c4dc411b801e2a1208ac00f1419044e0078acc821f003c57a4109801e2732082c00f155d03ce00789dc81e3003c44f40eb801e25c2074c00f13cd03660078962817f003c44840bb801e2092059c00f10e102be00788ce80e3003c4414059801e2142029c00f10350146312800f00a20a244af80531412016400385d910da0194056810d22be43bc25b40538c4a003c0578aab00b2001c21980510512257c038824500ca308c02940af8c92014416c836f0c4902568c38fa4811b151c056918680e3003c4e482ef064a014202cc05105b216dc077862480a3025402c8071011a001c10b8050812b1894046876d000d01460078059141223bc144895f00a200340d080710c4a02340038065137e1bcc3a186f10ece2aac29c804b0eda2a02046c00f0512257c4778051001a068402c8a0900ca26fc37986b90dd63d44038862510da2c1c254810d17aa198c06c84af09620e4a038c625001e01c416d828912be23bc028800d0342016450484d7030228442758bd480e3003c16d805905c62e84084405985120162028c00f00a2000c5784059801e0144578805911ae21b202cc00f00a22bc476589c911de01642aa800f160e186c4af82cf0c92000c06d800d00ca2a040d08ae3015a017c37886f311461c2c36d86b90216079c878813b0592023417191bf052e30fc3724059801e)) (q (ReplayFast.packedGroup 6 0x914447804f066205e2051cf590006003428f8069050e00a415484e1005a028c0b880c9028602bc12283bd111e2cf40278182814701a4143802905523d64032802d014602fc7d286eb1eb20a1c0168069049e028c45d83bd023e000c27082891ea21ddc1c684ad229e0484217810109a60ccc44440a38b1a000c0068065034222041938f63031e303c1a7408582e202bc089837b02c101fe001800d0a3e163414483bd1e2a0e3478784ad030e16fc21784d30e3e2222034cf59050e1384144802d22d201a4028808502b203bc1de824f22d204b4001883b00fe0f8c39587290e621cfc7a886bb229a12b409d8ff7085e05cc2698941111102161558029055205b47ac828902520344143806900a204b48b484e1005a20ec03f8b1b1fee134c0398fb30012342c68383bd08aa020e0b4810480d30a24096807122d2000c006802d0c8a16ac22883a301ca0404013883b00fe41443b486b90e5e1d0c09d8cb7004605cc20d91711fed015606080d880a700340a38ced01d501060318266807f00fc0784023825e008c229403f80be03ca016cf59005900be144857a805b00bc144802d0af500d6873837a805f2044055818109ae0b6c3b9402d815600b40c08040805b00a47ac8003001e0a1c039800d01563e7c2698035083610ac14480a3005e014c18e812b009e00b40808027024e41445ec8068805b3d6400780ab005a15cc1d181d903aa1b1c0309029055d00d633382a9006a00b42e940359eb2000c00682870512014c027803501563e7c017800f014601942698101004e00fc82880250b561d8409480970dee0a0c0994053a2d202b409f404189a6118428c85130d5a05b407a402d82fe02ac33384d3005a449416d86b102aa059407a402d8156171c1448041015a00b2020cf5900a216fc001800d001e03640388053026621dc02040538a3e0124154812880833d6406c8f9f02b2000c00680510a3e134c8b48cc103d6008407b80a4805b0a247ac883b1eb2003c09e817d000600340288065034200b405d8877027e013c43182451d96014a01fcf5900a20a2401a80ab1f3e00bc03281010a42170401f80ad046a014c1228041000603340068027169e028a020c7a319b204fc0f58020807f0a247ac803501563e7c017800f014600547ac8051020217042908129010a04cc43b916903d6008466c403581b202b40594025815a0cd4029401f804206ba009c0110149002e02a801f006a010401289f7016e134c032800b01520e8c10e400b80aa007c05e87f1016e020c064803f006a0104009802513ee037414481bf074640a4157817f00e2047c05f81a3028a002c14b40b7803e0d3405b40bd8512007c1a8800d069a005c0128055064e207c0198157086e03a43f5401f826e007c05e8749085902f602a8137003e02f400184d31b8a04640128289111102f600f80b7826e10b2052c0e900d501e6064807900c619dc21a80a18366057200fc0550142371408c83e709b210a4008806b010603241a5800d0d02014428f828906760094193800f10ee080c052801f1e0217d40ce819f189e1d844158da11a02018c27e8677086a0582052c05510ee0f9c340800f04060a241a58429004a27dc09b824107fa348c68040a180aa0f9c340834b07e610a419d802513ee0a2431480a1039a007c06b86ad001e173c10082410612159c06282af1a01028609b80250696028421b833b06960a24061845c81430a2400782411329020e012813705120154388808301420d2c19d80a501a61172052c055026e1c4404180a106762ad40e7862b22ae0f0406a82a9052902860e7862b014237143e08573213e470c7e980a48143073c77a8357153e02842d14083839e1fc2012c0250bc202f41a68116804b04dc02a8025039a420419d85d90859009609b8055004a17cc2fe84371e89009604184db026e05bc1898dc51e2e373c05b83e707ea1ab40d3802503c105be02a85730b963f4c7aa413780aa0d1c1d58137093e3c040e685ef0ae6172c7aa4137868a1e8c0198055068e0eac08c8289001a0cdc215832702ae03a409b83a30581055e864868100a2147c4158da11a02236402f81a113ad01560b78f590202055c20d817b004e0d2c02a417b85120364007811f064e1e8c1a2811b001a068433c87690ed61cbc37a8cb700ee02ca021c0430cf105be7ac810102ae106c193866b02de1e8c1a28141001a00cc144821311ba068433c87690ed61cbc37a8cb71b2201de26d8289013601dc032800100c609920b7cf5902ae009c1a5842c82d70084074845a82af10ac0ab415b81fe3ea433c41579eb2000c013c101004e00320a7c47d021e138c0894149820600dc09bc10502d201aa096d169000600340278194821b04dc007807300fe04b40ac80d9021a198c6c2812b1abd04de0078148825b003c86f807f000604b46c280e2825b05d4071410d801e053c096841b00e220ec001842908560364006916900fe01cc0448cb70e621aec09d8137015615ec0858f9f00ce056408684ed02660bc46a6414f801e203c6ed814980fe038e03980e2825b05cc28b8003001a003c0a4807f22d20364038883b083610ac0398089196e1cac39487650e7e1bf43bb91cf1fee0d4c6a38d5105e20bcc32f813302523dec7ee86e7025a34d48f7804a829305cc67b413981d21162034c3a700d1) (ReplayFast.packedGroup 6 0x340400680cf0a56014407c8047189e1dac37a8ae301b200d40994025809e0032005c63d004a10dc0188caf001618ca018c057007a18f401280270c52324426984a2804b18f4007800305120094067887700d1009600a863d004a00f414480650482067c006843718ae01741cb808100a2054c01890710d420f9c619405d804a00f4144863d00ca00540cf800d09b6026c02e4025800618f4144803d001e0194012841b001a015c00a80550c6618f446c40558032015408e405d8102014202ac0890032084c19a88dc804b0a2402a80250061016e68088d900e236840448982806318f401e800d002a0194019806909b6033c001806e804b136401283f31681009626c863d007a005421b809700ca00941938f6320e202ac26c800d001e20ac0388d0100c62d3c5cd806b015201443a88da11ee617742028149077625240184025807a18f403284d9001a025c00a800f08523404415806b004a419202ac06500b60a2431e803d001a015c00a807f050e01c4143800d10ee2f7c26c808100a216bc0738e4300aa018c13286f10ece309402e852b0201020641580631f9101fe02d82891c7e0a1c31e803d001a01c641581a10059016e144805b0c7a00f40068065002a01a426d80cf170a01be680806b813620ac0288063169d01a631e8065007a003402b806b1b4201a4056882a80d700f402b817480d3340441580bb11b1016e31e8032807b015c01e8f9f17a644da01ec057086e00f465a8b4308b2016c0144067813e0f3448c403d80ae10dc32b84db08ae00f443081110be214a429180b9063100f6033809d08ae195c01e8b950a95019e02b81d108ae414a02bc0571782451c8bf806f0cb60e64294803d00ce2514473871880cf02744d44057886e052c31e806702ee0a24080800300ca3404415863d0f4610dc02b80ad1b41015e006815b01fe0c9c37586f308b21bf435c865b01d223646d0808300be04ec0b9814500ad019e31e817705120034080851d002a10dc26d80cf174e096403283270156000c04d806700930144094807101b204cc0cb804880cf056c680404f81122362023c1a1105500fe2908100805b003c680400781da024a001c02d05123d640328069019a176402780af00a20a1c05e804705c6005400180e1000e41040b9803f00ce042c04a80b6807f02fc04682ed0216048a003cf5900d203342ec804f015e0a1c05e8047002a000c070805100ca00b402086eb0de61bf435c87430146023c3dd808501be01ac05a80068007011c17180bd1eb202bc14380510bb2013c0668065005a000c02086f30d7200fc0b9830500d200b47ac80cd0bb2013c1438065015e014405e80470006010437986b9007e05cc17183030cb641a201fcf69007e04ea001c2e3005a41040b980b705c600b47d2808d0de2042c3bc91d703ce000c006851f171e3c54330811a808f02f41438f590bb2013c066806900ca00b40408047002a030437886eb0de61de437b86b900fe0b3c8208173027604d405f810b048a3dac16381ab02be467a023c015010202f47ac80af050e01442ec804f051203340348065005a000c014800d016e3e9437886f30ef21ae43a180a3018e369c0618047034204840dd80228187000c00684fb110235f40d2818f03b6197c2158c931e1e0c346d140b7800600340a68147108602dc4404081817a3d64057828700a2176402780cd00d2020476580c301c201a401482fb0a25030e032802d01821bac37a86f70186046c0a682450c363dac0018143001a041c28f85e302a1030e37987430de21de4396802d077a000c014800d05f63c3c2df871f004602248a483df0242106c28a40c18a8e09b40018146810302f47ac8065005a020403f80290efa0aa43778040810302f414380af0bb2013c14480cd1eb201a401680e1010200fc0b3806780ce038a040c05100ca26b412384b7035a1bac08581ef0dfa019c003812101be231411a808480ff02f414385d9009e3d64032802d00fe0204079407f817a3d64057828700a217640668065005a0ef40018029001a0aa47878b7500820614375865f1ea201fa05ecf59050e176403480c0815f191405e8275019a3d6403280af0bb201a47ac80c18512043205fc0bf00be053205dc08920c9013e06682891eb20194016813d107602ec09f80c100a2000c00681a111020cc40278e4e81830a2441d806504ea02ba05dcf590176014432280bd8b5e1354034802901fa33da05dcf59051220ec066813d00ca02f405d8649059e036a05ec0b3045e000c00640a389a601a4144802d00ce0084085806b19de34fc22f408385d634b47b440699eb2003c143802905523d64032802d0006003403480af00a2020c0d088810146053419880b7809e0492051c02d1eb2000c006806900ca020c07f86eb0dee1bc43bc802905520a1c05780510342220419380a302da1a6428f824501a219dc7b5842f08620b8c8e280b71822054205bc51f05120224027871f0856031c2df90371ad1020e7ac802905520a24032828700d202bc02880a30d32000c006851f09c200b445d80bf048a3e943758f510dee19dc3618f6b085e10c407082e3024247147d98082815f000c006802d08a20e8c08080270a3a02a445d80bf011241247d240a983423eac07f40a380d23d64001800d050e00a4154802d014603bc0b88143015e))) (q (q (ReplayFast.packedGroup 5 0x1b5477083fd08763f340654011800a0e8c003803305121514587820118d20b42004c007000a45d489b4005800e000c0198d01001200141f04009800a005c0018289000e00cc005810101320144290800d0012033c00080650092068402c8063007626fa004c289020200140018007002e006c006800b01320144290807111b220ac00e85c103d600440068101004e002200ec003051220ac0018015001d005e3d180070f9a009c00688770066000c080800500a214841448065002a01240318b4f1a010046032800701d2008400f8459064e0d140ad800c801f001c0058113021e005c059400580060404003800f2112003428e800b0132191414485ab00663d540a9841b000a0364089810f02f6047c05981a100ca004408a8ecb002f32940844011937e1bac7a8917d1fda10bc09c40058022003c0a9841b000e19142d58f550066422400687a3000a0404144800b11b220ac6808da10cd6010c15b8327009a08d4053811d234a03a2008c5ab001e001c3228f550f4600cc039800b059e3b2c04b80e900c2053c12e804b0cd606d4688400f8b56005c1438017000e002c0028377020200440a7825d001e01b415480231d41003e144882b000e005c01988770c8a3d5408087cd004e0a24007401b800e002c050400f80c6003428e800709b2002c0328da1015a099c02986eb1ea241bc03c842f001d004626c800b0042003e08180110206003a00bc645000e00cc7aa800300ca005489b800d004e2364144805500b500160028531002e006c00e8289000e002c00182350c5e03ec8ea80cf06ce120c311833f234e0cdc0b5800d07fa053c12e80711c95001600386450512002c18a82350c5e00140678482804706a40938038801f00840524009824e0e22003c0031c1600ac0588289000620ac01482a90006002406780290536010437987431c16001c46c87a3005e00f4229400780060024067806300520a6c1448e0b118a010437586fd001e1bcc3a1800700a202140118031001a32d48dc81d50b7e01d401f8046806301c401840078012000c00786450b56062c0458007001a45347bb819080130a24063800880570a24001882a80130a240018cb1001216d4144800f000600a414d8d011c1620ac00a804f006e025c02086f30e8600bc22987a3008a003465a8bf90056240403d404f8512000c4158e0b00520a6c07c8ab9005f1e8c0974009801e000c039802f0012012e6808da100be2362023c0510de21de42c98d01030a07bc180403d808a2d0c0064035804203a40b58459066e019c01a400785b6001a01ac3cd020900c6198826b22461bcc3a1804a804b009403280270512) (ReplayFast.packedGroup 3 0x4c05981151d4e00d2009c0050746014418081ef0d6e1b9a000c0cf000e136c04d82890002019400580c900120034028851f005a20ac0d0807700c61bac3c488628023001c14480110026136c067809b0001004e002801100da00b400380330746086412582a90406004c22240118012001c019800507460044012801380a20a24004800d005a005c20d81310baa174c32b85bf11b2147c003800b0032084c087815d1b2206840f5805f004220041dd8012802f014446c8089003619ac06c80170165006e1098d91002f068465b8ff3189d0046004802d0512004400b8a1f085a195c003800b063a01f200bc0070016)) (q (ReplayFast.packedGroup 2 0x1941324001802a00041448009001e0362004c007006600b40048289000a00041d1805101f2002c00881b7001a147c335821302ba05046c8824500be01cc00991d101d200840b58c4108b1004e33082f12082058c6a6401181f2001c00580a105120024003800111b220ac031800507460144008800d005a) (q (ReplayFast.packedGroup 1 0x467a84d90f4600243158219039e1c4404880870771002600080050b6a173c003887719ea00341d180510a3e16fc01682890066011c41581a100c6) (ReplayFast.packedGroup 0 0x7ac8003000a0a24003800b0066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30039 : (runProg 6 (evenMask 217) (s30039,get4 s30039 0) p30039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h64 h79 h84 h96 h108 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u76 := (R u12 Z546 12)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4945,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5575,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1973,Z6468,Z1973,Z1973⟩,⟨(R u121 Z2963 121),Z7301,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),Z5204,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1346,Z5748,Z1346,Z1346⟩,⟨Z2243,Z6716,Z2243,Z2243⟩,⟨Z3353,(R (R Z7683 u108 108) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z565 12),Z5323,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5864,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2461,Z6903,Z2461,Z2461⟩,Z3593⟩,⟨⟨(R u96 Z800 96),Z5452,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1820,Z6204,Z1820,Z1820⟩,⟨Z2680,Z7088,Z2680,Z2680⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4969,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1125 u88 88),Z5670,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2053 u56 56),(R (R Z6526 u88 88) u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3034 57),(R (R Z7440 u88 88) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5234 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u12 Z1404 12),Z5777,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2259,Z6750,Z2259,Z2259⟩,⟨Z3427,Z7751,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z637 79),Z5366,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1703 65),(R Z5988 u88 88),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z6953,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩,⟨⟨Z882,Z5471,Z882,Z882⟩,⟨Z1836,Z6256,Z1836,Z1836⟩,⟨Z2761,Z7137,Z2761,Z2761⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5011 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R Z5697 u127 127),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u121 Z2123 121),Z6600,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7529 u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z486,Z5271,Z486,Z486⟩,⟨Z1484,Z5802,Z1484,Z1484⟩,⟨Z2342,Z6823,Z2342,Z2342⟩,⟨Z3472,(R Z7799 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z683,Z5390,Z683,Z683⟩,⟨Z1749,Z6056,Z1749,Z1749⟩,⟨(R (R Z2582 u54 54) u58 58),Z6996,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3712⟩,⟨⟨(R Z938 u20 20),Z5497,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1893,Z6324,Z1893,Z1893⟩,⟨Z2836,(R Z7167 u108 108),Z2836,Z2836⟩,Z4299⟩⟩,⟨⟨⟨Z268,Z5042,Z268,Z268⟩,⟨Z1290,Z5723,Z1290,Z1290⟩,⟨(R Z2188 u108 108),Z6664,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 Z3220 64),Z7596,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z548 12),Z5298,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1546 126),(R Z5837 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,Z6886,Z2401,Z2401⟩,⟨Z3545,(R (R Z7844 u108 108) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5414 u127 127),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1773,Z6136,Z1773,Z1773⟩,⟨Z2634,(R (R Z7032 u108 108) u116 116),Z2634,Z2634⟩,Z3775⟩,⟨⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5543,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6386 u108 108),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R (R Z7244 u88 88) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4691 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4950,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,Z5582,Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R Z6480 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7322,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z5212,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1365,Z5755,Z1365,Z1365⟩,⟨Z2247,(R Z6727 u108 108),Z2247,Z2247⟩,⟨Z3373,(R (R Z7708 u88 88) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z572 12),Z5333,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1659,Z5954,Z1659,Z1659⟩,⟨(R Z2476 u46 46),Z6910,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3606⟩,⟨⟨(R u1 Z823 1),Z5457,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1824,(R Z6218 u108 108),Z1824,Z1824⟩,⟨(R (R Z2691 u20 20) u56 56),Z7097,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4991,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),Z5674,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2070 120),Z6560,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z3058 121),(R Z7470 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z436,Z5254,Z436,Z436⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5782 u127 127),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2295,(R Z6760 u108 108),Z2295,Z2295⟩,⟨Z3439,(R Z7755 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R Z650 u69 69),Z5371,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1717,Z6008,Z1717,Z1717⟩,⟨(R u121 Z2542 121),Z6961,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3671⟩,⟨⟨(R u84 Z894 84),(R Z5480 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1842,Z6272,Z1842,Z1842⟩,⟨Z2770,Z7146,Z2770,Z2770⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5017,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5704 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6618,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7557 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),(R Z5276 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1497,(R Z5810 u127 127),Z1497,Z1497⟩,⟨Z2347,(R Z6844 u108 108),Z2347,Z2347⟩,⟨Z3501,(R Z7810 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z692,Z5398,Z692,Z692⟩,⟨Z1754,Z6080,Z1754,Z1754⟩,⟨Z2605,Z7003,Z2605,Z2605⟩,Z3718⟩,⟨⟨Z943,Z5504,Z943,Z943⟩,⟨Z1914,(R Z6336 u108 108),Z1914,Z1914⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z7192,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,Z4415⟩⟩,⟨⟨⟨Z291,Z5049,Z291,Z291⟩,⟨(R Z1312 u58 58),(R Z5731 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2198,Z6680,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7635 u88 88),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z552 12),Z5303,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5842 u127 127),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2409,(R Z6890 u88 88),Z2409,Z2409⟩,Z3550⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5423,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1790,(R Z6162 u116 116),Z1790,Z1790⟩,⟨Z2656,Z7048,Z2656,Z2656⟩,Z3782⟩,⟨⟨Z1025,(R Z5550 u127 127),Z1025,Z1025⟩,⟨Z1952,Z6404,Z1952,Z1952⟩,⟨(R u121 Z2951 121),Z7267,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4956,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,Z5658,Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z6504 u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z7375 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),Z5220,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,(R Z5767 u127 127),Z1389,Z1389⟩,⟨(R u12 Z2251 12),Z6738,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3380,(R (R (R Z7728 u88 88) u108 108) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z621 u15 15),Z5352,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u1 Z1672 1),Z5968,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6914,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3611⟩,⟨⟨(R u65 Z847 65),Z5462,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,(R Z6226 u116 116),Z1828,Z1828⟩,⟨(R (R Z2740 u54 54) u61 61),Z7112,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4998,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),Z5685,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z6580,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,Z7491,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z456 12),Z5260,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1447,Z5790,Z1447,Z1447⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6789 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3447,(R Z7763 u108 108),Z3447,Z3447⟩⟩,⟨⟨Z657,Z5377,Z657,Z657⟩,⟨Z1729,(R Z6022 u116 116),Z1729,Z1729⟩,⟨(R u121 Z2550 121),(R Z6978 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3679⟩,⟨⟨(R u84 Z902 84),(R Z5487 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1857,Z6292,Z1857,Z1857⟩,⟨(R u126 Z2807 126),(R Z7150 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4191⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5027,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u121 Z1271 121),Z5711,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6638 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R Z7578 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z503 12),(R Z5284 u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u126 Z1533 126),Z5821,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2384 126),Z6864,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3517,(R Z7823 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z699,Z5403,Z699,Z699⟩,⟨Z1758,Z6092,Z1758,Z1758⟩,⟨Z2611,Z7013,Z2611,Z2611⟩,Z3737⟩,⟨⟨Z958,Z5523,Z958,Z958⟩,⟨(R Z1922 u69 69),(R Z6344 u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R u120 (R Z2928 u88 88) 120) u128 128),(R Z7211 u108 108),(R (R u120 (R Z2928 u88 88) 120) u128 128),(R (R u120 (R Z2928 u88 88) 120) u128 128)⟩,Z4539⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5056 u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1322,Z5736,Z1322,Z1322⟩,⟨Z2230,(R (R Z6694 u108 108) u116 116),Z2230,Z2230⟩,⟨Z3322,(R Z7650 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u12 Z556 12),(R Z5309 u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5848,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2428,Z6894,Z2428,Z2428⟩,Z3568⟩,⟨⟨(R u79 Z754 79),Z5429,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1805,Z6180,Z1805,Z1805⟩,⟨(R Z2661 u116 116),Z7076,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3794⟩,⟨⟨Z1041,(R Z5558 u127 127),Z1041,Z1041⟩,⟨Z1961,Z6416,Z1961,Z1961⟩,⟨(R u121 Z2955 121),Z7278,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4962,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z5663,Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R (R Z6518 u88 88) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3030 57),(R Z7407 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z398 1),Z5227,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,Z5772,Z1393,Z1393⟩,⟨(R u12 Z2255 12),(R Z6744 u108 108),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3386,Z7742,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z629 79),Z5357,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1695 65),Z5976,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z6928 u108 108),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3642⟩,⟨⟨(R u65 Z854 65),Z5466,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1832,Z6240,Z1832,Z1832⟩,⟨Z2748,(R (R Z7126 u88 88) u116 116),Z2748,Z2748⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5003,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5692 u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2115 121),Z6590,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3091,(R Z7510 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z476,Z5264,Z476,Z476⟩,⟨(R (R Z1471 u30 30) u61 61),Z5796,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2330,(R Z6802 u108 108),Z2330,Z2330⟩,⟨Z3456,(R Z7787 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5382,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1741,Z6044,Z1741,Z1741⟩,⟨Z2563,(R Z6989 u88 88),Z2563,Z2563⟩,Z3696⟩,⟨⟨(R u84 Z906 84),Z5492,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6308 u88 88),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u126 Z2815 126),(R Z7156 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4271⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5037,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5716 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2183 u108 108),Z6652,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3208 126),Z7592,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z535,Z5293,Z535,Z535⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5830,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2391 126),(R Z6876 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3530,(R Z7833 u108 108),Z3530,Z3530⟩⟩,⟨⟨Z703,Z5408,Z703,Z703⟩,⟨Z1762,Z6114,Z1762,Z1762⟩,⟨Z2619,(R Z7025 u116 116),Z2619,Z2619⟩,Z3754⟩,⟨⟨(R u84 Z1004 84),Z5534,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1928,Z6368,Z1928,Z1928⟩,⟨(R u57 Z2940 57),(R Z7227 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4643⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5198,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1337,Z5741,Z1337,Z1337⟩,⟨(R Z2238 u108 108),(R Z6702 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3328,(R Z7674 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z561 12),Z5317,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u96 Z1635 96),(R Z5856 u127 127),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6898,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3574⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5446,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z6192 u88 88),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2665,(R Z7084 u88 88),Z2665,Z2665⟩,Z3801⟩,⟨⟨Z1054,Z5567,Z1054,Z1054⟩,⟨Z1966,Z6440,Z1966,Z1966⟩,⟨(R u121 Z2959 121),(R (R Z7288 u108 108) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4946,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5576 u127 127),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1974,Z6472,Z1974,Z1974⟩,⟨(R u121 Z2964 121),(R Z7303 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z337 7),Z5206,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R Z5749 u127 127),Z1358,Z1358⟩,⟨Z2244,Z6717,Z2244,Z2244⟩,⟨Z3357,(R Z7684 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z566 12),Z5325,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),(R Z5865 u127 127),(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨(R u64 Z2471 64),Z6905,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3594⟩,⟨⟨Z811,(R Z5453 u127 127),Z811,Z811⟩,⟨Z1821,Z6208,Z1821,Z1821⟩,⟨(R Z2687 u56 56),(R Z7091 u108 108),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4974,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1126 u88 88),(R Z5671 u127 127),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2055 u56 56),(R (R Z6528 u88 88) u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3046 121),(R Z7449 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),Z5247,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u12 Z1410 12),(R Z5778 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2260 12),(R Z6753 u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3428,(R Z7752 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u79 Z638 79),Z5367,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1704 65),Z5992,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),(R Z6955 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3658⟩,⟨⟨(R Z887 u20 20),(R Z5472 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1837,Z6260,Z1837,Z1837⟩,⟨Z2764,Z7140,Z2764,Z2764⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5014,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1235,Z5700,Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6602,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z7534,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),Z5272,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1487,Z5805,Z1487,Z1487⟩,⟨Z2344,(R Z6825 u108 108),Z2344,Z2344⟩,⟨Z3473,(R Z7801 u116 116),Z3473,Z3473⟩⟩,⟨⟨Z689,Z5395,Z689,Z689⟩,⟨Z1750,(R Z6060 u88 88),Z1750,Z1750⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6997 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3713⟩,⟨⟨(R Z940 u20 20),(R Z5498 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,Z6328,Z1894,Z1894⟩,⟨Z2839,(R (R Z7168 u108 108) u116 116),Z2839,Z2839⟩,Z4307⟩⟩,⟨⟨⟨Z269,Z5043,Z269,Z269⟩,⟨Z1302,(R Z5724 u127 127),Z1302,Z1302⟩,⟨Z2189,(R Z6668 u116 116),Z2189,Z2189⟩,⟨(R u64 Z3221 64),(R Z7601 u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z549 12),Z5299,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1553,Z5838,Z1553,Z1553⟩,⟨Z2402,Z6887,Z2402,Z2402⟩,⟨Z3546,(R Z7845 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5417 u127 127),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1787,Z6138,Z1787,Z1787⟩,⟨Z2637,(R Z7033 u108 108),Z2637,Z2637⟩,Z3776⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5544,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6390,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7246 u88 88) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4951 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1077,(R Z5583 u127 127),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z6484,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7337,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z5214,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1370,Z5759,Z1370,Z1370⟩,⟨Z2248,Z6731,Z2248,Z2248⟩,⟨Z3375,(R (R Z7714 u88 88) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z599,Z5335,Z599,Z599⟩,⟨(R u1 Z1663 1),Z5956,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,Z6911,Z2482,Z2482⟩,Z3608⟩,⟨⟨(R u65 Z840 65),Z5458,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,(R Z6220 u108 108),Z1825,Z1825⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7103 u108 108),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4992,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),Z5678,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2073 120),(R Z6562 u116 116),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3059 121),(R Z7475 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,Z5256,Z440,Z440⟩,⟨(R u96 Z1427 96),Z5784,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2310,(R Z6775 u108 108),Z2310,Z2310⟩,⟨Z3441,(R Z7757 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z652,(R Z5372 u127 127),Z652,Z652⟩,⟨Z1723,(R Z6014 u108 108),Z1723,Z1723⟩,⟨(R u121 Z2544 121),Z6965,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3674⟩,⟨⟨Z897,Z5481,Z897,Z897⟩,⟨Z1845,(R Z6280 u108 108),Z1845,Z1845⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7147,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3881⟩⟩,⟨⟨⟨Z141,Z5019,Z141,Z141⟩,⟨(R u121 Z1265 121),(R Z5707 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,(R Z6622 u116 116),Z2151,Z2151⟩,⟨(R u126 Z3197 126),(R Z7561 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z491,Z5278,Z491,Z491⟩,⟨Z1498,Z5812,Z1498,Z1498⟩,⟨(R u126 Z2377 126),Z6856,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3503,(R (R Z7813 u108 108) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z693,Z5399,Z693,Z693⟩,⟨Z1755,Z6084,Z1755,Z1755⟩,⟨(R Z2607 u116 116),(R Z7005 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3719⟩,⟨⟨(R u84 Z945 84),(R Z5505 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6338,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u120 Z2907 120),(R Z7198 u108 108),(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z4491⟩⟩,⟨⟨⟨Z293,(R Z5050 u127 127),Z293,Z293⟩,⟨(R (R Z1313 u30 30) u58 58),Z5732,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2207,(R Z6684 u116 116),Z2207,Z2207⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z7639 u88 88) u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 Z553 12),Z5305,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5843,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2412,Z6891,Z2412,Z2412⟩,Z3563⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5424,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1791,(R Z6164 u116 116),Z1791,Z1791⟩,⟨Z2657,(R Z7049 u108 108),Z2657,Z2657⟩,Z3783⟩,⟨⟨Z1027,Z5551,Z1027,Z1027⟩,⟨Z1954,(R Z6408 u88 88),Z1954,Z1954⟩,⟨(R u121 Z2952 121),Z7272,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4959,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5659,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z6508 u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R Z7388 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R Z5221 u127 127),Z387,Z387⟩,⟨Z1390,Z5768,Z1390,Z1390⟩,⟨(R u12 Z2252 12),Z6739,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3382,(R (R Z7729 u88 88) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z625 u15 15),Z5353,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u65 Z1689 65),Z5970,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6917,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3613⟩,⟨⟨(R u65 Z849 65),(R Z5463 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,(R Z6228 u116 116),Z1829,Z1829⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7114 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5000,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),(R Z5686 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z6584,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3088 64),(R Z7497 u108 108),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z459,Z5261,Z459,Z459⟩,⟨Z1461,Z5792,Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6791 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3451,(R (R Z7764 u108 108) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z663,Z5378,Z663,Z663⟩,⟨Z1731,(R Z6024 u116 116),Z1731,Z1731⟩,⟨(R u121 Z2551 121),(R Z6980 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3689⟩,⟨⟨(R u84 Z903 84),Z5488,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6300,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7151,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4197⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z5034,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u121 Z1274 121),Z5712,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6644,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z7588,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z519 u15 15),Z5286,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u126 Z1535 126),(R Z5822 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),(R Z6865 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,(R Z7825 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z700,Z5404,Z700,Z700⟩,⟨Z1759,(R Z6094 u116 116),Z1759,Z1759⟩,⟨(R Z2612 u116 116),(R Z7018 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3738⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5524,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6352,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),Z7217,(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128)⟩,Z4547⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5193,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1328,(R Z5737 u127 127),Z1328,Z1328⟩,⟨Z2235,(R (R Z6696 u108 108) u116 116),Z2235,Z2235⟩,⟨Z3325,Z7654,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z557 12),(R Z5312 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5849 u127 127),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u79 Z2431 79),Z6895,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3569⟩,⟨⟨Z758,(R Z5430 u127 127),Z758,Z758⟩,⟨(R (R Z1813 u67 67) u103 103),Z6184,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R Z2662 u116 116),(R Z7078 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3795⟩,⟨⟨Z1044,Z5562,Z1044,Z1044⟩,⟨Z1962,Z6424,Z1962,Z1962⟩,⟨(R u121 Z2956 121),(R Z7279 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4964,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z5665,Z1108,Z1108⟩,⟨Z2030,(R (R Z6520 u88 88) u108 108),Z2030,Z2030⟩,⟨(R u57 Z3031 57),Z7411,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z405 1),Z5230,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1394,(R Z5773 u127 127),Z1394,Z1394⟩,⟨Z2256,Z6745,Z2256,Z2256⟩,⟨Z3388,Z7743,Z3388,Z3388⟩⟩,⟨⟨Z631,Z5361,Z631,Z631⟩,⟨(R u65 Z1698 65),Z5980,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R Z6942 u108 108),Z2507,Z2507⟩,Z3645⟩,⟨⟨(R u65 Z856 65),Z5467,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,Z6244,Z1833,Z1833⟩,⟨Z2749,Z7129,Z2749,Z2749⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5005,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z5693,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨(R u121 Z2117 121),Z6592,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3095 u58 58),(R (R Z7518 u88 88) u108 108),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z483,Z5266,Z483,Z483⟩,⟨(R (R Z1472 u30 30) u61 61),Z5798,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2332,Z6808,Z2332,Z2332⟩,⟨Z3458,(R Z7791 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5383,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1743,Z6048,Z1743,Z1743⟩,⟨Z2564,(R (R Z6990 u88 88) u116 116),Z2564,Z2564⟩,Z3707⟩,⟨⟨Z910,(R Z5493 u127 127),Z910,Z910⟩,⟨Z1871,Z6314,Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z7158,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4275⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5038,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1280 121),Z5718,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2185 u108 108),Z6656,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3209 126),(R Z7593 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z538 79),Z5294,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5831 u127 127),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u126 Z2393 126),(R (R Z6879 u108 108) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3531,(R Z7837 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z704,Z5410,Z704,Z704⟩,⟨Z1763,Z6122,Z1763,Z1763⟩,⟨Z2620,Z7026,Z2620,Z2620⟩,Z3756⟩,⟨⟨(R u84 Z1010 84),Z5537,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1931,Z6370,Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z7232,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4667⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5201,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1339,(R Z5742 u127 127),Z1339,Z1339⟩,⟨(R Z2239 u108 108),(R Z6704 u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3337,Z7675,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z562 12),Z5320,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u96 Z1638 96),Z5858,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2454,(R Z6899 u116 116),Z2454,Z2454⟩,Z3575⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5447,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6196,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2668,Z7085,Z2668,Z2668⟩,Z3803⟩,⟨⟨Z1056,Z5570,Z1056,Z1056⟩,⟨Z1968,(R Z6452 u88 88),Z1968,Z1968⟩,⟨(R u121 Z2960 121),(R Z7289 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4936 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4947,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1074 u69 69),Z5579,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1975,Z6476,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7304,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5207 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1363,(R Z5752 u127 127),Z1363,Z1363⟩,⟨Z2245,Z6719,Z2245,Z2245⟩,⟨Z3359,(R (R Z7693 u88 88) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z568 12),(R Z5326 u127 127),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),(R Z5868 u127 127),(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨Z2472,(R Z6906 u88 88),Z2472,Z2472⟩,Z3595⟩,⟨⟨(R u1 Z814 1),Z5454,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z6212,Z1822,Z1822⟩,⟨(R (R Z2688 u20 20) u56 56),Z7092,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4977,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,Z5672,Z1127,Z1127⟩,⟨Z2067,(R Z6532 u88 88),Z2067,Z2067⟩,⟨(R u121 Z3047 121),(R Z7457 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z427 65),Z5248,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1421 96),Z5779,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u12 Z2261 12),Z6754,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3433,Z7753,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z641 79),Z5368,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1706,Z5996,Z1706,Z1706⟩,⟨(R u121 Z2538 121),Z6956,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3661⟩,⟨⟨(R u84 Z891 84),Z5474,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1838,Z6264,Z1838,Z1838⟩,⟨Z2766,(R Z7141 u108 108),Z2766,Z2766⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5015,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5701 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z6604,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7548 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),Z5273,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1495,(R Z5806 u127 127),Z1495,Z1495⟩,⟨Z2345,(R Z6827 u116 116),Z2345,Z2345⟩,⟨Z3491,(R Z7806 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z690,(R Z5396 u127 127),Z690,Z690⟩,⟨Z1752,Z6068,Z1752,Z1752⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6999 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3715⟩,⟨⟨(R Z941 u20 20),Z5501,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1902,Z6332,Z1902,Z1902⟩,⟨(R Z2848 u56 56),(R Z7184 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4363⟩⟩,⟨⟨⟨Z270,Z5045,Z270,Z270⟩,⟨(R (R Z1310 u30 30) u58 58),Z5727,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2194,Z6672,Z2194,Z2194⟩,⟨Z3231,(R Z7608 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u12 Z550 12),Z5301,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1564,Z5839,Z1564,Z1564⟩,⟨Z2404,Z6888,Z2404,Z2404⟩,⟨Z3547,(R (R Z7849 u108 108) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5419,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1788,(R Z6154 u108 108),Z1788,Z1788⟩,⟨Z2651,Z7038,Z2651,Z2651⟩,Z3778⟩,⟨⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5546,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6392,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),(R Z7253 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4731 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4954,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,(R Z5586 u127 127),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6492,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R Z7339 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),Z5217,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,(R Z5760 u127 127),Z1384,Z1384⟩,⟨(R u12 Z2249 12),Z6732,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3376,(R (R Z7719 u88 88) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z609,Z5338,Z609,Z609⟩,⟨(R u1 Z1666 1),Z5958,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2484,Z6912,Z2484,Z2484⟩,Z3609⟩,⟨⟨(R u65 Z843 65),Z5459,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1826,Z6222,Z1826,Z1826⟩,⟨Z2719,(R Z7107 u88 88),Z2719,Z2719⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4994,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R Z5679 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6572,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u121 Z3060 121),(R Z7479 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z452 12),(R Z5257 u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5785 u127 127),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6777 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3443,(R Z7759 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z653,Z5375,Z653,Z653⟩,⟨Z1724,(R Z6016 u108 108),Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z6974,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3675⟩,⟨⟨Z899,Z5484,Z899,Z899⟩,⟨Z1848,Z6284,Z1848,Z1848⟩,⟨(R u126 Z2803 126),(R Z7148 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4113⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5020 u127 127),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u121 Z1268 121),Z5708,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6632,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z7568,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z492 u76 76),Z5279,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1499,(R Z5816 u127 127),Z1499,Z1499⟩,⟨(R u126 Z2380 126),(R Z6859 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3505,(R Z7815 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z695,Z5401,Z695,Z695⟩,⟨Z1756,(R Z6086 u108 108),Z1756,Z1756⟩,⟨(R Z2608 u116 116),Z7006,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3733⟩,⟨⟨(R u84 Z947 84),(R Z5508 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6340,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7203,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,(R Z4509 u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5052,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5733,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2212,(R Z6690 u108 108),Z2212,Z2212⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z7641 u88 88) u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z554 12),(R Z5306 u127 127),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R Z1579 u15 15),Z5845,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2413,Z6892,Z2413,Z2413⟩,Z3564⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5426,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1794,Z6172,Z1794,Z1794⟩,⟨Z2658,Z7053,Z2658,Z2658⟩,Z3784⟩,⟨⟨Z1030,Z5552,Z1030,Z1030⟩,⟨Z1955,Z6410,Z1955,Z1955⟩,⟨(R u121 Z2953 121),(R Z7274 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4960,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5661,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z6512 u88 88),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R Z7392 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),Z5223,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,Z5769,Z1391,Z1391⟩,⟨Z2253,Z6741,Z2253,Z2253⟩,⟨Z3384,(R Z7737 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z626 79),Z5354,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u65 Z1692 65),Z5972,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2504 u128 128),Z6920,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3620⟩,⟨⟨(R u65 Z851 65),Z5464,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1830,Z6232,Z1830,Z1830⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7118 u88 88),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5001 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),Z5687,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R Z6586 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3089 64),(R Z7501 u88 88),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z472,Z5262,Z472,Z472⟩,⟨(R (R Z1469 u30 30) u61 61),Z5794,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2323,Z6794,Z2323,Z2323⟩,⟨Z3452,(R Z7765 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5380,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1738,Z6036,Z1738,Z1738⟩,⟨Z2556,(R Z6984 u88 88),Z2556,Z2556⟩,Z3690⟩,⟨⟨(R u84 Z904 84),Z5489,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1867 u116 116),Z6304,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7154 u108 108),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5035 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),Z5713,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R Z6646 u116 116),Z2171,Z2171⟩,⟨(R u126 Z3206 126),Z7589,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u79 Z531 79),Z5290,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u126 Z1536 126),Z5826,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2388 126),(R Z6867 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,(R (R Z7828 u108 108) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z701,Z5406,Z701,Z701⟩,⟨Z1760,Z6102,Z1760,Z1760⟩,⟨Z2613,(R Z7023 u108 108),Z2613,Z2613⟩,Z3739⟩,⟨⟨(R u84 Z998 84),Z5530,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1924,Z6356,Z1924,Z1924⟩,⟨(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),(R Z7223 u108 108),(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128)⟩,Z4583⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5196,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1331,Z5738,Z1331,Z1331⟩,⟨(R Z2236 u108 108),(R Z6698 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3326,(R Z7663 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z559 12),Z5315,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u79 Z1591 79),(R Z5852 u127 127),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u79 Z2434 79),Z6896,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3570⟩,⟨⟨(R u12 Z769 12),Z5443,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6188,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R Z2663 u116 116),Z7079,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3799⟩,⟨⟨Z1046,Z5564,Z1046,Z1046⟩,⟨Z1963,Z6428,Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z7280,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4965 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1123 u88 88),Z5666,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2041,(R Z6522 u88 88),Z2041,Z2041⟩,⟨(R u57 Z3032 57),Z7413,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z415 65),Z5231,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u12 Z1397 12),Z5774,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2257 12),Z6748,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3390,(R Z7746 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z632,(R Z5362 u127 127),Z632,Z632⟩,⟨(R u65 Z1700 65),Z5984,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z6947,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨Z859,Z5468,Z859,Z859⟩,⟨Z1834,Z6248,Z1834,Z1834⟩,⟨Z2757,(R Z7133 u108 108),Z2757,Z2757⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5006,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5694,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2119 121),(R Z6594 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R Z7520 u88 88) u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z484,(R Z5267 u127 127),Z484,Z484⟩,⟨Z1475,Z5800,Z1475,Z1475⟩,⟨Z2336,(R Z6818 u88 88),Z2336,Z2336⟩,⟨Z3470,(R (R Z7792 u108 108) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z679,Z5388,Z679,Z679⟩,⟨Z1744,Z6052,Z1744,Z1744⟩,⟨Z2576,Z6993,Z2576,Z2576⟩,Z3708⟩,⟨⟨Z915,Z5494,Z915,Z915⟩,⟨Z1879,Z6316,Z1879,Z1879⟩,⟨(R u126 Z2818 126),(R Z7159 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4283⟩⟩,⟨⟨⟨Z247,Z5040,Z247,Z247⟩,⟨Z1282,Z5719,Z1282,Z1282⟩,⟨(R Z2186 u108 108),(R Z6658 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7594,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5296,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u126 Z1544 126),Z5833,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2394 126),Z6884,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3533,(R Z7839 u108 108),Z3533,Z3533⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5411 u127 127),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1764,(R Z6126 u88 88),Z1764,Z1764⟩,⟨Z2623,(R Z7027 u108 108),Z2623,Z2623⟩,Z3762⟩,⟨⟨(R (R u84 Z1017 84) u88 88),Z5540,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1937,Z6378,Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z7234 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5202,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1340,Z5745,Z1340,Z1340⟩,⟨(R Z2240 u108 108),Z6708,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3351,(R Z7678 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z563 12),Z5321,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u96 Z1644 96),(R Z5859 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2459,Z6900,Z2459,Z2459⟩,Z3589⟩,⟨⟨(R u79 Z788 79),Z5448,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1818,Z6200,Z1818,Z1818⟩,⟨Z2669,Z7086,Z2669,Z2669⟩,Z3805⟩,⟨⟨Z1058,(R Z5571 u127 127),Z1058,Z1058⟩,⟨Z1971,Z6456,Z1971,Z1971⟩,⟨(R u121 Z2961 121),Z7294,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4948,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5580 u127 127),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1976,(R Z6478 u108 108),Z1976,Z1976⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7305 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z5210,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1364,Z5754,Z1364,Z1364⟩,⟨(R u12 Z2246 12),(R Z6720 u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3372,(R (R Z7695 u88 88) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z569 12),Z5330,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),(R Z5871 u127 127),(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u64 Z2474 64),Z6909,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3596⟩,⟨⟨(R u1 Z817 1),Z5456,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,Z6216,Z1823,Z1823⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7093 u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4978 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1128 u88 88),Z5673,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u120 Z2068 120),(R Z6554 u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z3048 121),(R Z7464 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),Z5252,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1422 84),Z5781,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u12 Z2262 12),Z6757,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3437,Z7754,Z3437,Z3437⟩⟩,⟨⟨Z644,Z5369,Z644,Z644⟩,⟨Z1712,Z6004,Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R Z6957 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨(R u84 Z892 84),Z5479,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1839,Z6268,Z1839,Z1839⟩,⟨Z2767,Z7142,Z2767,Z2767⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5016,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1242 57),Z5703,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z6614 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7553 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z489 u76 76),Z5275,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1496,Z5809,Z1496,Z1496⟩,⟨Z2346,(R (R Z6835 u88 88) u108 108),Z2346,Z2346⟩,⟨Z3498,(R Z7808 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z691,Z5397,Z691,Z691⟩,⟨Z1753,Z6076,Z1753,Z1753⟩,⟨Z2596,Z7001,Z2596,Z2596⟩,Z3716⟩,⟨⟨(R Z942 u20 20),(R Z5502 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1905,(R Z6334 u108 108),Z1905,Z1905⟩,⟨(R u120 Z2852 120),(R Z7191 u88 88),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4407⟩⟩,⟨⟨⟨Z290,(R Z5046 u127 127),Z290,Z290⟩,⟨(R (R Z1311 u30 30) u58 58),Z5730,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2196,(R Z6674 u108 108),Z2196,Z2196⟩,⟨(R Z3237 u61 61),(R Z7623 u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u12 Z551 12),(R Z5302 u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1566,Z5841,Z1566,Z1566⟩,⟨Z2407,Z6889,Z2407,Z2407⟩,Z3548⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5422,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1789,(R Z6156 u108 108),Z1789,Z1789⟩,⟨Z2652,Z7043,Z2652,Z2652⟩,Z3780⟩,⟨⟨Z1023,Z5549,Z1023,Z1023⟩,⟨Z1951,(R Z6394 u116 116),Z1951,Z1951⟩,⟨(R u121 Z2950 121),Z7266,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4955,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1082,Z5653,Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z6500 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),(R Z7360 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z343 7),Z5218,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1388,Z5766,Z1388,Z1388⟩,⟨Z2250,Z6733,Z2250,Z2250⟩,⟨Z3378,(R (R Z7727 u88 88) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z620 u15 15),(R Z5339 u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u1 Z1668 1),Z5964,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2495,(R Z6913 u108 108),Z2495,Z2495⟩,Z3610⟩,⟨⟨(R u65 Z845 65),Z5460,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,Z6224,Z1827,Z1827⟩,⟨Z2735,Z7108,Z2735,Z2735⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4996,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),Z5680,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z6576,Z2083,Z2083⟩,⟨(R Z3069 u127 127),(R (R Z7484 u108 108) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u12 Z453 12),Z5258,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5788 u127 127),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6783,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,(R Z7761 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z654,Z5376,Z654,Z654⟩,⟨Z1726,Z6020,Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z6976,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3677⟩,⟨⟨(R u84 Z901 84),Z5486,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1851,(R Z6288 u116 116),Z1851,Z1851⟩,⟨(R u126 Z2806 126),Z7149,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4115⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5021,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u121 Z1270 121),Z5710,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6636,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3199 126),Z7572,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z493,Z5283,Z493,Z493⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5817,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u126 Z2382 126),(R Z6861 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3506,(R Z7819 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z696,(R Z5402 u127 127),Z696,Z696⟩,⟨Z1757,Z6090,Z1757,Z1757⟩,⟨(R Z2610 u116 116),(R Z7012 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3735⟩,⟨⟨(R u84 Z952 84),Z5521,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z6342 u116 116),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),(R Z7204 u88 88),(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128)⟩,Z4531⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5053 u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1317,Z5734,Z1317,Z1317⟩,⟨Z2213,(R Z6692 u108 108),Z2213,Z2213⟩,⟨Z3318,(R Z7648 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z555 12),Z5308,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u96 Z1580 96),(R Z5846 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2423 u15 15),Z6893,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3566⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5427,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1799,Z6176,Z1799,Z1799⟩,⟨(R Z2660 u116 116),(R Z7064 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3793⟩,⟨⟨Z1032,Z5557,Z1032,Z1032⟩,⟨Z1957,Z6412,Z1957,Z1957⟩,⟨(R u121 Z2954 121),Z7275,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4961,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5662 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z6516 u88 88),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3029 57),(R (R Z7393 u108 108) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),Z5224,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,Z5770,Z1392,Z1392⟩,⟨Z2254,Z6742,Z2254,Z2254⟩,⟨Z3385,(R Z7739 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z628 79),Z5356,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6926,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3635⟩,⟨⟨(R u65 Z853 65),Z5465,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,Z6236,Z1831,Z1831⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7124 u88 88) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5002,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),Z5691,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),(R Z6588 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z3090 64),(R Z7508 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z473,Z5263,Z473,Z473⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5795 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2326,(R Z6795 u88 88),Z2326,Z2326⟩,⟨Z3454,(R Z7768 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5381 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1740,Z6040,Z1740,Z1740⟩,⟨Z2560,(R (R Z6988 u88 88) u108 108),Z2560,Z2560⟩,Z3691⟩,⟨⟨(R u84 Z905 84),Z5490,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6306 u88 88),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7155,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5036,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),Z5715,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,(R Z6648 u116 116),Z2180,Z2180⟩,⟨(R u126 Z3207 126),Z7590,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u79 Z532 79),Z5292,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5827 u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u126 Z2390 126),(R Z6874 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3527,(R Z7829 u108 108),Z3527,Z3527⟩⟩,⟨⟨Z702,(R Z5407 u127 127),Z702,Z702⟩,⟨Z1761,Z6108,Z1761,Z1761⟩,⟨Z2616,Z7024,Z2616,Z2616⟩,Z3741⟩,⟨⟨(R u84 Z999 84),(R Z5531 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1925,(R Z6360 u88 88),Z1925,Z1925⟩,⟨(R u57 Z2939 57),(R Z7225 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4641⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5197,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1336,Z5739,Z1336,Z1336⟩,⟨(R Z2237 u108 108),(R Z6700 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3327,(R Z7669 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u12 Z560 12),Z5316,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u96 Z1633 96),Z5855,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u79 Z2440 79),(R Z6897 u108 108),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3572⟩,⟨⟨(R u12 Z771 12),Z5444,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1815 u67 67),(R Z6190 u88 88),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2664 u116 116),Z7083,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3800⟩,⟨⟨Z1049,(R Z5565 u127 127),Z1049,Z1049⟩,⟨Z1965,(R Z6434 u108 108),Z1965,Z1965⟩,⟨(R u121 Z2958 121),(R Z7283 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4933⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4967,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1124 u88 88),Z5668,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2052,(R Z6524 u88 88),Z2052,Z2052⟩,⟨(R u57 Z3033 57),Z7428,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),Z5233,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1398,Z5775,Z1398,Z1398⟩,⟨(R u12 Z2258 12),Z6749,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3425,(R Z7750 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z635,Z5363,Z635,Z635⟩,⟨(R u65 Z1701 65),(R Z5986 u88 88),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),Z6952,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩,⟨⟨Z864,Z5469,Z864,Z864⟩,⟨Z1835,(R Z6252 u88 88),Z1835,Z1835⟩,⟨Z2758,(R Z7135 u116 116),Z2758,Z2758⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5010,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5696,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2121 121),(R Z6596 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7526,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z485,Z5270,Z485,Z485⟩,⟨Z1481,(R Z5801 u127 127),Z1481,Z1481⟩,⟨Z2339,Z6822,Z2339,Z2339⟩,⟨Z3471,Z7798,Z3471,Z3471⟩⟩,⟨⟨Z680,(R Z5389 u127 127),Z680,Z680⟩,⟨Z1746,Z6054,Z1746,Z1746⟩,⟨(R (R Z2581 u54 54) u58 58),Z6995,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3710⟩,⟨⟨Z917,Z5495,Z917,Z917⟩,⟨Z1885,Z6318,Z1885,Z1885⟩,⟨Z2825,(R Z7163 u108 108),Z2825,Z2825⟩,Z4291⟩⟩,⟨⟨⟨Z267,(R Z5041 u127 127),Z267,Z267⟩,⟨Z1288,Z5720,Z1288,Z1288⟩,⟨Z2187,(R Z6660 u108 108),Z2187,Z2187⟩,⟨(R u64 Z3219 64),(R Z7595 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z547 12),(R Z5297 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1545 126),(R Z5834 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2396,Z6885,Z2396,Z2396⟩,⟨Z3534,(R Z7843 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5413,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1765,(R Z6128 u88 88),Z1765,Z1765⟩,⟨Z2632,(R Z7031 u108 108),Z2632,Z2632⟩,Z3763⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z5541 u127 127),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6384,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R Z7241 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4687⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5203,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R Z5746 u127 127),Z1341,Z1341⟩,⟨Z2241,Z6713,Z2241,Z2241⟩,⟨Z3352,(R Z7682 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z564 12),Z5322,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z5862 u127 127),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u64 Z2460 64),Z6902,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3591⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5450,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1819,Z6202,Z1819,Z1819⟩,⟨Z2674,Z7087,Z2674,Z2674⟩,Z3806⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5572,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1972,Z6460,Z1972,Z1972⟩,⟨(R u121 Z2962 121),(R Z7296 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4942⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30039 ok30039)
