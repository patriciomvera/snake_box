import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s34363 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128653330300956) (lf 155653) (lf 155653)) (node (lf 3288670247) (lf 918833288486420532) (lf 3288670247) (lf 3288670247)) (node (lf 1062962225558880396) (lf 8486457149184428113996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056371) (lf 1130534362313244752) (lf 2056371) (lf 2056371))) (node (node (lf 112161729912964) (lf 810740299956912168) (lf 112161729912964) (lf 112161729912964)) (node (lf 1062946280693858444) (lf 12214796342) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709622509781) (lf 1053959969005453398) (lf 123709622509781) (lf 123709622509781)) (lf 3277077)) (node (node (lf 118209782145171) (lf 8855473075661373751336) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 8633995063081749282874) (lf 34638307581975) (lf 34638307581975)) (node (lf 1603338648727339044) (lf 1130531058946473992) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3514795)) (node (node (lf 10625612834976808796176) (lf 1008900880974168108) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161584323) (lf 1026926276210622528) (lf 14161584323) (lf 14161584323)) (node (lf 9224435015574619766954) (lf 1130512368859136032) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 6641584557038233780252))) (node (node (node (lf 106663500726404) (lf 8486457122796149047324) (lf 106663500726404) (lf 106663500726404)) (node (lf 97318121824421) (lf 1026919677798596660) (lf 97318121824421) (lf 97318121824421)) (node (lf 101553901350691461298487312) (lf 8486529206778466173004) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798679) (lf 8781695091172493295628) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957257) (lf 8855274917277769089064) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672337) (lf 954863185017077814) (lf 62125695672337) (lf 62125695672337)) (node (lf 794709) (lf 1080992560946430042) (lf 794709) (lf 794709)) (lf 3309863)) (node (node (lf 118757994446984) (lf 810742498980167724) (lf 118757994446984) (lf 118757994446984)) (node (lf 8120623157) (lf 1053944575440011322) (lf 8120623157) (lf 8120623157)) (node (lf 57731273252903) (lf 1130525561656688652) (lf 57731273252903) (lf 57731273252903)) (lf 3375473)) (node (node (lf 11476983971) (lf 1035922480751755308) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 131955086458956) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826572574823) (lf 1130511269750145062) (lf 69826572574823) (lf 69826572574823)) (lf 8486276978811053899804))) (node (node (node (lf 13221601413) (lf 8634085118581622439964) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 1053941276905127988) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134419) (lf 1053958868151517268) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563509310) (lf 8191327239711350259754) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013756563) (lf 123156577386536) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607917) (lf 8634085132875273601078) (lf 132504104607917) (lf 132504104607917)) (node (lf 15034212566) (lf 1080987063925211232) (lf 15034212566) (lf 15034212566)) (lf 3391797)) (node (node (lf 102265051635858) (lf 8633913990591875072044) (lf 102265051635858) (lf 102265051635858)) (node (lf 1126004372998078618) (lf 8265060184905422045248) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076843046387410583718) (lf 1130491477466808342) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3416479)) (node (node (lf 99517145063557) (lf 819754096281436212) (lf 99517145063557) (lf 99517145063557)) (node (lf 15436669122) (lf 128657222615126) (lf 15436669122) (lf 15436669122)) (node (lf 62129856716849) (lf 1130507971886301232) (lf 62129856716849) (lf 62129856716849)) (lf 7896026204447548293148))) (node (node (node (lf 106507) (lf 8486276985408123666472) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 864791190053584950) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151174) (lf 1053958869493825620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260681) (lf 8191327260602071187536) (lf 3260681) (lf 3260681))) (node (node (lf 14295408773) (lf 954855488435683368) (lf 14295408773) (lf 14295408773)) (node (lf 12550824099) (lf 7822284280641524072506) (lf 12550824099) (lf 12550824099)) (node (lf 123709555343520) (lf 1130485978969063432) (lf 123709555343520) (lf 123709555343520)) (lf 3227975)) (node (node (lf 87971467575436) (lf 126455380754476) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362592289) (lf 8634040102376557953088) (lf 4362592289) (lf 4362592289)) (node (lf 132506789404841) (lf 1130496975293464602) (lf 132506789404841) (lf 132506789404841)) (lf 94566456066055)) (node (node (lf 10847144904496058220550) (lf 112162266251316) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128656552321218) (lf 15033417824) (lf 128656552321218) (lf 128656552321218)) (node (lf 974947) (lf 1130534361105285182) (lf 974947) (lf 974947)) (lf 7822284264148849655836)))) (node (node (node (node (lf 548871) (lf 7822338307344378200092) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 8486457135990288580660) (lf 7046766631) (lf 7046766631)) (node (lf 6376005711) (lf 954875279644983372) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 1130531064717836382) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 139271) (lf 7527091329569755938856) (lf 139271) (lf 139271)) (node (lf 1958065) (lf 918834385582129206) (lf 1958065) (lf 1958065)) (node (lf 123159866687700) (lf 1053965465221333082) (lf 123159866687700) (lf 123159866687700)) (lf 3277079)) (node (node (lf 14563860629) (lf 1080956277599633448) (lf 14563860629) (lf 14563860629)) (node (lf 100617327796375) (lf 1008908577555562554) (lf 100617327796375) (lf 100617327796375)) (node (lf 125909316706469) (lf 1130488178260787212) (lf 125909316706469) (lf 125909316706469)) (lf 3457381)) (node (node (lf 12953329821) (lf 94566053789740) (lf 12953329821) (lf 12953329821)) (node (lf 15235342531) (lf 1035933475868033088) (lf 15235342531) (lf 15235342531)) (node (lf 15906726093) (lf 1130534359092019232) (lf 15906726093) (lf 15906726093)) (lf 7527028272577902870556))) (node (node (node (lf 2483101701) (lf 954848891365916700) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289447) (lf 98964100300852) (lf 128104984289447) (lf 128104984289447)) (node (lf 15034097868) (lf 8855473095452583051340) (lf 15034097868) (lf 15034097868)) (node (lf 16577650871) (lf 8781695096670051434518) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 7822284270745919422504) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333661736) (lf 8634040096878999814198) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 696349) (lf 131949851967578) (lf 696349) (lf 696349)) (lf 3260715)) (node (node (lf 50029725442067) (lf 7822239236948668891180) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362510377) (lf 116561118134336) (lf 4362510377) (lf 4362510377)) (node (lf 61029808136231) (lf 1130485979774369812) (lf 61029808136231) (lf 61029808136231)) (lf 3482023)) (node (node (lf 55528357437477) (lf 1080958477025542188) (lf 55528357437477) (lf 55528357437477)) (node (lf 954875284410613892) (lf 14227816532) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438324303) (lf 1130525563401519142) (lf 69826438324303) (lf 69826438324303)) (lf 7084360458003596869660))) (node (node (node (lf 7231862348606289805445) (lf 8855464061865049227292) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994736881380184383498) (lf 102266795671606) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12544182333624451366932) (lf 8412724220483030745172) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195139) (lf 8560262124484747264048) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 11275272232) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 8634103147273783115830) (lf 3691421747) (lf 3691421747)) (node (lf 1843297) (lf 8855491124144743727206) (lf 1843297) (lf 1843297)) (lf 3391803)) (node (node (lf 18143888236557) (lf 7896071249239915102252) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956091) (lf 7896161332227578953792) (lf 69823350956091) (lf 69823350956091)) (node (lf 62129454243941) (lf 1130500273559961622) (lf 62129454243941) (lf 62129454243941)) (lf 3441023)) (node (node (lf 125906229502117) (lf 8633913994989921583156) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 15033172058) (lf 1663051) (lf 1663051)) (node (lf 1657386792661942320) (lf 1130517867491098672) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 8633895967397272535068))) (node (node (node (lf 1155085) (lf 774711503340535848) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 8855301946572114755638) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 122609976533143) (lf 1008923970718351446) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195149) (lf 8781650096957661364312) (lf 3195149) (lf 3195149))) (node (node (lf 117110136348821) (lf 963862687690440744) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557072917) (lf 8486367067296275890234) (lf 3557072917) (lf 3557072917)) (node (lf 7181492323) (lf 1130494775062216712) (lf 7181492323) (lf 7181492323)) (lf 3260747)) (node (node (lf 2214846487) (lf 11543756844) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 1008911876090445888) (lf 106115691323553) (lf 106115691323553)) (node (lf 1080992019110461608) (lf 1130512368456482842) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 918836583665713159)) (node (node (lf 127004935774371) (lf 123157382692916) (lf 127004935774371) (lf 127004935774371)) (node (lf 1679437) (lf 15301853284) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 1130534361507938372) (lf 811059) (lf 811059)) (lf 8412580074508629049372)))) (node (node (node (node (lf 548899) (lf 8486421093999130017820) (lf 548899) (lf 548899)) (node (lf 57727649128485) (lf 954862085505450036) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731147) (lf 1035940071327088716) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 6493992579054663139336) (lf 2023543) (lf 2023543))) (node (node (lf 647199) (lf 8264961092519480180776) (lf 647199) (lf 647199)) (node (lf 1564839) (lf 918834387998048310) (lf 1564839) (lf 1564839)) (node (lf 6107521051) (lf 1035953265466703962) (lf 6107521051) (lf 6107521051)) (lf 3277083)) (node (node (lf 10805747849) (lf 6862999537914772619308) (lf 10805747849) (lf 10805747849)) (node (lf 855784546461073558) (lf 102262635184186) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003074085041039229124) (lf 1130496974353940492) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457383)) (node (node (lf 123158188531868) (lf 8634085127377715462188) (lf 123158188531868) (lf 123158188531868)) (node (lf 1613893) (lf 1080969471739166784) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 1130507971080994852) (lf 16175177901) (lf 16175177901)) (lf 8412471988117571960860))) (node (node (node (lf 4630618117) (lf 1008892084881145884) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 8634085131775761973300) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839167571) (lf 8265105231896812109908) (lf 5839167571) (lf 5839167571)) (node (lf 2056427) (lf 6494001601647080685604) (lf 2056427) (lf 2056427))) (node (node (lf 3422773267) (lf 8412580081105698816040) (lf 3422773267) (lf 3422773267)) (node (lf 11879686313) (lf 1026920777310224438) (lf 11879686313) (lf 11879686313)) (node (lf 69825498701915) (lf 1026943868799320160) (lf 69825498701915) (lf 69825498701915)) (lf 3440941)) (node (node (lf 85232590831888008332066826) (lf 8633895976193365557292) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1405158271735988264) (lf 125357211287616) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 131407277777063) (lf 1130496974890811412) (lf 131407277777063) (lf 131407277777063)) (lf 3252619)) (node (node (lf 99517145063587) (lf 7527091336166825705524) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 128657088397396) (lf 1630279) (lf 1630279)) (node (lf 132507192090855) (lf 1130507971483648042) (lf 132507192090855) (lf 132507192090855)) (lf 810733700873879580))) (node (node (node (lf 581639) (lf 1035913684658733084) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 8486340043499488362550) (lf 102815948431523) (lf 102815948431523)) (node (lf 1098997070630109332) (lf 1008922872817385556) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3285391) (lf 8560262132181328658494) (lf 3285391) (lf 3285391))) (node (node (lf 14295408787) (lf 8633995053186144632872) (lf 14295408787) (lf 14295408787)) (node (lf 3959840787) (lf 8855473083357955145782) (lf 3959840787) (lf 3959840787)) (node (lf 123710025179345) (lf 1080990362862747750) (lf 123710025179345) (lf 123710025179345)) (lf 3277119)) (node (node (lf 18143888187405) (lf 8486367059599694495788) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893935570974) (lf 8486457142587358347328) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 62129454243881) (lf 1130517865746268182) (lf 62129454243881) (lf 62129454243881)) (lf 774711497837576199)) (node (node (lf 8412526040113757855906) (lf 7896071253637961613364) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 58829979607107) (lf 16107044954) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507191877809) (lf 1130534360165761072) (lf 132507191877809) (lf 132507191877809)) (lf 7822257242551085383708))) (node (node (node (lf 81000833945388945089052676) (lf 7527082322370501181480) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577771) (lf 116560447045686) (lf 130304007577771) (lf 130304007577771)) (node (lf 9076770979996205891734) (lf 117656200626262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211535)) (node (node (lf 10256632915856606773254) (lf 1080956277062582312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 134152566751380) (lf 864793391492759610) (lf 134152566751380) (lf 134152566751380)) (node (lf 15369789603) (lf 1130511267736879112) (lf 15369789603) (lf 15369789603)) (lf 3244369)) (node (node (lf 4228112411) (lf 8265096202707324796972) (lf 4228112411) (lf 4228112411)) (node (lf 106115624206496) (lf 105561170067520) (lf 106115624206496) (lf 106115624206496)) (node (lf 61030076604459) (lf 1130525562596212762) (lf 61030076604459) (lf 61030076604459)) (lf 1080969471201902599)) (node (node (lf 127005875298467) (lf 131953475846196) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 15436071014) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007267) (lf 1130531063107223622) (lf 2007267) (lf 2007267)) (lf 864776898818342940)))) (node (node (node (node (lf 1597573) (lf 918820094346887196) (lf 1597573) (lf 1597573)) (node (lf 3288670217) (lf 8855401024664405458996) (lf 3288670217) (lf 3288670217)) (node (lf 1712209) (lf 8634085144969901506636) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 8560081958509419560968) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473613) (lf 819747499211669544) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 8486457137089800208438) (lf 1450033) (lf 1450033)) (node (lf 794715) (lf 125352782102618) (lf 794715) (lf 794715)) (lf 3162407)) (node (node (lf 87970997764232) (lf 810742496966901804) (lf 87970997764232) (lf 87970997764232)) (node (lf 1107989974220062870) (lf 8634112156672061128762) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003074085041038983332) (lf 1130514566540247052) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539307)) (node (node (lf 2886000675) (lf 1026915281094344748) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 13690945612) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 1130534359360454692) (lf 1957999) (lf 1957999)) (lf 94568469331996))) (node (node (node (lf 11074084997) (lf 85769960767516) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 8634103146174271488052) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430150867) (lf 963886876946251860) (lf 14430150867) (lf 14430150867)) (node (lf 69826975227999) (lf 8560289139485441769508) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12013707411) (lf 864783495888109608) (lf 12013707411) (lf 12013707411)) (node (lf 16174686377) (lf 100063611928630) (lf 16174686377) (lf 16174686377)) (node (lf 69825364451359) (lf 1035951068054077536) (lf 69825364451359) (lf 69825364451359)) (lf 3244337)) (node (node (lf 102814874558611) (lf 102266124582956) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629402) (lf 12885884992) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407143297191) (lf 1130517865612050452) (lf 131407143297191) (lf 131407143297191)) (lf 3449251)) (node (node (lf 125906229436579) (lf 8264961099116549947444) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736550504854511622) (lf 14362034262) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131957436268774) (lf 1130522265135022122) (lf 131957436268774) (lf 131957436268774)) (lf 7084369465202851627036))) (node (node (node (lf 9740061023700435124228) (lf 6862963506918730334248) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053944578930204834) (lf 105565330604086) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 52232775721031) (lf 8855473099850629562452) (lf 52232775721031) (lf 52232775721031)) (node (lf 3482023) (lf 8781650087062056714310) (lf 3482023) (lf 3482023))) (node (node (lf 10537312389) (lf 8265096200508301541416) (lf 10537312389) (lf 10537312389)) (node (lf 12148170899) (lf 1053942376819408950) (lf 12148170899) (lf 12148170899)) (node (lf 123709958062288) (lf 128651317149802) (lf 123709958062288) (lf 123709958062288)) (lf 3178821)) (node (node (lf 86322065875085) (lf 112161729380396) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325111) (lf 954868682575216704) (lf 12819325111) (lf 12819325111)) (node (lf 66527500738601) (lf 1130534358420930582) (lf 66527500738601) (lf 66527500738601)) (lf 92367432777739)) (node (node (lf 8412526040113757855876) (lf 8486367063997741006900) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 99740291233317385788735498) (lf 126458870415456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1085498367919587504) (lf 1130517868430622782) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 8855274910680699322396))) (node (node (node (lf 112711552835717) (lf 8264952085320225423400) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 125356540198966) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348821) (lf 1008923972329013334) (lf 53332287348821) (lf 53332287348821)) (lf 3326223)) (node (node (lf 84023517546408279781031942) (lf 8634085125178692206632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309031) (lf 131953878499386) (lf 4228309031) (lf 4228309031)) (node (lf 15772442819) (lf 1103500665089097736) (lf 15772442819) (lf 15772442819)) (lf 3490135)) (node (node (lf 6375858207) (lf 954857687458938924) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 8634085138372831739968) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545428901930) (lf 1130494776672829472) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1053968763756265479)) (node (node (lf 26940786663461) (lf 918833286070501428) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886822541) (lf 16107159664) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 1130531063375659082) (lf 2023635) (lf 2023635)) (lf 10469720092))))) (node (node (node (node (node (lf 286725) (lf 131951865233436) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 7896161325630509187124) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062963875027648652) (lf 8634031101774372962380) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859795) (lf 1103509466550960216) (lf 1859795) (lf 1859795))) (node (node (lf 112161730035853) (lf 810740300359565352) (lf 112161730035853) (lf 112161730035853)) (node (lf 1450155) (lf 12214845494) (lf 1450155) (lf 1450155)) (node (lf 14564384981) (lf 1080981566367072342) (lf 14564384981) (lf 14564384981)) (lf 3162391)) (node (node (lf 117659959222418) (lf 8855491090059883266088) (lf 117659959222418) (lf 117659959222418)) (node (lf 65425170161703) (lf 954865381624414266) (lf 65425170161703) (lf 65425170161703)) (node (lf 1603336999258325028) (lf 1130534357481406472) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375461)) (node (node (lf 10625756950164884652048) (lf 1026915279752085548) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235326147) (lf 1026926276613275712) (lf 15235326147) (lf 15235326147)) (node (lf 9224444022773874507946) (lf 1130514567882424352) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 6715371533333206204444))) (node (node (node (lf 1089541) (lf 8634031075386093895708) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 1035926877187555380) (lf 92919941079177) (lf 92919941079177)) (node (lf 12396716473473078771728) (lf 8855464088253328293964) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986798647) (lf 7969849205141493235732) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 837761898123837480) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446953) (lf 963870381855916086) (lf 62126769446953) (lf 62126769446953)) (node (lf 794701) (lf 128650914381914) (lf 794701) (lf 794701)) (lf 3162411)) (node (node (lf 118757994430600) (lf 810742499382820908) (lf 118757994430600) (lf 118757994430600)) (node (lf 4362526761) (lf 1053944575842664506) (lf 4362526761) (lf 4362526761)) (node (lf 61029808365639) (lf 1103509461450686476) (lf 61029808365639) (lf 61029808365639)) (lf 3408241)) (node (node (lf 15235113123) (lf 8855491092258906521644) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 13691191372) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826572574799) (lf 1130512369261789222) (lf 69826572574799) (lf 69826572574799)) (lf 8633850931400998748188))) (node (node (node (lf 11074183301) (lf 8855446047466539712540) (lf 11074183301) (lf 11074183301)) (node (lf 58827831861283) (lf 1053941277307781172) (lf 58827831861283) (lf 58827831861283)) (node (lf 963886882651390098) (lf 1080980466318393428) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1720444884026638398) (lf 8781695107665167712298) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14161240211) (lf 125355600674856) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607913) (lf 8855446061760190873654) (lf 132504104607913) (lf 132504104607913)) (node (lf 1835231) (lf 1080987064327864416) (lf 1835231) (lf 1835231)) (lf 3424565)) (node (node (lf 12483518610) (lf 837764097147093036) (lf 12483518610) (lf 12483518610)) (node (lf 1126002723126591642) (lf 8412634137495366893632) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076870068535266164902) (lf 1130493676490096662) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359103)) (node (node (lf 125906229469349) (lf 819754096684089396) (lf 125906229469349) (lf 125906229469349)) (node (lf 126458200121538) (lf 131955757547606) (lf 126458200121538) (lf 126458200121538)) (node (lf 62129454063665) (lf 1130511270421233712) (lf 62129454063665) (lf 62129454063665)) (lf 8264961085922410414108))) (node (node (node (lf 221195) (lf 8633850937998068514856) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 8265006136212335362102) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151126) (lf 1080980466855444564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293449) (lf 8560262142076933308496) (lf 3293449) (lf 3293449))) (node (node (lf 14295670933) (lf 8265105207707556298792) (lf 14295670933) (lf 14295670933)) (node (lf 12550824083) (lf 864793389076840506) (lf 12550824083) (lf 12550824083)) (node (lf 1859683) (lf 1130488177992351752) (lf 1859683) (lf 1859683)) (lf 3293511)) (node (node (lf 86321998758028) (lf 128654404042796) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356162593) (lf 8855401031261475225664) (lf 35738356162593) (lf 35738356162593)) (node (lf 132506789388457) (lf 1130500273828397082) (lf 132506789388457) (lf 132506789388457)) (lf 837769590141796359)) (node (node (lf 10847144912192706764806) (lf 116560312827956) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15705145547) (lf 126459138850916) (lf 15705145547) (lf 15705145547)) (node (lf 974931) (lf 1130512371275055172) (lf 974931) (lf 974931)) (lf 7896071240443822080028)))) (node (node (node (node (lf 286731) (lf 918820091930968092) (lf 286731) (lf 286731)) (node (lf 57727112241161) (lf 8634031088580233429044) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449747535) (lf 963882478899740748) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 1130534363252768862) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 7822239234749645635624) (lf 253969) (lf 253969)) (node (lf 1400999) (lf 8265060179407863906358) (lf 1400999) (lf 1400999)) (node (lf 6376087635) (lf 1080987063388209242) (lf 6376087635) (lf 6376087635)) (lf 3293463)) (node (node (lf 10805764233) (lf 1080956278002286632) (lf 10805764233) (lf 10805764233)) (node (lf 105015642742935) (lf 1035930175722438714) (lf 105015642742935) (lf 105015642742935)) (node (lf 130307766132901) (lf 1130491476795719692) (lf 130307766132901) (lf 130307766132901)) (lf 3539301)) (node (node (lf 15100813469) (lf 94566456442924) (lf 15100813469) (lf 15100813469)) (node (lf 14161633475) (lf 8855491103254022799424) (lf 14161633475) (lf 14161633475)) (node (lf 15906726061) (lf 1130494776941264932) (lf 15906726061) (lf 15906726061)) (lf 7822176177757792567324))) (node (node (node (lf 4630585349) (lf 963856088204754972) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 98964502954036) (lf 128104447402121) (lf 128104447402121)) (node (lf 16107839692) (lf 1035940072535146572) (lf 16107839692) (lf 16107839692)) (node (lf 8121147481) (lf 7969849208440028119066) (lf 8121147481) (lf 8121147481))) (node (node (lf 1543675923) (lf 7896071247040891846696) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914660876304) (lf 963870383869182006) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 630813) (lf 8456699994) (lf 630813) (lf 630813)) (lf 3309867)) (node (node (lf 50031738724379) (lf 819749696221659180) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120705077) (lf 117660629778496) (lf 8120705077) (lf 8120705077)) (node (lf 108203214782563847118798918) (lf 1130488178797658132) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359091)) (node (node (lf 55528894308389) (lf 94566456688684) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878448541828) (lf 123159530176596) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13503521126143666995278) (lf 1130531060959739942) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 98966515908636))) (node (node (node (lf 73735) (lf 1026906485001322524) (lf 73735) (lf 73735)) (node (lf 10994736881380117200906) (lf 7527109351664846848054) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311307530437) (lf 8486511196778003169364) (lf 119311307530437) (lf 119311307530437)) (node (lf 3219847) (lf 8781623053369664536624) (lf 3219847) (lf 3219847))) (node (node (lf 10182836931262867980292) (lf 7822338313941447966760) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959857203) (lf 1026920778652483638) (lf 3959857203) (lf 3959857203)) (node (lf 6510338137) (lf 1053968764695822438) (lf 6510338137) (lf 6510338137)) (lf 3473723)) (node (node (lf 15944730714125) (lf 864785692495446060) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956087) (lf 954868680159297600) (lf 69823350956087) (lf 69823350956087)) (node (lf 66527500755045) (lf 1130507970141470742) (lf 66527500755045) (lf 66527500755045)) (lf 3473791)) (node (node (lf 125905692565637) (lf 105565196386356) (lf 125905692565637) (lf 125905692565637)) (node (lf 50033081294923) (lf 15301640282) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657386792259289136) (lf 1130522265537675312) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 819740902141902876))) (node (node (node (lf 24740152582149) (lf 6715425583125804515368) (lf 24740152582149) (lf 24740152582149)) (node (lf 1351106279510409228) (lf 864791192066850870) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 9076798002144061571270) (lf 1026938369496268886) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 8781695132953935151192) (lf 3244301) (lf 3244301))) (node (node (lf 117110136283269) (lf 1008898681950912552) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 8633941019886220738618) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15504023779) (lf 1130496974085505032) (lf 15504023779) (lf 15504023779)) (lf 3293515)) (node (node (lf 4228128799) (lf 8633995055385167888428) (lf 4228128799) (lf 4228128799)) (node (lf 106115624206496) (lf 1026926274868363328) (lf 106115624206496) (lf 106115624206496)) (node (lf 128108541542568) (lf 1130514567479771162) (lf 128108541542568) (lf 128108541542568)) (lf 102260621656071)) (node (node (lf 12282306727) (lf 125356405981236) (lf 12282306727) (lf 12282306727)) (node (lf 44535388921925) (lf 128658296356966) (lf 44535388921925) (lf 44535388921925)) (node (lf 1666396739890462770) (lf 1130514570432561222) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 8633941003393546321948)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8633995046589074866204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751766537) (lf 963869282344288308) (lf 2751766537) (lf 2751766537)) (node (lf 6375989319) (lf 112158239834188) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 8560027915313891016712) (lf 8523817079) (lf 8523817079))) (node (node (lf 9961593097067841011718) (lf 8412535045109425029160) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1958055) (lf 954863182601158710) (lf 1958055) (lf 1958055)) (node (lf 52232909840411) (lf 1053967664244621402) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 14563942549) (lf 98967589650476) (lf 14563942549) (lf 14563942549)) (node (lf 1107989974220161190) (lf 102263037837370) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003074085041039229092) (lf 1130500272888872972) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391851)) (node (node (lf 1335331) (lf 1008900882584829996) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 1080969472141819968) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676941) (lf 1130512369127571492) (lf 15906676941) (lf 15906676941)) (lf 8486258964412544385052))) (node (node (node (lf 2483200005) (lf 1035913683048022044) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289417) (lf 8855446060660679245876) (lf 128104984289417) (lf 128104984289417)) (node (lf 6107603027) (lf 8486466160781729382484) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 8560036937906308562980) (lf 2056379) (lf 2056379))) (node (node (lf 5570256915) (lf 8486367057400671240232) (lf 5570256915) (lf 5570256915)) (node (lf 12953460909) (lf 1035927976699183158) (lf 12953460909) (lf 12953460909)) (node (lf 69825498701911) (lf 8634112177562782056544) (lf 69825498701911) (lf 69825498701911)) (lf 3522861)) (node (node (lf 85232590957989897477251082) (lf 819749698234925100) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 126456722931776) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108608413863) (lf 1130500273425743892) (lf 128108608413863) (lf 128108608413863)) (lf 3375481)) (node (node (lf 125905424130211) (lf 7822239241346715402292) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687883331) (lf 131955623329876) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175194347) (lf 1130512369530224682) (lf 16175194347) (lf 16175194347)) (lf 8264952078723155656732))) (node (node (node (lf 1122313) (lf 1053928082765594652) (lf 1122313) (lf 1122313)) (node (lf 129204227498147) (lf 8633913996089433210934) (lf 129204227498147) (lf 129204227498147)) (node (lf 1098995421161226388) (lf 1008922873220038740) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293443) (lf 8560262135479863541828) (lf 3293443) (lf 3293443))) (node (node (lf 99516339626131) (lf 918826691014000680) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 1035927978309894198) (lf 12282405043) (lf 12282405043)) (node (lf 123710025179297) (lf 126452293894246) (lf 123710025179297) (lf 123710025179297)) (lf 3350935)) (node (node (lf 1946329101) (lf 8633941012189639344172) (lf 1946329101) (lf 1946329101)) (node (lf 106115691405495) (lf 8634031095177303195712) (lf 106115691405495) (lf 106115691405495)) (node (lf 66527500754985) (lf 1130522263792844822) (lf 66527500754985) (lf 66527500754985)) (lf 774711497837576203)) (node (node (lf 8412490009117514285188) (lf 864790090541957172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99739700883462732043010058) (lf 983130) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507057856721) (lf 1130511271360757822) (lf 132507057856721) (lf 132507057856721)) (lf 837755298638151708))) (node (node (node (lf 81000834017446539126980612) (lf 7822230227550390878248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 117659958689846) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061472918) (lf 8486511197877514797142) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244303)) (node (node (lf 10256777031044682629126) (lf 92367030534184) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1098977826827436180) (lf 116560715481146) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15772475619) (lf 1130512367248523272) (lf 15772475619) (lf 15772475619)) (lf 3342673)) (node (node (lf 6375596059) (lf 8412670155297269645356) (lf 6375596059) (lf 6375596059)) (node (lf 12953452704) (lf 105561572720704) (lf 12953452704) (lf 12953452704)) (node (lf 58830516477995) (lf 1130531060154433562) (lf 58830516477995) (lf 58830516477995)) (lf 15435874315)) (node (node (lf 15503646887) (lf 12080578612) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082829) (lf 131957099724906) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 1130534361642156102) (lf 2007219) (lf 2007219)) (lf 112160655638556)))) (node (node (node (node (lf 1335443) (lf 954848888949997596) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 963869284357554228) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192781) (lf 8855446073854818779212) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 7969849198544423469064) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957261) (lf 837761895707918376) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605737) (lf 8634031089679745056822) (lf 35737416605737) (lf 35737416605737)) (node (lf 745557) (lf 1053968763756265562) (lf 745557) (lf 745557)) (lf 3211559)) (node (node (lf 972865490509791368) (lf 8264952087519248678956) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653868811560468630) (lf 8855473085556978401338) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 1130517865075179532) (lf 1892455) (lf 1892455)) (lf 3244399)) (node (node (lf 11208532131) (lf 8634112148975479734316) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 123158993305676) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929895) (lf 1130496976098770982) (lf 62129856929895) (lf 62129856929895)) (lf 7822194192156302082076))) (node (node (node (lf 13221568645) (lf 85770363420700) (lf 13221568645) (lf 13221568645)) (node (lf 1044931881915957384) (lf 1026919679140855860) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14295916739) (lf 1008922871206723668) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 8560081975002093977638) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 112161460944936) (lf 14161191059) (lf 14161191059)) (node (lf 16174817457) (lf 100064014581814) (lf 16174817457) (lf 16174817457)) (node (lf 105785658228184424664121374) (lf 8855491120846208843872) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260721)) (node (node (lf 102265051635858) (lf 7527109346167288709164) (lf 102265051635858) (lf 102265051635858)) (node (lf 1414164371814563866) (lf 12885934144) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9076870068535266394310) (lf 1130525562193559572) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473785)) (node (node (lf 99517413531813) (lf 8412535051706494795828) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768159698950) (lf 123159664394326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974385) (lf 1130525563669954602) (lf 1974385) (lf 1974385)) (lf 100066027552796))) (node (node (node (lf 1188972292932182022) (lf 94569274638376) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1417261) (lf 7527136373262611120182) (lf 1417261) (lf 1417261)) (node (lf 52232775720983) (lf 1035944470984310868) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 8781695123058330501190) (lf 3178761) (lf 3178761))) (node (node (lf 12147990677) (lf 8412670153098246389800) (lf 12147990677) (lf 12147990677)) (node (lf 12550856883) (lf 1080963974583681078) (lf 12550856883) (lf 12550856883)) (node (lf 123709958062240) (lf 131949852033136) (lf 123709958062240) (lf 123709958062240)) (lf 3195205)) (node (node (lf 88521223348365) (lf 116559775957036) (lf 88521223348365) (lf 88521223348365)) (node (lf 105565935583414) (lf 963875879414054976) (lf 105565935583414) (lf 105565935583414)) (node (lf 66528037642281) (lf 1130491477735243802) (lf 66528037642281) (lf 66528037642281)) (lf 837764092583575559)) (node (node (lf 1368103) (lf 8633941016587685855284) (lf 1368103) (lf 1368103)) (node (lf 129206375243971) (lf 128657893703776) (lf 129206375243971) (lf 129206375243971)) (node (lf 1085498367919390896) (lf 1130522266477199422) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 837755301054070812))) (node (node (node (lf 112711552966797) (lf 8412526037910170271784) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907620) (lf 126456051843126) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426882133) (lf 1008923972731666518) (lf 66526426882133) (lf 66526426882133)) (lf 3178773)) (node (node (lf 12282159251) (lf 1008898683561574440) (lf 12282159251) (lf 12282159251)) (node (lf 4228309015) (lf 12483231802) (lf 4228309015) (lf 4228309015)) (node (lf 15772442787) (lf 1130522262853320712) (lf 15772442787) (lf 15772442787)) (lf 3539291)) (node (node (lf 1318945) (lf 963864884297777196) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 8855446067257749012544) (lf 5033746499) (lf 5033746499)) (node (lf 1630361895557480490) (lf 1130496975696117792) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 126452293746699)) (node (node (lf 2751782949) (lf 8265060178308352278580) (lf 2751782949) (lf 2751782949)) (node (lf 1062963875027697860) (lf 1032312) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023603) (lf 1130534361910591562) (lf 2023603) (lf 2023603)) (lf 123155772080156))))) (node (node (node (node (node (lf 548869) (lf 10469965852) (lf 548869) (lf 548869)) (node (lf 57727649128487) (lf 954862083089530932) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465227) (lf 8855392030659290234956) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 1130531064315183192) (lf 1859763) (lf 1859763))) (node (node (lf 918828892453707908) (lf 7084369471799921393704) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450151) (lf 7822338321638029361206) (lf 1450151) (lf 1450151)) (node (lf 15101272279) (lf 1026943867054456922) (lf 15101272279) (lf 15101272279)) (lf 3211543)) (node (node (lf 10805764245) (lf 1053934679835361320) (lf 10805764245) (lf 10805764245)) (node (lf 105015642841255) (lf 8265096210403906191418) (lf 105015642841255) (lf 105015642841255)) (node (lf 1603338648727093284) (lf 1130484879725854732) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391845)) (node (node (lf 87046201075363972919820304) (lf 1035922479141044268) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624729795) (lf 8634112159970596012096) (lf 13624729795) (lf 13624729795)) (node (lf 16175177963) (lf 1130517866417356832) (lf 16175177963) (lf 16175177963)) (lf 7084306414808068325404))) (node (node (node (lf 872488965) (lf 8855392004271011168284) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 1053941275965472820) (lf 128104447402149) (lf 128104447402149)) (node (lf 132506252353741) (lf 1026932873280389196) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577781975) (lf 8560226080294565445652) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436088337) (lf 105564391079976) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446929) (lf 8265105215404137693238) (lf 62126769446929) (lf 62126769446929)) (node (lf 794653) (lf 128651317035098) (lf 794653) (lf 794653)) (lf 3195179)) (node (node (lf 1269787) (lf 6863008545114027376684) (lf 1269787) (lf 1269787)) (node (lf 8120705079) (lf 1080966173606936634) (lf 8120705079) (lf 8120705079)) (node (lf 61029808365607) (lf 1130531059214909452) (lf 61029808365607) (lf 61029808365607)) (lf 3441009)) (node (node (lf 8338730055520019054755) (lf 1053936879261270060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 13691240524) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324327) (lf 1130514568285077542) (lf 69826438324327) (lf 69826438324327)) (lf 774704906270769180))) (node (node (node (lf 13221666949) (lf 1008892086491807772) (lf 13221666949) (lf 13221666949)) (node (lf 10994520700901422022666) (lf 98964503199796) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1744981) (lf 116556286345300) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 7969849220534656024624) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 126455112319016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080969475564863656) (lf 1008906380142968886) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15034212566) (lf 123153759010912) (lf 15034212566) (lf 15034212566)) (lf 3178809)) (node (node (lf 1286173) (lf 105564659515436) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 8633995066380284166208) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 1130494776001740822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3383707)) (node (node (lf 125905424130181) (lf 102266661453876) (lf 125905424130181) (lf 125905424130181)) (node (lf 15436792007) (lf 14362280022) (lf 15436792007) (lf 15436792007)) (node (lf 1657386792662138960) (lf 1130512369932877872) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 8412535038512355262492))) (node (node (node (lf 352267) (lf 8855211866882985787432) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 8412580088802280210486) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 122610110881991) (lf 1080980467258097748) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326217) (lf 8781623070961850581072) (lf 3326217) (lf 3326217))) (node (node (lf 99516339626117) (lf 8634040089182418419752) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 8265006138411358617658) (lf 1482805) (lf 1482805)) (node (lf 6913040483) (lf 1130491476527284232) (lf 6913040483) (lf 6913040483)) (lf 3342663)) (node (node (lf 87971467526284) (lf 131952938975276) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362477601) (lf 963875881427320896) (lf 4362477601) (lf 4362477601)) (node (lf 131957033582820) (lf 1130507970409906202) (lf 131957033582820) (lf 131957033582820)) (lf 864791188308672523)) (node (node (lf 10847144912192639614982) (lf 117659824472116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128656552321218) (lf 131956697071716) (lf 128656552321218) (lf 128656552321218)) (node (lf 974899) (lf 1130517868833275972) (lf 974899) (lf 974899)) (lf 864776896402423836)))) (node (node (node (node (lf 286739) (lf 8265060165114212745244) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 8855392017465150701620) (lf 3288670245) (lf 3288670245)) (node (lf 5302214727) (lf 1008918473160212556) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 1130534363923857512) (lf 2007253) (lf 2007253))) (node (node (lf 253963) (lf 7896026211044618059816) (lf 253963) (lf 253963)) (node (lf 1564843) (lf 8633995060882726027318) (lf 1564843) (lf 1564843)) (node (lf 6376087627) (lf 123153356161114) (lf 6376087627) (lf 6376087627)) (lf 3195163)) (node (node (lf 14563942551) (lf 92367433433128) (lf 14563942551) (lf 14563942551)) (node (lf 135802505322663) (lf 1053944574500356154) (lf 135802505322663) (lf 135802505322663)) (node (lf 128108474179749) (lf 1130493675819008012) (lf 128108474179749) (lf 128108474179749)) (lf 3359079)) (node (node (lf 123708011454621) (lf 8412724198492798189612) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235375299) (lf 1053947873974894656) (lf 15235375299) (lf 15235375299)) (node (lf 16175177957) (lf 1130496975964553252) (lf 16175177957) (lf 16175177957)) (lf 756690505345335324))) (node (node (node (lf 1409392645) (lf 8634040082585348653084) (lf 1409392645) (lf 1409392645)) (node (lf 97318121808009) (lf 8412724202890844700724) (lf 97318121808009) (lf 97318121808009)) (node (lf 16107962577) (lf 1080976068808933452) (lf 16107962577) (lf 16107962577)) (node (lf 8121032793) (lf 8191327230915257237530) (lf 8121032793) (lf 8121032793))) (node (node (lf 1812111379) (lf 864783493472190504) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333661712) (lf 963870384271835190) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1826911) (lf 8634103170363527299168) (lf 1826911) (lf 1826911)) (lf 3375405)) (node (node (lf 50031738740763) (lf 8264961094718503436332) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120606761) (lf 12885639232) (lf 8120606761) (lf 8120606761)) (node (lf 108203214782563847118798886) (lf 1130491477332590612) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391859)) (node (node (lf 55528894341157) (lf 7084369478396991160372) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276495052932) (lf 125358553464916) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503584177088541540430) (lf 1130534359494672422) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 7527082315773431414812))) (node (node (node (lf 188423) (lf 8634112140179386712092) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 837769592289312822) (lf 12550774955) (lf 12550774955)) (node (lf 117112149942421) (lf 8634085149367948017748) (lf 117112149942421) (lf 117112149942421)) (node (lf 3252619) (lf 8781695110963702595632) (lf 3252619) (lf 3252619))) (node (node (lf 10537312403) (lf 918826689000734760) (lf 10537312403) (lf 10537312403)) (node (lf 3959873587) (lf 1026920779055136822) (lf 3959873587) (lf 3959873587)) (node (lf 53332689952801) (lf 1053968765098475622) (lf 53332689952801) (lf 53332689952801)) (lf 3522875)) (node (node (lf 1946378261) (lf 8265006130714777223212) (lf 1946378261) (lf 1946378261)) (node (lf 69823216705591) (lf 8265096213702441074752) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273498665) (lf 1130512368188047382) (lf 57731273498665) (lf 57731273498665)) (lf 3506559)) (node (node (lf 125906229436549) (lf 7527136372163099492404) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979623499) (lf 15435874394) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192074449) (lf 1130525564072607792) (lf 132507192074449) (lf 132507192074449)) (lf 102265050841116))) (node (node (node (lf 42334217805837) (lf 7084360464600666636328) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 864791192469504054) (lf 97318390292645) (lf 97318390292645)) (node (lf 8191327264458147414166) (lf 1035945568885227606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293453) (lf 8781695136252470034526) (lf 3293453) (lf 3293453))) (node (node (lf 7822230220957683957892) (lf 1035920280117788712) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 8855301948771138011194) (lf 99517816152213) (lf 99517816152213)) (node (lf 15772459235) (lf 1130500272620437512) (lf 15772459235) (lf 15772459235)) (lf 3342667)) (node (node (lf 6375612447) (lf 918828890439909420) (lf 6375612447) (lf 6375612447)) (node (lf 12953567408) (lf 1053947873035239488) (lf 12953567408) (lf 12953567408)) (node (lf 131957033582760) (lf 1130517866014703642) (lf 131957033582760) (lf 131957033582760)) (lf 1053944574500093959)) (node (node (lf 15503532199) (lf 126455917625396) (lf 15503532199) (lf 15503532199)) (node (lf 44535388921869) (lf 131956831289446) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 1130517868967493702) (lf 2023669) (lf 2023669)) (lf 8855301932278463594524)))) (node (node (node (node (lf 1204357) (lf 8855355975473992138780) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 8265105214304626065460) (lf 7046766629) (lf 7046766629)) (node (lf 7449731143) (lf 112158642487372) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 6494001586253917896712) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 8633895973994342301736) (lf 1140957193) (lf 1140957193)) (node (lf 1958079) (lf 8265096208204882935862) (lf 1958079) (lf 1958079)) (node (lf 50033349713947) (lf 1080989262411497562) (lf 50033349713947) (lf 50033349713947)) (lf 3244321)) (node (node (lf 14563844233) (lf 7822230229749414133804) (lf 14563844233) (lf 14563844233)) (node (lf 1107989974220161174) (lf 1008908579166224442) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9003056068993060733092) (lf 1130507969470382092) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3441003)) (node (node (lf 2617548835) (lf 1008900882987483180) (lf 2617548835) (lf 2617548835)) (node (lf 11953868503918561476612) (lf 105561572966464) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906676909) (lf 1130514568150859812) (lf 15906676909) (lf 15906676909)) (lf 8633832917002489233436))) (node (node (node (lf 9463472261) (lf 1053928081825939484) (lf 9463472261) (lf 9463472261)) (node (lf 792726454291169416) (lf 1008905280631341108) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5704933395) (lf 8855401042256591503444) (lf 5704933395) (lf 5704933395)) (node (lf 2056429) (lf 8560081973902582349860) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 8633941009990616088616) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 1053942375477100598) (lf 16174686381) (lf 16174686381)) (node (lf 69825498701855) (lf 8855473106447699329120) (lf 69825498701855) (lf 69825498701855)) (lf 3178801)) (node (node (lf 85232590957988797898440714) (lf 819749698637578284) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 32439015923739) (lf 128655746220096) (lf 32439015923739) (lf 32439015923739)) (node (lf 131407143526567) (lf 1130507970007253012) (lf 131407143526567) (lf 131407143526567)) (lf 3408249)) (node (node (lf 99517413499043) (lf 7896026217641687826484) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027664488512300269574) (lf 14228062292) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194343) (lf 1130514568553513002) (lf 16175194343) (lf 16175194343)) (lf 8486313007608072929308))) (node (node (node (lf 9740061023700435124228) (lf 6641602578033813061672) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167038635) (lf 837769594302578742) (lf 129205167038635) (lf 129205167038635)) (node (lf 1098997070629994644) (lf 1026937271326900308) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3318163) (lf 8191327255104513048646) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 7896161319033439420456) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 8855491097756464660534) (lf 12550840499) (lf 12550840499)) (node (lf 123710025113761) (lf 1080992561483350122) (lf 123710025113761) (lf 123710025113761)) (lf 3408193)) (node (node (lf 88521223397525) (lf 864785694508711980) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575611) (lf 8855392024062220468288) (lf 12953575611) (lf 12953575611)) (node (lf 66528037642341) (lf 1130525562327777302) (lf 66528037642341) (lf 66528037642341)) (lf 1053934678895296519)) (node (node (lf 8412526037914533249156) (lf 8265006135112823734324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99740291179273090748661770) (lf 1032282) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789224625) (lf 1130512370872401982) (lf 132506789224625) (lf 132506789224625)) (lf 8264979100320919928860))) (node (node (node (lf 95118293049477) (lf 7896017203845363302440) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 12214550582) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798001593970114710) (lf 8634085150467459645526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260687)) (node (node (lf 10256777044238822162438) (lf 92367433187368) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134152566636692) (lf 12482986042) (lf 134152566636692) (lf 134152566636692)) (node (lf 15504007363) (lf 1130514566271811592) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 4228112407) (lf 8855392013067104190508) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 8412724209487914467392) (lf 1597507) (lf 1597507)) (node (lf 1630363545429098570) (lf 1130534358689366042) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1035945568885194763)) (node (node (lf 1035927981128999074) (lf 12080627764) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 112713566560397) (lf 15704506474) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 1130517869235929162) (lf 2056439) (lf 2056439)) (lf 116558702215196)))) (node (node (node (node (lf 1597587) (lf 8265096193911231774748) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 963869284760207412) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396644407632502292496) (lf 1008918474770874444) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800663) (lf 8560262102494514708488) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731785) (lf 8486340035802906968104) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672361) (lf 8855392018564662329398) (lf 62125695672361) (lf 62125695672361)) (node (lf 745549) (lf 1080990361923141722) (lf 745549) (lf 745549)) (lf 3227943)) (node (node (lf 118757994446996) (lf 8412526040109193527340) (lf 118757994446996) (lf 118757994446996)) (node (lf 4362526773) (lf 1035930177333149754) (lf 4362526773) (lf 4362526773)) (node (lf 61029942616135) (lf 1103500665357533196) (lf 61029942616135) (lf 61029942616135)) (lf 3285391)) (node (node (lf 11476967587) (lf 8855473077860397006892) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 125358016593996) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826572574827) (lf 1130500274633703462) (lf 69826572574827) (lf 69826572574827)) (lf 774704903854850076))) (node (node (node (lf 10000375941) (lf 8412724189696705167388) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881915941000) (lf 8634112153373526245428) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14295916691) (lf 1026937269984641108) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640414) (lf 7969849215037097885734) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403111059) (lf 116559507521576) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766697) (lf 8412724203990356328502) (lf 106114751766697) (lf 106114751766697)) (node (lf 105785658223678075989245982) (lf 1053965466160939104) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309873)) (node (node (lf 10470252690) (lf 837764094731173932) (lf 10470252690) (lf 10470252690)) (node (lf 1414162721943142426) (lf 7822338327135587500096) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076870068535266394278) (lf 1130534358286712852) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3187075)) (node (node (lf 95119098552453) (lf 8633895980591412068404) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023044291) (lf 125358687682646) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856913489) (lf 1130531061228175402) (lf 62129856913489) (lf 62129856913489)) (lf 7527091322972686172188))) (node (node (node (lf 11342520453) (lf 7822194198753371848744) (lf 11342520453) (lf 11342520453)) (node (lf 26941055131685) (lf 7822284278442500816950) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106488855) (lf 8855491114249139077204) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 8191327257303536304202) (lf 3211529) (lf 3211529))) (node (node (lf 14295474325) (lf 8634031081983163662376) (lf 14295474325) (lf 14295474325)) (node (lf 12282388643) (lf 100064014827574) (lf 12282388643) (lf 12282388643)) (node (lf 123709957996704) (lf 1130480481410842632) (lf 123709957996704) (lf 123709957996704)) (lf 3162439)) (node (node (lf 720662262378037388) (lf 117659287601196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581121) (lf 8265105220901695832128) (lf 1581121) (lf 1581121)) (node (lf 132506789404901) (lf 1130493676758532122) (lf 132506789404901) (lf 132506789404901)) (lf 864785690750451719)) (node (node (lf 56628540153895) (lf 864790092555223092) (lf 56628540153895) (lf 56628540153895)) (node (lf 128656552321218) (lf 131956428636256) (lf 128656552321218) (lf 128656552321218)) (node (lf 1085498367650955440) (lf 1130525565012131902) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 105563585773596))) (node (node (node (lf 94568470126724) (lf 8633886966795087544360) (lf 94568470126724) (lf 94568470126724)) (node (lf 1062946280693907596) (lf 128655075131446) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769431) (lf 1035945570495938646) (lf 66526963769431) (lf 66526963769431)) (lf 3195157)) (node (node (lf 14429642899) (lf 1008898683964227624) (lf 14429642899) (lf 14429642899)) (node (lf 3691307031) (lf 12483280954) (lf 3691307031) (lf 3691307031)) (node (lf 1876069) (lf 1130525561388253192) (lf 1876069) (lf 1876069)) (lf 3277151)) (node (node (lf 53328528793629) (lf 8265105209906579554348) (lf 53328528793629) (lf 53328528793629)) (node (lf 13356277955) (lf 1008911877701107776) (lf 13356277955) (lf 13356277955)) (node (lf 9224444023324234498250) (lf 1130500274231050272) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1080992560946429959)) (node (node (lf 22542605918217) (lf 8855355988668131672116) (lf 22542605918217) (lf 22542605918217)) (node (lf 936861435992506508) (lf 8265096220299510841420) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056419) (lf 1130525566220091472) (lf 2056419) (lf 2056419)) (lf 125354795368476))))) (node (node (node (node (node (lf 286727) (lf 10470015004) (lf 286727) (lf 286727)) (node (lf 2751782921) (lf 8265096207105371308084) (lf 2751782921) (lf 2751782921)) (node (lf 5436465223) (lf 954875279242330188) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 1130534362850115672) (lf 1728691) (lf 1728691))) (node (node (lf 139275) (lf 100066832859176) (lf 139275) (lf 139275)) (node (lf 1564849) (lf 7896125297933001785398) (lf 1564849) (lf 1564849)) (node (lf 15101272277) (lf 1035951066443415642) (lf 15101272277) (lf 15101272277)) (lf 3227927)) (node (node (lf 10134659209) (lf 1053934680238014504) (lf 10134659209) (lf 10134659209)) (node (lf 105015642841239) (lf 963872580879171642) (lf 105015642841239) (lf 105015642841239)) (node (lf 128108474425509) (lf 1130485979237498892) (lf 128108474425509) (lf 128108474425509)) (lf 3424613)) (node (node (lf 10625756967207516225552) (lf 1053936877918961708) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161600707) (lf 8855473088855513284672) (lf 14161600707) (lf 14161600707)) (node (lf 15906726117) (lf 1130525562998865952) (lf 15906726117) (lf 15906726117)) (lf 92369446043676))) (node (node (node (lf 1409359877) (lf 954848890963263516) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824393) (lf 1080962874132348980) (lf 97318121824393) (lf 97318121824393)) (node (lf 131956429430988) (lf 1026932873683042380) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577781943) (lf 8560262109091584475156) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436219409) (lf 7527136365566029725736) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132547092496) (lf 8486466144289054965814) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 696397) (lf 131949449314394) (lf 696397) (lf 696397)) (lf 3244331)) (node (node (lf 32437673631771) (lf 7084369473998944649260) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120623145) (lf 112163071557696) (lf 8120623145) (lf 8120623145)) (node (lf 65428391780391) (lf 1130534357749841932) (lf 65428391780391) (lf 65428391780391)) (lf 3457393)) (node (node (lf 1351717) (lf 1080958476622889004) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839618) (lf 117661971955796) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61030076833871) (lf 1130517866820010022) (lf 61030076833871) (lf 61030076833871)) (lf 6715425576528734748700))) (node (node (node (lf 13221798021) (lf 1008892086894460956) (lf 13221798021) (lf 13221798021)) (node (lf 10994736873683535806474) (lf 7084387493895012302902) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5704818709) (lf 116556688998484) (lf 5704818709) (lf 5704818709)) (node (lf 3187075) (lf 7969930285327948841008) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 131952670539816) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 1008906380545622070) (lf 1466419) (lf 1466419)) (node (lf 1827030) (lf 1053967665586847844) (lf 1827030) (lf 1827030)) (lf 3359035)) (node (node (lf 18143888236565) (lf 7822284272944942678060) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 918839885153534016) (lf 35738356244535) (lf 35738356244535)) (node (lf 1908841) (lf 1130496975025029142) (lf 1908841) (lf 1908841)) (lf 3408255)) (node (node (lf 99517413499013) (lf 8264979113515059462196) (lf 99517413499013) (lf 99517413499013)) (node (lf 126458200121538) (lf 14362329174) (lf 126458200121538) (lf 126458200121538)) (node (lf 1657386792662138928) (lf 1130514568956166192) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 8486322014807327686684))) (node (node (node (lf 614411) (lf 774711502937882664) (lf 614411) (lf 614411)) (node (lf 1351106279510458380) (lf 8633941017687197483062) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 122610110881943) (lf 116556689244244) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178765) (lf 8560289168072744091736) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670533) (lf 963862687287787560) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187621) (lf 8412580091001303466042) (lf 3557187621) (lf 3557187621)) (node (lf 7181475939) (lf 1130493675550572552) (lf 7181475939) (lf 7181475939)) (lf 3195211)) (node (node (lf 2214846491) (lf 11543707692) (lf 2214846491) (lf 2214846491)) (node (lf 1441187619047604256) (lf 963875881829974080) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1080992019110461608) (lf 1130511268944838682) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 864793387331960839)) (node (node (lf 100616656707747) (lf 12080332852) (lf 100616656707747) (lf 100616656707747)) (node (lf 15705137346) (lf 15301804132) (lf 15705137346) (lf 15705137346)) (node (lf 811091) (lf 1130525565414785092) (lf 811091) (lf 811091)) (lf 8265006121918684200988)))) (node (node (node (node (lf 548883) (lf 8412634117704157593628) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 954862085102796852) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 1026932871938129996) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 6125057697579801018376) (lf 2007221) (lf 2007221))) (node (node (lf 253959) (lf 819747497198403624) (lf 253959) (lf 253959)) (node (lf 1958059) (lf 918834387595395126) (lf 1958059) (lf 1958059)) (node (lf 6376087579) (lf 123153758814298) (lf 6376087579) (lf 6376087579)) (lf 3244315)) (node (node (lf 14563860617) (lf 6715425585324827770924) (lf 14563860617) (lf 14563860617)) (node (lf 135802505322647) (lf 1080966172667232314) (lf 135802505322647) (lf 135802505322647)) (node (lf 130307497435301) (lf 1130494775330652172) (lf 130307497435301) (lf 130307497435301)) (lf 3408231)) (node (node (lf 15101075617) (lf 8486511174787770613804) (lf 15101075617) (lf 15101075617)) (node (lf 8338874188302428700867) (lf 1053947874377547840) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177933) (lf 1130500274499485732) (lf 16175177933) (lf 16175177933)) (lf 8264898035527627112476))) (node (node (node (lf 2483134469) (lf 8855401011470265925660) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289445) (lf 8486511179185817124916) (lf 128104984289445) (lf 128104984289445)) (node (lf 1728595) (lf 963886874530332756) (lf 1728595) (lf 1728595)) (node (lf 1693419988264484952) (lf 8781695098869074690074) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1812127763) (lf 8265006128515753967656) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333628944) (lf 1008906378532306998) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53332690034775) (lf 1026943868396666976) (lf 53332690034775) (lf 53332690034775)) (lf 3391789)) (node (node (lf 85231410240267290920763402) (lf 8486322023603420708908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120705065) (lf 123158187999296) (lf 8120705065) (lf 8120705065)) (node (lf 131407277777095) (lf 1130494775867523092) (lf 131407277777095) (lf 131407277777095)) (lf 3424627)) (node (node (lf 95119098552483) (lf 100067638165556) (lf 95119098552483) (lf 95119098552483)) (node (lf 1026937276964839556) (lf 126458065109076) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13503584176538450182222) (lf 1130500274902138922) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 7822230220953321111580))) (node (node (node (lf 319495) (lf 8855473069064303984668) (lf 319495) (lf 319495)) (node (lf 15772000427) (lf 8412553067204515938358) (lf 15772000427) (lf 15772000427)) (node (lf 1098997070630109380) (lf 8855446078252865290324) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3260675) (lf 8191327250706466537534) (lf 3260675) (lf 3260675))) (node (node (lf 12147925139) (lf 8265060171711282511912) (lf 12147925139) (lf 12147925139)) (node (lf 3959840803) (lf 8634112154473037873206) (lf 3959840803) (lf 3959840803)) (node (lf 6510288977) (lf 1080990362460094566) (lf 6510288977) (lf 6510288977)) (lf 3211583)) (node (node (lf 1946378253) (lf 8412580083304722071596) (lf 1946378253) (lf 1946378253)) (node (lf 69823216705567) (lf 8412670166292385923136) (lf 69823216705567) (lf 69823216705567)) (node (lf 66528037642343) (lf 1130514567211335702) (lf 66528037642343) (lf 66528037642343)) (lf 3539327)) (node (node (lf 6641602578041397330052) (lf 7822284277342989189172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 58829979639883) (lf 15704342618) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192074417) (lf 1130531061630828592) (lf 132507192074417) (lf 132507192074417)) (lf 7527109337371195686940))) (node (node (node (lf 80999653353768227677749252) (lf 98967321215016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 112162400469046) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798002144061571222) (lf 117655797973078) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162383)) (node (node (lf 1237015) (lf 1053934678895706152) (lf 1237015) (lf 1237015)) (node (lf 134152566751396) (lf 864793391090106426) (lf 134152566751396) (lf 134152566751396)) (node (lf 15369789635) (lf 1130507969201946632) (lf 15369789635) (lf 15369789635)) (lf 3178833)) (node (node (lf 2080595991) (lf 954857685043019820) (lf 2080595991) (lf 2080595991)) (node (lf 12953567392) (lf 1080969471202115648) (lf 12953567392) (lf 12953567392)) (node (lf 131957033566376) (lf 1130522264061280282) (lf 131957033566376) (lf 131957033566376)) (lf 1053947873035026439)) (node (node (lf 127005875314855) (lf 128654940913716) (lf 127005875314855) (lf 127005875314855)) (node (lf 42336231399437) (lf 15436021862) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 1130525565549002822) (lf 2056437) (lf 2056437)) (lf 864776898415689756)))) (node (node (node (node (lf 1335429) (lf 918820093944234012) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 8486466143189543338036) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 8412724216084984234060) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 8560036922513145774088) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731789) (lf 8855256902879259574312) (lf 2214731789) (lf 2214731789)) (node (lf 1071961176731369638) (lf 8412670160794827784246) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12765570287405265141786) (lf 125352379449434) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277089)) (node (node (lf 14563942537) (lf 7896017206044386557996) (lf 14563942537) (lf 14563942537)) (node (lf 1107986125593821334) (lf 1026922978078392378) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003074083391570215076) (lf 1130512367516958732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457387)) (node (node (lf 2885984291) (lf 8634103141776224976940) (lf 2885984291) (lf 2885984291)) (node (lf 11953940561512599404548) (lf 116561923440716) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906480301) (lf 1130525563267301412) (lf 15906480301) (lf 15906480301)) (lf 756690507358601244))) (node (node (node (lf 10000343173) (lf 1080949679992815644) (lf 10000343173) (lf 10000343173)) (node (lf 1044931881915957412) (lf 1008905281033994292) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6107619411) (lf 963886876543598676) (lf 6107619411) (lf 6107619411)) (node (lf 16779215084) (lf 8560226089090658467876) (lf 16779215084) (lf 16779215084))) (node (node (lf 10403094675) (lf 864783495485456424) (lf 10403094675) (lf 10403094675)) (node (lf 12953460905) (lf 1080963973643976758) (lf 12953460905) (lf 12953460905)) (node (lf 69825364451415) (lf 1035951067651424352) (lf 69825364451415) (lf 69825364451415)) (lf 3211569)) (node (node (lf 85232590957989897410068490) (lf 7084387488397454164012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 131954281152576) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135805726941351) (lf 1130514567077117972) (lf 135805726941351) (lf 135805726941351)) (lf 3424633)) (node (node (lf 125905692565667) (lf 819754094268170292) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106338197510) (lf 14228111444) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943847) (lf 1130517867088445482) (lf 16040943847) (lf 16040943847)) (lf 810733702887145500))) (node (node (node (lf 1188959098322862084) (lf 6715389554328785485864) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129205167022243) (lf 837769594705231926) (lf 129205167022243) (lf 129205167022243)) (node (lf 1761367) (lf 8634112170965712289876) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 8560289158177139441734) (lf 3350935) (lf 3350935))) (node (node (lf 117110136283283) (lf 954855486019764264) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 1053942376416755766) (lf 12148170915) (lf 12148170915)) (node (lf 123709622460577) (lf 1080992561886003306) (lf 123709622460577) (lf 123709622460577)) (lf 3547567)) (node (node (lf 88521223397517) (lf 864785694911365164) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575607) (lf 954868682172563520) (lf 12953575607) (lf 12953575607)) (node (lf 62129454227497) (lf 1130531059885998102) (lf 62129454227497) (lf 62129454227497)) (lf 92367432777735)) (node (node (lf 8412526040113556504708) (lf 8412580087702768582708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385855918090) (lf 125359358771296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1085498367919587536) (lf 1130514569895690302) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 8633913981795782049820))) (node (node (node (lf 112710479093893) (lf 810740297943646248) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577765) (lf 123157516910646) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 8855446079352376918102) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 10256777044239291965446) (lf 8486511172588747358248) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1499191) (lf 126456320278586) (lf 1499191) (lf 1499191)) (node (lf 15504007331) (lf 1130517864806744072) (lf 15504007331) (lf 15504007331)) (lf 3359063)) (node (node (lf 6375596055) (lf 954857687056285740) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 8486511185782886891584) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098538) (lf 1130493677161185312) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 128649974726663)) (node (node (lf 1384489) (lf 7822338320538517733428) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 16107110512) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 1130525565817438282) (lf 2023651) (lf 2023651)) (lf 117658213859356)))) (node (node (node (node (lf 1597603) (lf 8412670146501176623132) (lf 1597603) (lf 1597603)) (node (lf 7046766601) (lf 1008905279020679220) (lf 7046766601) (lf 7046766601)) (node (lf 12396716465226540220432) (lf 1008918475173527628) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8523800631) (lf 8560262104693537964044) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473609) (lf 8633913988392851816488) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 954863184614424630) (lf 62126769446957) (lf 62126769446957)) (node (lf 745501) (lf 126452293746778) (lf 745501) (lf 745501)) (lf 3260711)) (node (node (lf 118757323341960) (lf 8633886968994110799916) (lf 118757323341960) (lf 118757323341960)) (node (lf 3691421737) (lf 8855491099955487916090) (lf 3691421737) (lf 3691421737)) (node (lf 61029942616103) (lf 1130522263121756172) (lf 61029942616103) (lf 61029942616103)) (lf 3309935)) (node (node (lf 15235063971) (lf 1035922480349102124) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 126457528238156) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856929871) (lf 1130507971215212582) (lf 62129856929871) (lf 62129856929871)) (lf 8264916049926136627228))) (node (node (node (lf 11074117765) (lf 8486511165991677591580) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1035926878798266420) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 1035944469373599828) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640382) (lf 8191327237512327004198) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161207443) (lf 117659019165736) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833321) (lf 8486511180285328752694) (lf 132503030833321) (lf 132503030833321)) (node (lf 15034212566) (lf 1053965466563592288) (lf 15034212566) (lf 15034212566)) (lf 3375413)) (node (node (lf 12483526811) (lf 8486340038001930223660) (lf 12483526811) (lf 12483526811)) (node (lf 1126004372998078634) (lf 918839883140268096) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8781695141208057757862) (lf 1130488178931875862) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3219847)) (node (node (lf 125905692598437) (lf 8855256909476329340980) (lf 125905692598437) (lf 125905692598437)) (node (lf 14362927298) (lf 126458199326806) (lf 14362927298) (lf 14362927298)) (node (lf 62129856913457) (lf 1130534359763107882) (lf 62129856913457) (lf 62129856913457)) (lf 7822239228152575868956))) (node (node (node (lf 11275411588) (lf 774711500924616744) (lf 11275411588) (lf 11275411588)) (node (lf 26941055131661) (lf 7896071254737473241142) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 1053958869091172436) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 8781695125257353756746) (lf 3227913) (lf 3227913))) (node (node (lf 12147925125) (lf 954855488033030184) (lf 12147925125) (lf 12147925125)) (node (lf 12282388627) (lf 105565599039546) (lf 12282388627) (lf 12282388627)) (node (lf 1013431976446263456) (lf 1130484879457419272) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211591)) (node (node (lf 87971467575444) (lf 11543461932) (lf 87971467575444) (lf 87971467575444)) (node (lf 4362592305) (lf 8486466149786613104704) (lf 4362592305) (lf 4362592305)) (node (lf 128108608659625) (lf 1130494776270176282) (lf 128108608659625) (lf 128108608659625)) (lf 94564040146951)) (node (node (lf 10846928731713944436742) (lf 864790092957876276) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13691871426) (lf 15033368672) (lf 13691871426) (lf 13691871426)) (node (lf 1085497268139327664) (lf 1130531062570352702) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 7527136358968959959068))) (node (node (node (lf 112160656171140) (lf 8855247895680004816936) (lf 112160656171140) (lf 112160656171140)) (node (lf 1062944631225090188) (lf 131953610063926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769429) (lf 1053959968602800214) (lf 66526963769429) (lf 66526963769429)) (lf 3227925)) (node (node (lf 14429905047) (lf 1026913082071089192) (lf 14429905047) (lf 14429905047)) (node (lf 34638307680295) (lf 918836584605384762) (lf 34638307680295) (lf 34638307680295)) (node (lf 1603338648727339076) (lf 1103509461182251016) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3318163)) (node (node (lf 53330676293661) (lf 963864886713696300) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 8634103152771341254720) (lf 13624713411) (lf 13624713411)) (node (lf 9224444023324234498218) (lf 1130507970812559392) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 6346436651858344083484)) (node (node (lf 57727112241189) (lf 918833288083767348) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062963875027697804) (lf 8412670172889455689804) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056403) (lf 1130531063778312272) (lf 2056403) (lf 2056403)) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p34363 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x77c344871d0d3d1d8607880550d061d7e39e865a811f023c14882871b5a08046e8408f811e0a346df80650c6618c43b0875f130e24f412187a506b6252c17b8291050e36b46e881df0d3a1934339885b06ca36244a880ff12f525463af8457098e382c7558eeb0125216e77d87a586ba0a346df87610ebe023c03287a5050e374476a8ed31c0236247408e0b1d563bac76d47a59ab21d8414883571b5a0bf44954761811e0a346df806510b61d843d2835d05220a1c1ab8dad1ba224d476a8ed31c0236247408e0b12a20bf46ac47a5851a36fc42d863306b6255c1438dd11df60d946c487a501fe25fa3d2c633128624446ba812b0f4a115c2638e0b095e062c4ca4efb8c660a444b9835a9de71d14395485b90b60d7404780651de6382c14882871b5a37440278efa9def02947004ef380ca216c1ae8ef3011e2542775c09f0216340a4a8ceab0c620a4414389111b5a37446ba804f1db6124c76a80991dd637ea48ec3f307c5216e779808f10b624743198631068a0d6c17b830b050e0a346d689111ba236fc027819903be35d403286990d361a74323864b0c9a1ad43528673048e139c4a88e0b1d56124c0498dfb014e0264775c3e31c020fcc69349519b5a013c2fe85f5095a131c2348df30a8a25441b28eeb1b12024c74080a71c01254602789511daa0aa430d85211d593bce0478d591de6382c77e828d098e36fc22b8ef71d6b02a40578eb49dfb3bcc7058d59009a023c1ae8287051a37446df80651df73b4c76a8d891df33a047004ef39ab2013404786331d5612dc7798067092635d40a1828d015236fc77b835d0c6604fc04782871ba23b4c76d8d890132055c6934ef7809a18cc1ad82f7052203e46d68ef58d1606640ef86550d413bce31986311bf6123c6ba8ef1828600741f34eef831a1372776c291062d3bae75583cf0c8615d4774c7470e271d043894ee7850e0dca772c6a10126195433b49118c663b7a33fc18b098507667408e0a811f023c7708d890cfe35d40b78d5910b6247408281f70c0217bc48882f103a3074400b81d8922318cc30085ef1b320bcc0d58919025a244233fcee11b120234045885b123a18cc09f814302aa05140ab8015003602a469e8d27005a01bc335864d0cfe023c0fb81d31b3206ac0654ee18c66059c0b48ee092cf06640ef49659dc6130c705408f811e18cc1488287051a3b8c6d68dd11b7e382c0cc84c70986115c4b2835b05ee077c34f86510d12259c6ba8143015202f407a8d5892cf05bc07f8d5892cb0234045835d1dca0a9c6ba86b502ce191c6c486a3031a091409681270f39216e319885b06b60d744b381f705220a1c1468dad1ba236fc027819900ca259404582a70d6a191c35182451dc6382c2618ee51aea04b40b381271b1206343ce4ee58c6604fc0a1818d017a36240b48d589dc718cc0bb81731dc335646ba8edf817a050a4b2c1f706ba3b4c6c48ed51c023a047058eab1db6026404f8d271a06259476ec18900f93b6e1538ed981261ad476bc73d0cdd3b5631880a7054e1ad4323866f0126101420389829da718cc05182a70d6a1aec32386510cde1a5c0498eab1c16130c2648185028a3b4409f8d749da305140a381491a7a349c767c03d00f93aae3188413081e260e6f98c291bf5259e42d8291050e36b46e882010c6618042f7886710ae217c42c832110aa0bc406780db0efe05044c1495d9d5618fa393c2911b59196632c872690b7216c4ae89669cef0a1c6e8496980be259631a85fd0bde00e401d851692bb0d144ae84770a8e25a44b1c6130c7e256e73b862e90b718d431885fd0bde14444b3885b12ca175c73f895f12c637ec1e68959073e126c4ad485b9c1a17f42fa854f12c2216c29e4ecd8032007c0e7495d92ba259a765c03b00bd3ad67628d7492bb263407f8e070c6617fc2f780fb1d8a35d44ae895f127211ec095895b1d6a1e62764c41907f53b1e0e18c229d8b18cc0a1498d852225ca4c1c12b1ae925ce30085f5062d24764b9891d133125ce4c6863306b60a1c4a7c18f06e524764c186010bde0d5c4a7832b123a0bc4071849b12e53b0e30686369d8303fc18b4ebf8c261902360c7410d813af606d8ebb8c1e0b4c1784eb981ba057a75bc60d0872120c75ac0dd08a13ace30682d501c60bc24c6c98d0932260a397c72f0bd53ac60c684e08def1d1437b46c38e721b0a757c5fd0be218da42dc54f10b607bc4b04ead8c7a3aae2e287430e8a1c82754c60b089d216e2ad885a9d4f005400e83a8985b0d04146834298570e141ef4c29870a0f9a611c60f05dd30866108c230a9215546154c23985a152c6144c21984a308c2a78c209d4b0aac751c6990e7a1ad21a1c633068512fe23484be9d431c743444e9f85aa0bba74ec63107cd3a6e2eb82890bbd3a6605d84429d2f17dc301846e9d2b00741c0838301da0bb43044e939d023a1a748c6310c662c8a747c22d00bd3a36118805e9d170ed420e8e898dba11ce39e86ee836b033c0da802088db11cc2fc846c9d0f33d42498cfc9d0b183c0e185189cff0dfc73f4e8386fa0f02740c4d5098539fe1f883de9cfb07340dc80209cf71cd4382c7410e0939e62cb86369cef1ccc73ac7450e8531de73a8c4f08f631da73ac47d08fe30d2739c43b087a0082738cb2b08fa2cba737ca7308fa29da132c29f04c9) (ReplayFast.packedGroup 6 0x3c9e0cc804f12223cac6b18dc502e614a46e681e11d023c9c6e44f3182ce05a46b189111a913cae4888d6302e63734794c469098d24be0cc8061009e07dc318866f0ce219cc323864b0c9a196c352869d03c2147c2948dcf1b8a30a46e38571048e09846c7823119da009402a43ef92e618cc1ad8089051a36bc68982911b3a002431a8631012e026c04a8d7d1b9233b479483ef046217646e781170a3e372c3168cd31996167466743ef9a26363c13083ef1b8a14a449782fd12d7042c6a443ef9a2618d43188c291d06371c6e184010ae20fbc4b54f298bfa17d429e8561031e10b24b9c29100123ca46e48d9d051a36bc0cc81f7009e0bdc0ef869d0c9a19cc68980611e5e18042fa89730126025c6be8f2b062d3cbe3188411082a3cb66e38c291b893cae68980611d02373420b8093012a042c676497392e624446b1817302ce37347408d7c9e5336741468daf033207dc02782f703be1a7432686731a26018404d840b012625cc4888d6302e63734793c6a10caa1b8c4d4c40b009e131c22b84691b8a14a41dc499d8c6226744d185a513513c960268025012a2182003c06504be02640034f23985237ba790c0a9015e3b146b04f1f9ad230a46b54f1d809a027c10c80930cde19cc323864d0cb61a1c78dc055000203c2746c0391d190ab615680929e3300e402f4f1780de0a9c78ac6691e271cfc35b4f1183123bea787cf0101253c363988686970f18c45c98b8b0b4a2e1a785c0a306ca3b6a782c3651b013c063438efd8e6219ca750cea101e10ab633b82ad0d7b195435e4ee38432338a770cee11ae205dc69f4ee182de05cc6aa4ed7800a0eda003c631054e3b6c35a8007009a01443238d471a9a1a8c61482470ae2353a76ac06300ca358275ac0a7013e33da751cd6302de3522745cd6102de351a4b2c15b1d9d1b1602682e906630cc407889650d8939de37383d492cb1cf4341486180aa216e0498ed70cb51d7e0c483728e4f18cc12088a30b4a2272374c63110c621a42d2886083b33a8c15340099cee0764004863505321ae6146827a8d0b013c31980931db619cc1ae864d06b61a7417b81de83b30a4435c8d031b5a07646c486e91da50766342800904ea374435c8d03013e09cc6df8dad0332013c393806504b618cc3af835b06ba063c4b281d88ebf36b402786010bea0bdc18b81df1dc61d7c34c41d99daa3b6c7008eab03b11ae6342800904e636fc6d681990e4e1ae40a28efb1aea3a2c027810b1ab23ad417e816f10b53a2e35c81451df635d430085f51b123b4c0a38317020e34f2393c685001209d46e88727040236b2393c685001209d46e882191d16340a35cc685001209d46e88ee11a06086434287271b123be46ba86b905ee3b84681804b001209cc6df8efd0c8e1a0c34c89671b5a0c2c6ac8eb502de03c277ec6b90d0a002413a8dd11dc2340c04f87271b1218042fa865b1dc63bb277cc1571df51ae6342800904ea37447708d03013e012c3938d8904e636fc12d863306b60d741488dad0432066415386b50d72191c32686990cbe077c17e8ee31ab13bae01380549dc7012c0828055004e34f2770c7271b1218cc2ff85f51d1636b4770835b0216062408b818f1ab2381c26182fd1c1611bc22d87c09dc31c9c6c48e8b0c0217d408583169d171a14640c03f105b088c02f47278d0a002413a8dd104e636fc77080a3052236b40cc872705ee3c2a393c17b1da51ba6342800904ea374410182731b7e066402780a304b60d9417b82a71d46077a342c009011f0a1c044c635051a09f2004c28d1b7e3bf41438dd1011e097c693825d1b3200fc03e81571aea0514047828d1b7e3bf41438dd104be349c12e8d99007e01f40ad8d3d01020194056808900123564026816f0e4e03c434286870c96193434686730262024c3488eab1bf6382c2028ef880130224047828d1b7e3bf41438dd104be349c12e8d99007e01f404083e900ca00243488dfb0926382c7408e01098e115c37484691be51ba6202837b00a20ed436e86470cb61bbc20f829d0b86016c7068e8d1a051a461f4863118520fd41f98df31bd23804028840706ee12fc70584c3098e132422b8e8a8ca31cf436e44bf880e01440b980930cde19cc323864d0dde1b8420e84af076900266e8825f1a4e056c69e80ad00ca18c40048dfb18520fcc6f98e0100a2101c33f8e0b02e604c4049868d026b1cfc33840099ba2097c693815b1a7a02b41f480650c6a18c44168e010bb610140048ee31c1612fc37486510d2204d41208ca103120a7c5b644bf80ca0f4c1bd8df3031612fa004c1310d1a1a4432586510ce21ba4049800907a520b61f48e8107ee382c6f48eab02e63c02044cefd050e37440538e011d02382c0448d591dd63742044c4ad0116022477e808f051a36fc03286310bfe17d40778eb50e4e03c4342864b0d1a04bc0988241092637ec6148df308ea117c4168c81031612c463a472785fa1c9a780c37902620f4c348871d0dd13bf66c48efd051a36fc7698f01061636b40cc82f71b123b847828e771e17013c100836503be060434c873d0d253c260c08f0781263b5c3494f059e02362404b809d1a4e340c01a891100fa3c0e083815e9e0326347694eff806a017a77ec1451df63b446ba4efb8c6604fa769c6331dce0d6a4a8c6470cb6015242dc0f10f4b)) (q (ReplayFast.packedGroup 6 0x3ca448881f702fa10442b885ab0e36193434e87791b52013c1f7477983ee18d4318877d0bb215843bc87a119351df6318877d19421e861f782438926357a0bec25f04ba096c0328f290c6230a468c8da51b2a37dc02783ef007e105c34d869d0c96193434686730e3616ac1208631185224446b5807d1e5205146fb841702e6024c09780a3015a360c4b28d36824f2444004808703ee0a4431a86330bfa17d42a2812702fa090c42787a10bb6247449f824115ed24fe7a58f350c62326c2d5871b0c9a1a741f78d5f09223692427c25d04b6019479a81f70c6217047a8829f054209045c28ccd1936213c2d1891d127e024c09684b91ae23a041b9493f80ca3cd433886730c961934373869d07de368c6d28d8b06f60f5401f8f36909f019479a8da71bda35b41f784151e861a723d0c6330c623cac664424382fa049c03282911e6a17d42fe85451222002404381f70c6a090c6af819907de1a6434d86470c961ad435282470ae235ac48e85db1ada029c2e08f38848718d4093823f048609ec0be806505223cd42fa85fd0a8a002404381f7127e176c3d0899d109e17042df8f511b4e37b46ff819907de1054118869b1d6a192c34286a5025a091c4d0c59d193d213e318884f00f60f8a4cec0650c6637d47a58da5014e17040cc8685193a25860968b1a927f18d4093823f048609ec0be806505223cd42fa85fd0a8a2444004808703ee24747a5893f0f4236940cc83ef0d36192c3528247048a25844278f030d7925860fb85bf0b3a37e464f8231025a33d404f86848f4318c43d0493f8c6a08fc13d81f70c6216ec2ec82310d7a1e862b8849119351af66d28cf507de027c752424382fa049c03282910bea17f42a28911010e07dc00486350c6618c44c2893f133626844ce82430ae216a42ed891d1b4a35ac096812b0d0a1e84051809f1e063a4c6c1417d824e01941488f350bea17f42a289110012021c0fb86350c6618c404486bd02c225847a6825f0132261449f899b133a1e8412185db02563d146af8d5b131e05f43424f4d80ca343c6848d0b07de028c0b38ee49e8b18cc3188985127e266c4ce87a10ae2109409583e31ad52586318840b082e10547a58d171bda37bc1f1825f098610944ce46bd810e00244b086bd0816105c20a8ded1d0237ba4b0c09f0132042c66e46bd8112049c14885f50bfa1514488808703ee00244b086bc933b18c44cd89a10b3a26724b0cf3512223a047a0825f12c13d060328d0f1a1234847a283ee824f0a4479a8009010e07dc093828d1b3636cc6758415013e3d047a68d109eb3024c0388f578cde1cf43334f41824e3d027aac3f71ea701040404127851a0a4479a85f50bfa15144888009010e07dc31a8ed51b3635846d984151e06049c42785d9046209ec6c6819503c21a6432386b510a2344404c82630555214601a807c824f07dc31a86310b7e36f4118827b1b1a06540f0869d0c9a19cc7a88127109a16744284127824e04ac04982a113093d463198631163a167458c484f8c66327458d812b109d3c0e0858f029e9f00d401b81629e9b009476b805903c2196c00886470dba0eda7a5c411082a37aa7a1c64d025a3d0a7a4c6e50126195c33c4ed78d321a8432386550cb61b8c76b4f4185220a3479a85f50bfa15144888009010e07dc6cd8db319d6105404f8f41123a36d41bd83b70dba1b8c32386550cb61a847a3c059000607827a2c69d02e619347a1c67301253d0631a85db1d6a18cc76a8d611b6636dc67584150b82327458d812d1e7b024c33786730c8e193432d86e11daf3b5c02c4ea181260edc33987310dc136e66de862d1b711af60328f350bea17f42a286350bb63a8435e83ef0d321a74323864d0d6a19cc79c85c11bda35b46fe841502e6024a79cc6330c62332458d824105551af603286330c62369c6af8da9081617040b98cc91636024c12086770d7a0aaa79ac04f00a2368a750c0650c6618c4750840b0b82332464e8b1b04820aac35a86470cde1a6404983ef025a357a750cda71bda0fbc20a86a10caa1b8c1dc897388ae131a1f7c19903c1021e0fb8291001236741f78973010e3a841468daf1e7a3cd46e480a5021635f279ac035033224446b18f350d361a8432586551e721b8c6e68f2f009e24746e384c71e52115c6e285291e7f0dec1dd4f359e6a0bdc0858ed29e7b36741468daf033224446b18087009e07dc3188ced013a02846be8dc91d0208d46e6803f1e72192c34d81e10a5237146148dc70ae23cee2498bce9e733cbc35286e7123a371c2b88493048e0f5c12d8f3787d2020248ec63112393a861488d9d07de0a346d781991a9225cc045804f03ee26a417e8ef903be358c34f80af1d413cae1208b1a935318cc30085f5062e0dcc1ad497387de0a446ce80091e720a346d789a912e63cda4d4c1991e5e013c0fb86311222358c4d481e10a3614a46e28c291e56371c04985710ce2192c3738f291b9a124c1ec8375078126a64888d631e5e013c34e86a10c9a195433986e301263cc40b98d7d1b9a3a044d48dc89e7301947934f379a923cbc02781f7012619cc326869d05fa3cd602789671e4f0a346d749739e623a8c497cef91af90fbe0048f2f0522367402781f70c66344c14680611b5e25cc1ad83ef125e024c7988d7d1e4e352475181771df63734799c18d0985) (ReplayFast.packedGroup 6 0x149477d8ef9031a022468384c304be35544d284b9130d14960458009024e0a444d4828d1b42351c2b886a30822019c04381f70c6a34fc7708e810bb614946a84da18522049c4d4828d0c6617d4300831706b61a8c04380090c6a18c46d0816f05fa3c447458ee10ae23a042ed8d6d0b822b52292c5c10a493686148812713520a3431985f50c020c5c1ad835d02f61a8c027800908220f24033808703ee18c417e8f1d1b423b646758571000e259c55a8cdd0d3a3be43268ce30ce6125475a80929db326a414686330bea180418b835b06ba10440fb86350c6208c413d8ea502223b642b880071262343612e8d0c9db33c846c686c51a613a960c488509b4318d42fe85f50bb214f43d085711b7a26762df851f15a11e863188ad915aa168456746a3801210440338127010e07dc14886350c6618c430085f51a8a0a346cd8571062e26a41ad835d02fa065c150800719d2343c1188ef90bb236ac6af85bf09223282150c04d013e024c76d8f250cde096c687864712ca196c7758d2e832f05bc0bb8d5f1b523ccc77d417d9b3618d431886010bde09ec6c5823505de097448f82e9022234ba093c28d024d05b66d285291bd5049e09389110012021c0fb82910c6a18c476a816d0542148c0be8da518523cd46d184150cca065c2cd85a50d46176c48e8e7f1a1e0f8c6d0825f00620fa415586ed9e2a01ca351c63319522c94120812d0caf3b6415541978522021c33280090c6230a46d1851d1b56195c0cb4665814e02646d3891d1a1d065e00482910c6230a46d184151e6a021c0fb86350cca0aac35a8647032e261c6508089123a176a332c6310c6a097c687891d0bb62fca32bc6310b8216846d3891d0112343c12f89a482fb00241488911024e0a84291816d1daa021c0fb86330c62013c28f865718523ca40be8df91bee096c12e825f082e05cc6ca8d19046200fc67a809f012619cc326869d12ce0bdc1ad8edd1da5195e00485290332013c04381f70c6637ac32b8665048e1a8c35286470c961ad434d896705ee0d6c1ae82a9054e170404c8ded123a345a332c0090a52021c0fb86330b4e166c2d286ed123a022468b898b1286026433246ed810e07dc31a86330bb637b46548b25014e199609686848caf0024294851f1be2021c0fb86350c66097412f8d931a2e08c448e85db1bda3ad420585c10a4a16941208b248a4b066402786330c62328458f8ef3025a191c04986b50ce60abc326835d0d3a0d6c17b89668a4718c46af8d6b0a5230a46b442a182da244476a81270a36021c0fb8291001210442b885231abe013c28f85291ae635a4150825b04ba097c6ae8d09046200fc671809f1d060f040408d6706ea0fa401583d50dda016432b86648543244428f8d730332013c0fb86330c62091c35186a50c8e192c35a869b12ce0bdc1ad835d05520a9c2d0809f134a0a846714523801205b4093808705220d1429285710f4236a47948da30a4614742b884910c6a18c475281a704ba09ec4c341978cde1a8c1238249032e04b46c580930462027c6744525801205b42b889111daa049c04383450a4a147c4ce833504ba12447524ef38cde1a8c049812d04953a9631a8631194a168465085d90ac6328c64985011d7e3a4e73a87029cef37b47948dfc8a4f345c7948d20892b3a4c67243358a3e14942938199009e15c40fb86350c6618c412386a30d4a191c32586b50d36259c17b835b06ba0aa42d089a5194a3a4413d81bf092a0cd40d38cc71bff1404666c5eb1de61c0a4cec00902da15c43d0c6311e7505b64888ed5024e002404381f7052218cc3188d9b1ac2013c2948db318523ca43d08db51b7610440b98493012619bc33886730c8e192c32686b50d1a1b9c34e816d133a077c17b835b06ba0abc2d0859b1949267612d86310a5236cc6148db508220034008819502620f4c6c6814500da344449fc03f00f905b60278411012619c432586e70cde191c35a8685055600442cd83d8824f2444004808703ee0a44318812718523ca40b6828d1b3636ec6b08db5082e1df603387a1009e3ca46dd863302e61df40498edb0ce60d74326835b0d3a0bdc0f147a18146027c6bd810b19d51df67948dbb092605cc033804f1222096c35c8093013e02646758d110ef33c0c42846b984b6019c02786710ce6192c326868d0dce1a740f0800d002204c41e9814507d201b40418d10854318d411886b882db049c79489110012021c0fb829102da05f42b887771abe0a846d4477780ca013c0cc83ef0e37091c2d7c69b0e7e1a92150c009052207dc043812702da05f42b88411047e019431a86310bfa17d40b984930eee326c4c3853d0ac209ec0dd8ca319422894150832b1db50a8631882a516da0c841ab8ab482fb01947948631185224446b58da51bee05cc0cc84170d0a028c04f8d83021633d20b6c0651e5218c4614891103ee096c12e825f02fa16ec2e0829f054205b46b58da51bee05cc02783ef082e3b92121cefd0d3905b60fb8631082215c43bc816d009e090c3bb416d83ee10442b8877900ca18c47a0816d0c9a1a741f78da71abe362c249803f085a2db403e84b5831a0dca0b6c6310ce61c6c04985af02e612d40b684b91aba32246ad8b6d007e063403e477980ca34846cb8da91bfa00fc027808107de0fa41fb869b1bce192c1bc8e7682fb))) (q (q (ReplayFast.packedGroup 6 0x1e5630086311846290c1908cd88eaf0d143188757069a0d1c5c7877f8c661d661b78189027d1d5e48883450cf60d2448886010bea18c43198753862a2ad4533836f027e063424c8ac08cf718042fa8631062a2b6219dc33906760b4416682cb0cf51d4648883148d5b12e46b2467b8d5a12e433d46fb820e0c5a33dc25b1aca33bc3638d151222352c42881571afe05a42f28d35009a03c434186890e7a1c7433d869f0c8a259c0198d9f04463642363c26104be36441168dc08d5b12e46b286c71afe3be468a80950d591b1e04e86ad8c72012c02a865b0cba1cf439f86990cfa259c6cf86451a2a098412f8d9104423702322c6330bca34d40658145027d179631985e48c7318cc01280271a2a34d42f2c0b702b205022f1c18902c912e614a8287000d125e166834d067109a624a828d068a18c4319829500120a4424b87590eae241c1208ef31b3633ac6da833b1d8a054409f809f079a0f4436380a91a6205143a280270d5a0aa432d865d0e7a1cfc3228669002601c40ca8268892f12e414a8009068a18c42f185e50c3a187c309863906721b3436b86fb092e019c2088905092a0a341208ef319d636ec7628911013e3a040548d471a1a021a25cc2950012125431884b9053e167445a82990c62126424f88f9096a1e5225cc495051a0d1431884b90ea20b2c19c86cd0dae1d3c32084b10ea6240c47c8425093a23423a9c241091a36d225cc29500120a342f7860105e2054476a8d6b0822125414685ef0c0218c4004829105de0bc402181511de6357c6b08ce31206097c04f8d090c8e12e4040842509851d0e3a287431d7d1d4624a828d0c6218cc43e82410522366c6758d61013e3b140a8813f015234c40a2802701960aa4374c67d0e7e197224ac28d053217bc30085fd0bea18d431886331db20a5400482911dd621a442c885f10c61d4c3a886e90b3a16a42a2886710ca30a42ed877f092a3bcc0a88911062e215c19082f110a912560968657013e028c24a4ef39ac215c46b5477f8bde17fc02f8015006e00d401d8ec508a6058c42e84a90efd3bae1488ed90402083410c8d8b1e3233a2770c2011b493b761008d5e9d0f3a1c671497f840236a225cc12d097235c24b6c631134a262c4bf896d08be0f346f54ed985320a540034ea5821608ea093c413081e049a682c20f1b15054605b8ec48297052c0a88d05028e34220a8c151029234aa0a5cd2d1ab6052c6854df19b0605a46a74d0d9af6059c0b48d611222351a393c0f1015e02ac6954135848e024c09a86a48ccb19946868d108d0b1054208840b07e63bfc68c464d8c6236d46148db28c8f013c04986730c9a1a7433786470d6a18cc318819907de259c342851b05ee1c9c1ad890706ba16841574da18c620f8c1f983e9004a01c26abc1990a520792664c04f12ce078c2948db2933b027c04c8cdc8ccb098c12f8d8c8cbf1a5432ac7310cbd0cd63188cf5185233ca154c04f04063baa150c5711b4905f63188411082a049e6d28c291b45021e02680931e0203e2003c291001207dc0438127066a05f40038da4832f115c22f84c71b51001e3188c291b4610546a2804d0cca18cc30085f5062e26a41ad835d051a065c6cd800700ca343c049891d0cde369c32385c10d6a0aba0bec17d024e002404381f7052218cc31886010bfa17d4027831713520d6c14682a118520f9c2a2801d06ea3b141548d4d1a8e105429483ef0d42195437183b68f8f029c04942a98c6230a41ae81f70c660bf41548db31ac214a45598a51025606243e342a9809e18cc4b386990c8e1ad44ce80a701320fcc2948ad314a2167412082a885430a4409389a9051a18cc2fa8601062e0d6c1ae804f02fa0cd4004808703ee18d46a782a105fa06640ef86990c8e1ad4427899d013e026467a8d19046209ec752499d8c660a9c15782410b3a295a427c6350bfa17d42ec853d133a37e234dc7450d8d192e28f85291be114961bf840282fb049c14886330c0217d40be831706b505f6093817d0a4a0a346a3452582fa0cd40938291001218c42fe85f5054230a42a28525051a366a292c631185218042fa8317051a355c6d942a1851a36d20bec335024e021c0fb829100ca26a40be8d4f1b4a01340cc82fd12ce1a6c32586a5048e096c12e825f1b2a3b6468c417d8522049c4d485f5047e01941ae83350012021c0fb86310bfa30a41f38545003a3b14292884f1a8a05f46d18197046210541508ce8909f17d42fe8631185215143008317047e07dc31a884f0bb6106448e8e811dc233246d083f31bde105c0034da18c62355e2948d2585fa2b3a664c23f1a9a341c20a8006909f07dc3188d251a9a14a46648777109e097c6834d258bea180418b82fd0f4114962fa8601062e18d42ec87a11a4a0bf429243f38c6230a41f18d1707e637b2692c6311b4a36ac61485bf1b4614746644b878146027c6724b858c6a18c42fe85f50bb214f45c2829f1992147c6928ef91ae52e163188b85170e16845c746a39e260aaa292c6350c6217f42fa85d90a7a355c2df851f19910cd635180090822049c04381f7052218cc30085f5062e26a41ad835d051a36846a38525000e341c77c8d3f066a096c12e8d431db300fc76e43358ae2019c0fb83350eed14960048127052226a41468da11a8e15c431985f50c020c5c1ad80870c62) (ReplayFast.packedGroup 6 0x18cc0d0889f120e18042fa8345069a1a8a37ac7390e6d0b4631881a105a221f430085ef05e2031c37a82208e9b19dc04946f5820a1bd2380cd651222352a168c2e5044218c431981a1113e241c1688d3f1df2050c09f801b002a02dc69482e91a86073c0c488b50692023c6a542d1922208840d085ef0c6217fc08681051ade114448288dd064211ec44a80ff11c9088631886330342227c4838221068a0d243bb42218c6218cc0d0889f0bde18041108d5b02a2217c178874710fa1d0416586c906710886110863103420b44319889f0bde180442f8ed30e8e1d043648701018e0bc435b887c8e0318c40d088ef120e1bd448880ff11ca12dc37cc4c71ae11bd669f81511a510d7637c87010e990cc63a086f485a3088431982d106ba0d6c077898c85a305a40d0885f0e8e1d0436486310c66068444f89070eaa125c19c82d105960cc242fc63111de241c4828ebf095a12c425b88f911ca121426d42218c620684110877786de22d235bc2cb067108866b2891103420882351c3151129088631886010bea0c5444a8325120906860d082210972217c48888651a961adc6bf8169009a37043198143027e007405b816511a237046d88065014618c41f38dd710d20a4c6cf87770332146c12385b90d4a16ec35148699b8236c403288691bc123464888d4b02d20134318867d00f60a3c1f18de11bae019c434c4111e151ade43288691222352c0268dc10c6218cc0a1813f1df2007405b81451a2a34d40308099005a01bc334873f0ce21adc468828f07ce0aac6f08dd70b8210446ec80931d0205dc6ee48d18bde18042fa86350c6209f44a9831505e224c418e891e90d33704319835d06e2050c09f8ef9016e051468a8d3500c202640168f1690cb244443488650c0217d418a48698c0217d418a875386ba18c4319875290bf12e431886331aca217c434835d0ea71dfc3a98e9090d312e46b2885f044221961b686cd8c6218cc366485f897218042fa81eb062521662e08b1e8e4f18c43198941134a0d244a9471b809e358476a81990e36259a366c77f15d508860d084b905620882114c1ef062508863938d650d9a17bc30085fd0bea18d431889a506920d344a989310586268c1898221045207bc6b98513133615244cb477f8c621dfc1a3834d171d1dfe3188ad90692299a393c9110c661d6430085f5062a1b34318877f057e2694498895306921c9c6a5477f8c0217d418a86cd0bde17f431a86310efe299c5c58b8f069a352c17e8d9f044208a42898ddf171a15545bf477f8c0217d418a86cd0c621dfc1a4834715b11dfe30085f5062a18c46a5872712621dfc11781bf1bbe2b2456b855515a91dfe31885ef0c020bbc4de832b15ad1d3e54d84a115811c9e2f786010c620bf418e83251b3e08841778a408d9b18c431982b11281068625c86cd03421c9c3a747538696294a3a7cd650c6218cc3a782b715d51d3e74885ef0c0217d431886330696294c189822105de27241958b208e4f18042fa86310c66244418a8a530efe2bac1928b208d9b068425c86cd04b619f44888e910c0217d4318863306da0c545758a53069637046d8836504be1c9c6bf46cd834212e431886331aca358c1b6835f15d51ab631a84250bb519ee15785bb0b71068625c81a08c8b06b413542cf8c3a12cc32041a18342359476281a10c8a35944888d4b009a096c33e8db10d5a367c4b386a10dfe1a2c33d82cf0d9a1b5c3a780a901e203d40bb861d0c811ab612d867d1b62244430085f50c620c543568dc106da097c5338d1506ca3be46bf46ad8bde18042fe86350c6208841148d9105de144c4de81ad159119160d086ad10b21d4c32248598972244417e8d4a90ab375c2088de08cfb18c431988548c8b244425c8d4b009a096c31886331b3e21646c882230336088467782591b8218e46d8809f04be015468a865d0bca1cfc69a867d0156191418e83211719216676286010bde069c17784b90c6202dc69a82e913b60c94520475389720adc1b647279df23452356c6ad034318c41a2872703420d341a38b8f0ea63584141836c8ea718c412d863312221d4c42ac2590f2b006c762475385f6351a0d0c727068a18042fa86310c661e541a481a112221d4a0d0c25b0c6218cc0d047958e4e0d1412d86310c6619ec48881a19ac2068419dc19304b10b3e19d83450e4e0cf416782cd0596068448885ef0c0217d43188633062a26f43abc2f104c702dc0a141a184b618d431886331ac2096400b801f033a0684141828f07ce35746af8d631aea35ac131804f03be019c2088d090d42020437f83e90cee1bac1ea83791ace0fdc6b685db014e1704049834f19ad1c9e1a287570f2a21541a783490e4d215e01580588e4f215c30085f50c6221641168221045e338c1898d5f1ae6012c533896715ae0dbc350862d0dfe35bc345810d02261c9c69f48598c620db459a485784b617bc30085fd0bea18d43188d5d04ba09846b18d0905de215c18981ef045235cc2898859147228f42a58a4090b3096c31881ad05d22dfc695896506dd215e3188a67137a0dbc17489651a5521561a2863115b221546ae825d1ac617bc30085fd0bea18d4318831305de08a45218513035a331a42ac3450c0217d431883130442358c1b6835f171d1e563ab8631069a0d1c5c78795068a0db411082f91abd)) (q (ReplayFast.packedGroup 6 0x371a7accd1904fa3ce612f8f36897f12fc79c82951bb93ce6199828f1b7512fe7c384bf052a3d9a25fcf87092604ac0968063009618c420984bf08320a5479c8f591bad12fe2498f870c6a18c47c483e307ce0fa41ba837f080601a414a84bf1e713e2614a8dd69f0f0ccc7c3828f1ec93e1e1998493025604b4031804b0c62104c7c38419051e36d47bd8f5987c6025401283e91eb13e1e24986311f0a0f8c1f383e906ea12fc1478db6897f018c05084be9f0b0a3c6da4f8388ae03ca7c0ce0b08be35627bfcd21123a37f27becd27123a380279ccddd1bb234542498f389ef736ec6888db7092624746da4f799be636047a0840b02920fca7bbc00500ad3dd66a58d4f1ee73d141ec4ee38cea1c7437e86710e7e1b9c6d8864d1af636ec6df83d30c760fa425d84c9099a10a46db4ed18c763b8a3aacd891bc23b44199825b026e003412241479b6235ec0a38dbb1b7e18ec25d817f0eaa2dca7b8c67901253dbe6aa84931a9d3db6705849313053dae6ac84111a9d3da632684111b7d260e31889829ecf18c46ea8ddd1852124c6eb4f658c9a124c6dd4f6388be03ca168ced50c663d8c5898137015e0b427b1ca3d0666351c6dd863b08be12f27b0c3e907c5051e6bd81471a613d7e02580f29ebb023c779cef31ae90f662b883d89eb7359c01580569eaf115c7a6c0af01e51f360a487cc9e9715c42488b0c9e8b0ccc0078011026e0f441254f43843a3cf60258f3c971f30a46fb45a38c62167c2d18b8e9e833d2c6f9840d1bf53cee33780929e7324746eb4f3786c60ccc49b4f338126195c337873d0d6a3afc6d8825d1b213cae76a8d6103323b9278fc631081e104c78f4dcf9b9e14bc6e24f258c62103c2098dd71e4730a46ea4f219e4637da78ecdb7078a10b42ea853c9e3718cc31d8333091e2c4a78bc57116193b9677281e0998f18c42088415198d3c563a0872d8e5a17aa336c06f0cda1a8266bc63319ae0d1c1a58b129e2718cc5308b73069a2b8a014c04b03fa00a402a4f0d86660d4242dc85b00b53c1e1be83be9dfb027410187609dd736fc4c68d989dc715c46fb4ed9804a009c68785e51a5d049e31881269d7f0d8c1574eab85f6375a748c2fb1b611d860258d6f0dfe1a840ef800d00061d826b7c04b0cc61a2c78d4417882e3aaa121c24303c5335e3198abb06922932663cd83185236025c5c40f01252e166e083011a912dfe3a98aea964319dc12286ab8dfe1aaa51eca3d1ae926360ce898c94871b841da4a3d866636fa51cc2831b351b9636986e493933d5c04949a5807e09cc0ce81ce8dd31ba4065499b815a02ac6af89111a89265e6d783331b812636318863304da09624a9c0430336073a472c04b012a01bc02b866b8caa19aa3cac0af01e108860328244811f09a4064822111ca244430085f51df2023c18a47579d8a02dc0b242218eae254c064891104d2088430085f5062a0a1c10c8d8e8eaf032411081f70bde1804319898d0f2a1d5c0e7498d8c6600540a149538426088248fc63511f30a04141827e91cb032402988539222054408c46c98e821b2239bc04b013a05a40c080f11e1a1a52064c8531ac6032469582210e6e0444771473790a6358c0648d2b04d208843188d5b11ca23e46718115020e3b741b98d3f04360d946b9873716c123e611088530432358a472c0ff1ac618042fa8edd11a30a4418a489f806e017a432c6010bea0c4a429c28704d218042fa8285062519b637f866c8e6f35bc22b845d1ad214cc1e240c984d20884318873706520cb4064886510a60dcc5c64853818e0884134873706520cb4064886505d235740af863110a6052c434c275127d219630085f5022e0434671831504321c6a064c0c70bde18c42ff845118be2e3406488530312057a39bc0c70c0217bc178873690bf063c27047378c6227ba351c5ef0c020bc2329c6ff0ca50b466aa863b1ab109a639b82d104d20d3435182210bde180431882f1063e290a39bc2690ea61b34318863315b22ad439b8189031e04fc56084b1098635c239bc73704d11dde00a803502ca0502351c2690c661a8c05b814102aa1cda3accf0703091cde3a986cd068a0dba351c2690ea61b341a2836d04d20d143a986cd0d46338c1108207050a357a351c11106dd0b4613487530d9a0d1416887371a7e1a8c3aac10506dd1cde0a886a38c6618c42f786010d460bc44e446a38c6218cc529831f04410b46318863314a60bec134c2690c620b4411085ef0c021a8c4de82f102a20a4476e871b850e358a351c63105a208841968ad684d318c4168826914ce18cc3ac8d6485a31a8c11085ef0c0218cc38d8d650eae0b4238dc1f71da60a1c148871b1dba358a38dc2870bde18040a88ec51df20bc400d80150112073a351c5ef0c020bbc168c2210c620c9c18f8a4084d30884318832f06462b5a110c5ef0c0218c431981a10d4622d41108143016e09a444a831d05e221f2134c2d101de18042fa87550629088631881a1120e18cc44f86a3116a0d2411088ef0c6a3594143835b1ac60bdc1468291052a35846af80090e36096c14f825d04be2e144818d5d1a12176c746891d04d11a8e16881a10c621a8c39b8d650eee225417e82911abd1dde35187371aca1d562fa860105a203bc7764737844218c40d088ef0c6604fc0c6849911f11a8e16880ef0c62) (q (ReplayFast.packedGroup 6 0x105420383cb05261a4631883e706fe130c1f18333047e0d1431a863305121a4448e8e81084a09f41b8873715f224e414f8ade8e6f04940b086331a261f346be46918096369c6e48de5040600ac02c865b0e7a1a6439b43cb8c6212fc1f18063024a18cc3488f7d1c023a046c481610f9904a625f82490986132426384570c620f9c1bf837507c60fa461486ed02e2018c02580930cde19cc39e87310cce1bbc37086871e8e378c01581291f6a0a146e2841d07e6097c0394129849218c425f83e706fe30a426183e307d20dd426384570dda018c0b8804b012619bc39e86ef0ce61cc43708f471bc600ac338873f0c92199c2648199002604a420e8da084931bb41998171097e018c0258efd098e130c22b84c90cbe09246f58f291a9e02bc07986830d121cf438e86930d520f2c1498dfb081637d47408d83030e0d8c1428dc68797353c1a286010bea18cc6d2831b03320c041258a570ec216a41018dfb0512371a124c4bf0dda3bf432f84c309920ccc0b880630c6218cc208840507960f3c580875305263edc70086830d123a04212873d0e3a362458f86930d520a140c38249053e37423a9c6310c66130c1a286010bea1d4c1448f411f2a36b479483010636294a3a9c3450c0217d431886331f723ca418d875315d63eee0c783709f730d1431886331bda37147408d8106e23d5e1b18aea8cbf130c264817100960ec420684071e8237d47408d8305120a4c6e38da504060d8c02d865f030d3bf60b884bf00c6012c04986730e621a1c77e84911bd63ca47ab8d4e9f6f131c22b804b1e9a3e527d6ce771aa13eae025851b1dca080c1058dce9f2b37cc7948d5892ff05c4031897e9dfb1bb403181710096024c33987310dc219c439f8333097e131c22b83b50d1a018c007849f025d37a626484228e6f0be44b346ed82e212fc03186310c661cdc1e48c2907c60f9c1f4801f06fe3bf47a4828b051e0964141825b1bd2260c6d18dc51bc6102c101802b07e61bb47ca4de9882a101c6f48f7d1f3200ac33580729e930f241a281250c9a10542038dbf1b6e24747408d1102c20a246bd8371029236bc1b187dc9dfb131c22b863107ce0dfc1ba8c2900963bf4145828f0506024c33786730e7a1cc432d86e11f323d1c7d88da29e8f012c1da4efd8c620f9c1ba83c9009619347a48fa88e6f05c425f8e090e6e3d1c20a8f41081610447b48f291bea0a2c7b58e8102fa0c046c18efd0506371a7a3c171097e018c02580930ce61cc437086871e8e0a2c6da8fab1b663ca47ab8d469e8f1cdc03181710096024c33987310d0e12fc7d782831e8e3ed42488deb1e523eb46a74fb58096368c7948d451eaf3d5c2634fb380962e1407b8d489f6319bc39e86b50cb618c43198dc504063e5412d8259033a00a46c94f95854e0aac1b185c11b023a046f64f4780c605c402580930ce61cc434e866f0e7a196c1d88f951b4a05b46e382031e8d3e56031804b012619cc39886e106f63e527d7c06302e2012c04986730e621b846da8d9b1f5e36cc7948fad1a8d3ebe025837b0a5225ce4b983ba8e6f12fc70483450c0217d431886331b7e37ec1458dad1f5e3d0420283cf1e52380418d8d591d021d4c05783011b12294c09587369f5f36fc1458dad02e2018c02580930ce61cc43708fab1be63ca46ac8fad898e02bc1808457010d3eae1bd8fa980963e564b983b49dd719bc39e865b1b7e0a2c6d680291dd5382614981710512382479e8f29051e366c6d78d471f0b080c7bfc3010ec13cf679e8f77881a3e12704c17100c6012c04986730e621b847048f3d1e87131c22b817100c63ca41478d9b12fe351a79ec28f1b653826263845700963e141bd83b492ff02bc1808086897f17f42fa86310c6612fc2478e0b1f2a30a46f78fab1c12365c6ee8f3d025a0a1c6e68291000e25fc6d485450a52227279ece0b1e7a0a446d44f3d882a018c0258199050e14a47d48ee49b2f382403181710666365a704c09501423dfa6cbce0b0c6230a46f784150096024c33786730e7a1cc4333865b0dc23ddc7d68dcd1b2e2c946fe891d1f3a3482592c6350c6218cc20c85c10bb62c946f3c5a5163d365e02580930ce61cc437086710e7e1a9479e83b71e8607dc107801106ee38246cb82451bce066c286804704b6074a7d6c6311852382c6f784150096024c337873d0cb619cc39886e1050a3dde7058def082a012c6d485291eee0eda7d5c4bf091e382c3188f95185237bc20a80631b760a2c6d485291f5a0a346ee81711f553eb62478dbb013e0a0c6e64fab851636a43188c291bde0a0c79e8fa9840637327d3cda91c1617f42fa86310c6637bc7d2c5451f4714a458c4fa1869a16840f14f9d84be3e727cfc59b17e93e767b08f969f3718c42ce85a11ea204ac4264de1801237827ccc04b1b5a37446f4820310ad3e5e01280729f0f027c7c348619bf617f42fa863310c12c76101864690c315140b68b1c8cab0be46d244bf80c6012c31884bf091e3e54614828f07ce37bc6dd837f1bce00ac4308dfd123a348404a8289052637346d4825f0332080c12280590caa1a9a430c06300960284203828905260a546e68da91bba080c0b888609f2b123c2488df69f271014025837b076d3e4602583b69f1f027c04a8d129f1b027c20985211e853e2e377841e9f13080c7724f87850e) (ReplayFast.packedGroup 6 0x18c420484051e410ece094863305120ecc51ccda91b5a18ec589833314710ece03181710096024c338873f0d1a19bc39e865b02e204a4031804b163e0ccc09b800107652c7e0948eeb0c8e1b4a4d4c6331bde37cc31d8b130666240e1418db2913b012c049866f0e7a196c02c80031dc9216e1ec83dc8f3318c46148dd70252018c025863506ea0014007837900b204c46e9820b03fa05146ef8d910a1a011c43483ff07551b4e1418dba8c8f18ec5ea44bd8c7612f21d9c20700b10b460b88063009600147a280591b6607f44c68d92849704a4031804b0bfa17d431883b1080e0a242a2824b1bba367c6f081730a52024c64f8c9b0cde19cc2ce873d0e621bbc370842309660ee2125c289080e04a40318125009618042fa863102e2024c33886730cea1cfc398871d0d1a1b8437e83b908ae0ecc1f3801d0506092c16843b38ce61cc437086710e7e1b9c2fa83b10bfa1514203812900c60ecc7c8864702da14a41ec8a388c8f04a43198eeb097f0ccc57a43b386f60ecc6fb8dfb0c76327a1dcc3b1076a0ee41ba837b1d3a05b46fd43dd850636c2125c313020504a625f81290496027404f80a10cf20a1c3a9424b84960a4412583dd025218c46ea8c29052621543cc424b8da60f7425f84c3098e12b4125885b113a191c74084d112063ca44d44b1b8d26061a4a1c0af1ebd240e2fa85ff08e203fc76946478b32001c03186311b4e37246f68fad040630a40b78df50822191c1468db6913b0a1c42dc24b0b320f7409486311baa1e646148854849704a46f08295097e04a426384c30da60f74264845700c618c46cf8dd50cf230a4794828f02ce375c6a58db10f320f3c05781991ebe1a0c344873d0e3a1a4c35481830256092a369c1290da60a4c6f0840b05221e623ecc48508e11b4e20c83dd097e130c26484c708ae04a431a86330da637842058799050e176c00387cd1e521f642e0885b02de04b46a282031141216e2e0840b00c6012c049866f0e7a1f6e37784228fb3018c0928d9d1d46352405782fd010d1f3620c86350bb617f42fa86311b4637142a282030b821f6a3ccc3dd097e131c22b812900c6012c379cdd51e52352c057816f0de3024c78080f28da704a414483dd0c620a546ea86d3185210146eb46d387ba12fc09480630096367c6ea8dc104063ca46a5816f10b50f7625f84c708ae04a4031804b07ba1b4c1498de10522105433c8167012619bc339873d0e62196c3708057000a0ed2369c3dd12060ec409484bf00c6012c2fe85f50c661b4c6f08545082a242c37087310ce6024c0b3812d0ea619e400386f11d0235e4294820311391bc62fa83b10bfa151431a8da70bb614a412446d392060f74369840d097e04a40928635052a0a3c6ec8dc11bae36c448e8e811a2a09f40b08d7f0292097c3cc46d387ba240c25f84c708ae018c02586d3012619bc339873d0e62196c37083b506ea00141bd8e9d00b2371c1018da48da704a425f8167052a19e66ec8e811afd0f7648184bf0986132426384570252018c025840707ba0a4c6f082911b82170421186f10de61cc436986e10cf20ee4049812d16490f762038903097e130c26484c708ae04a4031804b160237843e6812d01261f641ee47cd8bea0ec42fe85450f9a250a580c40700960a541478db11b3e37040cc820316020ed41ba837b1d3a375a580c6310dba1b8c39e86ff0dde1a8421181e10b76146c2dc4903850a240a57cc48509c124e628d8938920704a425f806300960a246f084151206242c37087310ce6024c0b38af9050e35fa57cce81050e3762485c4150762131c22b804b12160dd41bd8e9d02da0ee2485c4151f51240e09482891bc2240c29482871b3d240e02584bf098e115c26184c902520ec41448de112160f7420a85f50bfa15140318903128710547a8893987723a2421143dd882a0ec4318866f0ce61cf439886ef0dc210741da83b907d20dd41ee816c921704a41d882891bc210542fa85fd0a8a12fc26184c9098e115c031804b06f60ed436e86e10e7a1cc43778673084610741e68901120704b404949018b7618c43198b230b4209223edc9011206169448547d98ce61cc4370866f0e7a1bbc025837b1f260ed429484571b3a13042e08de88f9b14a45928d9c849318cc7a88b1a825312fc30085f50c6218cc1a28129013a027c04a80a10ea61bb41998249050a0fcc3e68e811b0636046bc8f2905120c6c6a08d89060215c452947cd868a12b430085f50c6218cc6fa8e771f5a369c18d83010512294c2b88e00849312fc094809d012a02843e6809f0ea61bb419985fd0bea18cc1d88285051209247be8545123a369c2948af68f9b346c7408d0a84930ec42fe85f50c6218cc144854504923a046c18d891af215c47d142499bea38042b882488ea735f47408dc88ddb1b6c74082831af51b6e1418db687970a0c6df4249876217f42fa86310c663e946d34129897e18d431886330dda08fc1998249079230a409483cb0db60a146e2873707e60a4c7dc806904be260c2d4827d12851cde205829313051b6e31884bf07ce0dfc6148de309860dd41f183e91b461cdc1448dc5040600ac02580590cba1cfc36d849b07291cde31883e318520f2409285fd0bea18cc4c1854508160fcc6f680691d0210947bc81610fb23e6c3ed43cb825212fc12486ed0666))))) (q (q (q (ReplayFast.packedGroup 6 0x196c02d8799130636b4101800580b2018c02580930ce21cfc373868d0252008c0028001000600941e981311602349c1f4814504b602125c7c6311bc237546d885c11852328251ecdbf147a345a580c0630096024c33987310d3a04a41018edb03be0bdc66b49a18b8218ec65449398bfa17d46f985451bc51e6620c814f0c6a02c42ed805b0252018c0258dc11b8a37445c781710516024c6ce86730e621a1c387872d8ae63732387c4c708d2115c7d945738252191a058c2950526016c058817102de05cc6ea80b39e52352a058c05b083215cc0a7812900c6012c31880b11baa367c614828f0406375c6d88093033219c47d5873f0b721a3437385bb0cae096c12f825d1a2a364401f808100fa0fa40a283d7048204ca058c41900b616640a7812900c6012c31a86310c66024c338873f0d1a1e642ef85470e5a0ccc5868b13026e003405980b112722c2c274861b0a563c5438749398a5e3eac6d1479980c6012c20c805b0ae6024c338873f0d4a1a34337873d0cb61e64396c05b0832364c2b9c599029e04a4031804b0c6a18c43198dc11b8a05c4614828f1b8e0a4c6d789971b3a06645868b131f56024c2b985b9161619c42ef861b0e7e151c295868d0e1e04dc3a080b301621cb202dc419029e04a42fe85f50c6a18c41d88b010bb6016c14880090a8a378c51c8d9d0a52108e4d08c9a80b710640a786351602176c094804b00b60a2c5c7842302e205cc6f084c7098617046f18457099224e2211cb0100b60a2c094814f083218d42ed8b8f00c6012c31880930cde19c439e873f0dde1b9c2118de11b6217043aa841f1ec2375a211cb0100b60a2c031804b012619c439f86a50d1a19bc39e86ef0cb604a40a784190c6a176c5c784230f330ccc68b44239b7e170465484230c7613242618dba80b710640a786351602176c1d8812900c6012c2fe85f50a8a016c04981711bc2378c6e0405b876217d42fe8545083218d42ed866f0ce61cf4398865b0dc21e6422b84c71b42016c6f1c5c11471016e025805b1b5936861d885f50bfa15146e08d9d1ba2373431d8529193d2c0614a814f052636040b88173098e130c22b84c916013606031804b1b02024c337873d0cb60ecc6cb83331b3e016e101805a9b2f04a43198af48767018c025814f012619c439f868d0cde1cf432d823f0252265c1d94d819b02364e14780630096024c33987310d3a19c439f868d0cde1cf435a865b025218c46cd8db10406227402c851b0002000c2dc813703be16ec1a382ae9b03053c1478dae9943375c2b88ca09a2f04a4031804b0c6604dc5878001001a016414e8244971f18c431989971ba22c34589859d161d2c1e6e6845f1a9128e63188ca91942169464e49a98b820864478414f850a053a4a1c633066618ec589490388ae012c6d984691e9a351a42dc6310c6637bc6dd8e0b18520ccc78b8df68fb704a40318e0b1b76365c6fb875586f60f6220ec63316262c242598b0682e705c40b98ddc84971cf432d805a829f0a1c0a742438486024a0a7c1290c62053c125828910aa0ee4791424b8496053c0948063009610746ee867902ce0a2426383b908ae024c6ea86731e521cc46a58687128510760a7812900c6012c31881730512378404986710e7e1a3437383b91baa30a46eb82831b6215c41ec83d7001e12ac09843b99bc2367c2fe85f50c6218cc1d885290a8a326c5858c9f0b3a0a0c64e8db1056a09044c2414f849604a430085f50c6205c40a783b909860a24264841d0de630a4794831b1ed6335c3aa817d06022aec2d48ab48eab38047db8e810d06362439e8b1a8de704a40928f411bda247474081611ef21fe220ec129024a18cc20a8283147a2bd21dcc6310512105c705841508222e3c4d4414f82e2018c025814f0512024c33987310dc21a1c1dc890b1f6a053c125817100c6012c0948289012619cc39886e10d0e0ee4485866f0e7a1a4c32d84c30992131c22b84ad0c0217d44bf8fad1d021074794831b1a82335c0c3441d9b02060c01481450292364c4348d168773131c22b804b07723eda0a7c1290c660a2451c817100c6012c1258289012619d438e86fd025218c4319814f076230a420e86f306662c347688b128de71b4c0b88289025217f42fa863b097a12ec22b84c905063c7220ec17100c6012c04986710e7e1b9c352868d02523bac4c1833303323d141e98133048a0fa4036814504b6020c693414f825217f42fa86330a8a26a40a785291616327c19982d18c761b4a0a7c6710e7e1a9434681710252018c7758333033204cc09b82450eaa02b412d8d3d029e2594693424b883a0b446cf824b0252018c02584c709860a2422b84c91bc21bcc2fe85f50c620ec43cc85290a8a1b7464f8c9b0e7a16743ed42d185a21076203840b080a0a244c142d182e2092c0948063009618c426384570512024c33886730e7e1cc434686a50dce1b84343879905a23edc7da8c291e5225fc7ba82831f5d0b4626384570512018c0b8804b012619cc39886e10f3219c439f86e70d4a1a34337873d0dde196c26184c90c62368c6f9841d07d20b441f18dea85a304a403182d107b2240a3ccc04b07710ece09b800100ad092e20c812900c6012c318824b163e0ecc6ee8d9f1baa05cc6148dd705123784049866f0ce21cf439f865b0d1a1b9c3cc885a963f) (ReplayFast.packedGroup 6 0xf5e3188f20876718042fa8de11b7e382c1458e8106e236241b183131e250a9e000841700b618c47008dfd082a10443798c291be900467978dd0800b00041478db1000a19341e4840f1c1236ea002c4131eee3d246dd4001829e04a41d98001000a0024148800700220864150c04b00a617f42fa86310c66226c47a88ef0b4a09042b8859d11da1af461485448023053c00080050522001c00483b30252018c092804b0bfa17d4318828d1b36080c47a88ef0b4a16744768545076219343be8e8b01261ae432b4005852a00061d9805b0252018c0258631097e000414580930ce21cfc34686a50dce00141508423054e37846ea8c291bae15c41ec83d7001e00441f48131048e051412d825f01063452153c4bf00c618c43198333161a04dc099800d015a02bc0a2824504b6097c12e83f3054e3dd44a1857110b63ca46f544238542001402d84bf00c6012c1d980930ce21cfc373866f0e7a199c0948631084637646f087551bae24747ce8d1488470a84002805b097e018c02583b300020a2c04986730e621b84338873f0dce1a9434681290c6218cc1998b0d162604dc099800f001a02b40a2824504b6097c12e82a7128616944b987da854f34f46938d99008601f2150c00500b612fc031804b0766053c000828b012619bc39e86b5025236fc6d8863106da0d7c10c8b6d16e6167415740058526000602d84bf076604a4031804b0c621f34049866f0ce219cc39e873f0e62196c34686a50dce1a742118005000237546cf8de11852080c6eb83ef07b2146c1bc82979d06374a000c12900b612fc03186310c660ccc5868137001a091412f83f300020a846d6400180b612fc0318129066604dc000804b04060152002c42300b612fc031804b012619bc39e865b076604a431880051bb237546cf8db11852080c6eb8799012619c439f86e70c6218cc28d8ee50326004412c83d304b60fa432b85bb08550016211805b097e018c02587cd012619dc37f871f0cea1c7437e86730e621a1c09480051b5a368c7da8da7097636a2002c42300b612fc031804b0f9a024c337873d0d6a0ecc0a781290c6218cc1018297054e146c00285ad10ae32942cd865704b60f0400f825890af18c431985a50b422c341a482ae8b5b080c337873d0d6a18042fa86311f6237bc31d8ca50b3616b2002c3b30406018c02580930cde1cf432d800513050a5e3e6814f052d0a9e049866f0e7a1ad4318863304863b9417b819319ae096412d82a68847016c25f806300961f3404986730e621a74338873f0d4a1a34337873d0cb60ecc1d8842310ae0ccc6cf8de1040614a41f748578bea17f42a2814f0252018c3188633161a2c4c09b81331616003405681450b4a091469e8f9904b6097c022864780fa349a211c5f50f9a17f41d8854500b612fc1d9812900c6012c31886330846367c6d88de1040614a464d8ee5193e064c2ce84bd84b2096c32b44238252016c3e684bf00c6012c04986730e621b842118dad1216191c6d444238252016c3e685f50bfa0ec42a284bf00c6012c04986730e621a74337873d0d6a0ecc31886330406240c21185bb0cae0abc12d8cd704b20bdc0c981de884717d42fe83b10a8a04a431884bd0a52108c51c44bd8252053c02d885700c6012c04986710e7e1b9c337873d0cb63e6473f8dfb06f612f2481c3b10c6636fc664852916160d3464f48578bea17f41d885450c6a18c46d385db1c0214a42118c9c8f9b016c25f8d808f333a0c42b8dd28cf7012c04986730e621a74337873d0d6a18c410189671f560d2c33d470f851e36c22d6c2af0626335a25fc17102ce19e40b944bd87a60fa421543b380b6053c09486311b920ecc25e8dd10522001c6ce84bf01620a346d78571040e23ba25fc2911b3a37442fe85f50c6a18c431983b10a52151464d8b0b1e4e08fc2b882411b8e261448e827c897b0a541d9c05b029e37240948063009637040b884bf1ba2024c33886730cea19dc39f87310e3a1bfc34686a50dce1a1c37e871f0766371405884bd05163dcc6d744bd9b8237440b881291b3a1c3c6e684bb897a18ec22b84bb099210b42dd85ad0a360f121d9c14f1b8205c4031804b097e024c33987310dc204a43cc828b07651e666e8890b1b4112fe0a78dc102e20a3c1d9c3b31b5d016e09486010bea18c4319805b080e102c2028b1f13061cdc14a84bf18523ca46eb8da50f32382225fc40b080e10144c18b1f025218cc6ea8deb051e12fc7a447998636353c059c33306022932058c6311e59016e20c814f025218d405885db0166002400389a900b6053c05880b30522002400387cd1e4e18c46148dc702520cee2b88bce816710640a786350162176c02d812900c6012c319879901660a2c5c78171012619cc3988687067617044d08b0f10b60ccc48184c6867702c4059828b00c6012c094805b0832053c31a85db0f322e3c0b880930ce21cfc352868d0cde1cf432d8125147902ce3cc8419029e18d405885db00b604a449c833b02e205bc0598172867702c43cc8419029e18d42ed805b0252018c02586310c662c046f08d9f171e17046f182030a36195c772825b06752c0605880630096024c33987310d0e19bc39e86b50f3210640a786350bb6016c0948633160217044d08ca9161e0d2415782031f6a36a2580c0b100c6012c049866f0e7a)) (q (ReplayFast.packedGroup 6 0x2dc14780a90096146c09382030cf60fbc03281990d423eac37f86630d1602846a7830101f1028630085f5063603d4000808f080a0f3c05084231d020dc2093c0f5170a35246e7820b0ec1016e07a824b0c9202743198143051e0074025805b1b3a366c6d18ed91b5201941e081270a5e024c6d5866f043a254202dc0f504961924488809d0c66050c14780a9003a016c101867b0d720f0432f8f7f1a9d1ae67bf8d4c8cbf0664032804b0a363eac1f7840f0d42355437f83011add016e07a8dc71b8a2e146a4805b00ce021c32f8457078d1a467c28d4c8cf73dfc6a3465f9b5e016c0cc8faa8c9300046b18d6b1ad2357c04f82030c92131c2348d3f02ea3dfa324c001051e35840cc808f00ce358c101809f009618c431980051ae23c7c7d5867b0b7216ec32b8241091a2c4a125c2930762092c48884d301ea027414784351b8e15ce6d28f851a9d134e00085f50bfe05d40b580051a82131c26184d308e1027604e809f125e3e3a21ac37b081a019c31981430152244402580930cde19c4339873d0e7e1cc432d86490d0e1a741ee8435032f35140cb80f2886b18cc0a180b70152244402581990026009c6998d2904060c044b343dd8c66050c05b8daf1a620aa46cd42ff898e1f64261424b800235ac149837b081a03d40008d63013e357c10182ff098e115c02583b504961b7217fc0011abe080c1478d6103321034033809f011e012c3188633000a35c40498f8d1dca19bc3398d730a361cf439885b90d6a1bbc34e85bb0b9a0aac15781df1ada09041a5841f079a2c4a050c0a11b4e34e41548dc881eb000404786310c660a2407a8d651bc2050c00e82ff0ae20e5e1f38dd685ff0f7407ac285000218c431982ff01ea30a41cac3e71ad200740a140f585fe0a24000808f009618042fa86330ae624440a1831b003a02a41418395098e115c20984350ae236946f58d4f03320c041cb80f4886b24446da8d4702ea0c0a209c04b1ab236fc6d68df302ea0c040cc83f3072f1a2438e869f03ca146c1e04395850618cc0a180a912220004047804b000a0a84181864d07ae36946a781990c760c0452b80f104821a2449a871d056a1a7c56d859b03c90c0e319814301522444000808f0096019c20885711b36351c18080f10d121c7433a8093013a02546bd8ef91a210a8600080050c66050c0548911009636fc70583f300ca105c344871d0cea0a8404942ff8512000402586310826131c22b865f07920f8c1f383e9003a0dd41bf8ec51ace35d46af8523005610541dd86dd0dbe1b8c39e873f0dfe1b6432486a1072e0e541418001011e139c0258ed51ac206641f78d570026082c0fe830305fe10d46ff465f8826131c22b84c307620a242fa85ff0cbe24443ec465f87623d04000804b1aea357c6b584bb0a520dec4c683bb1aba1b8c0ca81fd0dfe1a840f044138bea0a242fe83b10a8a00040258631000a104c1e483e7003a0dd47628d751ae2148c20a863b076e1dec37087310ce6024c04a80a1123a3422209c5f5051217f41d885450002023c30085ff1e8215cc488831b08ea0a0c0a780650ca215c40b68df71a9e18ec20946518c66050c0548911000200146ac8f811b5a0c0404382a1813a02541504573850612ee0008f5c8827117c63e414f8bea17f41d885451b7605e40a743f3809635641538dac879705d46ac8d4f067715c46a342a7860203c2150cd891df2349a0bccdbf0a52366a0a7cdbf1b36351c31d830115a50286000809d012a02846c28d1b1df235b2094c3b50ca2196a002c17502f235544888d70800318c40948001013e0284002814f1f1e372448e8f87052a0024146833b1b5d053e1438005854e0a840028de10252000404f80950142053c68a891d1bae15c43188bce85a3367c6f085fd0bea18c42a28dd50a52326a153c2a10666365a150c001013e0a846e080051ba2028404e87530e590a861ee8001013a02843768005079615cc36942978bfa17d41d885290a8a0b4464f414f8bfa17d431886331b92376470086db06662c3458985710b4a37d45858c29050a1512002c2890002027c0948dc109760a4c43240018252053c0008005052e00241488007002210540be828d1ed2080c1504297852a001202dcdc7081e3732002c001029e04a43188633000a0a5c20b8011054e016c1998b0d162616a47058e8106e236241b18ae280b7000414b841700b618c442a8de11bba30a420a86f2852f0a4c1f980050002024402584130cbe3c946cf8ddd1baa080c263846908ae352c0578f5f0d061a2439e871d0cb61a7c02a83ef0056146c14b465f8252053c2d6c86509770db4211441389760fcc002800100b604a4092840d082616b46ee8dd70cf23a0448e81611a2a05243fc45ad8002104c206805b029e04a419985ad0d22197a2d6c23f0c6a18cc6fb891d04fa348412f893c89770014000805b025218042fa86310c66376414983331b4e12ec6f68c291bea103c7d68e7706020c6c52644bb80020a4c02d840d082637d43488dfc87e70a4c0a78dc100b637240028001025218042fa83f31b8a02c42078dcd1d023ca41b8831b0847335c78943f38002016c0a7840d0826371c3488dcc800b000402d814f025218042fa8631000a105c00882a7076610542088f6905160f5c74086f306e2331c6148f290636375c1ecc3631e25) (q (ReplayFast.packedGroup 6 0xa41468d60805300a40008d631abe080c3188057185235a41e480530122022c005804b010e00242918ed707dd015e005828d0c66016c0a1801500362444014800b0002023c0438009000e023402b8ef90112125433281cf05ca02742b8825f1a310276319814301523bec0a281510052014c0458d3107ba009c37440718e3a1a0202bc0530002023c68685711be1014e00580570522014a02bc0710015014e02986310c663bc402980290c6230a400580010096357c6b48d630406015c00484150a520a34795405380160a44005805300e301c4143809c80e3027c00580010e35014e005828d00e200a40058001011e012c0298633010e0024003808d082a10440be85a70b3e16a432682031146090435e4087852a002a038c00b051a01c403280671b6901c6000808f0052002c02d828d052a023400484b90096024c337873d0cb60f742b88b1d1b49016e005828d052a12ea014c287001700043188633001635940a1801d072e0004005808f005201666cf802b851636c42b882931bc100a6033800100161c046b28633028602dc69a8efb028a03d404e86391b820aa432e873f0cd200a40bb81691bba35fc33c8ef91a2a0fb4038402981ea002c6e080010e0235943198143016e34d404e82a90cb61cf4341866f00ce02a4025809301e6103c22b84c71bb9002e07a8001009618c40148c2900160a2c149802b011602440b58005098e130c74e83e309a6115c1ba83e91222358c6b48d751ab613541da8d6d0dba11cc02d402b8c6230a40008633072a18c4319802b1de2016202dc5c1083d0166000804b1ac634fc76a8d75013e105404986730e621b8474e8375076a115c22f86f88057000402589111ac63b546ba809f082a024c337873d0cb63a741bf8f5a801718c40148c2901ea0004025800b0116024400284c71d3a134c22b837506fe24446b38d631ad2357c015820302520162005c0f50c6200a461483c90002002c0588d691b46027c4888690801703d401486310c663bc402b83c90002012c6ba8d631abe148c20a809f0406227476b800b03c1015e3188c290002012c1478e9d003a0dfc7628d671ac635a46af8ed51ac200ac04f820300b2196c39e866f0d32024c1f784070a3614846b685b90b9a35ca014c001011e016c014828b097624441e5805b00520a2c25d8633028602dc054801d01ea027448880570096014c0438deb1a9e36d403280a101261cdc20b8df5032e37da050c04b0ce61cc434380a0810f016c014828b097618cc0a180b70152007407a809d12220004047808d00ae012c0298067010e024c7a0840f082210147058e01032f131c74084650235021e000808f0516049c02586730e621a1c04385711b6602860798457077d021e33987310d0e19bc39e865b009634f46f9802700aa03cc10e84571c1a14cc1e1402980ae016c07a80010052244477d808702ea05ac002867f1a81021e07a805b00ae00a404e8911010e15cc058408780b603d402b8029122218042fa831b0002023c043823f014200442078411079e10141d98e00814319f412d80670c66050c0548efb028a0274488804b012619bc339873d0e62199c32d868707e602840cb8ed900de343c02a82731a09065e033804b012619cc398869d0cde1cf435a866704b60004047820305563b6c2cd8cd71dca078c1e68003032a0c040398d4304e6341a050c04b1a920a9c6ce40878c66050c054801d12220c0c2094029800235d425d8d631ad635a46af8067082200a40ba80051e5234fa014c203013e0004047804b0c6218cc049866f0ce61cf4398865b0d3a00a469f83010486077c2cd8193097900a6101809f000200a405a82a91a5500a6000804b005201546ae802300560674010837d1acd015e02d80f50002023c043828b0976244404e83cb097618cc0a180b707623d0402580a1032e36d469b8065004e024c337873d0cb6015a0cbc633028602a44888001011e012c0338127012619cc39886871f06131a050c4bb0c66050c054891107623d04000808f0096028403380930ce61cc43438127032e15c47c080f2832f012c7b18dba824f0cec6ac40a1809636d46a78df700ca117c378408d9b8e36bc2b88dd0810f0ec402d80f5011a244426980f500b602342fa8911076217fc17f805b01ea0234488809d0c66050c05483b11e82012c12580930ce61cc4343819700b603d40468911049618cc0a180a90c0217d418d809d07623d0405080870cfa096c093424b8bfe17d41d884750bfa15140338dfb1a9e37dc0b6845f0ee9049e10183b10bea17f42a2804b0ca23b6c32b85291ea20d1c12140879b8e2e146a48b0700ce021a050c08d122202741d88f41009610d40a782a11b8e01940cc816d1f1102361d885f50bfa15147a080010c6a35d46b18d6b1abe14a4046816b000a356c74085db1ada09242e0834f19a1023629480670002358c101809f00960be4121405b8526092c07a86330c92244477d8143028a02dc147805b011a05d40b58d491a52351c6a080271df2341c12f88e480b703d41258649122202743198143016e0a3c054804b00b6131c22b81271b3635146d2806501e61a0c344873d0e3a196c33a80a10125049e07a824b0c92244404e863302860074093865f04060f0435c465f87823712093c05b098e115c07a824b0c92244404e86330286) (ReplayFast.packedGroup 6 0x1d9c76d8a47064e2bba09bcd9d1b36369c31a863304fa0ffc68783ed04be24ea07cc1311b5102ce0368d9b066600346ce863306e235e41b18ae3092603e46d4406d801a015c027806d0166130c09b814702da05da0bec2f91e1905e620287c682ef062c428416d83320ccc027817100c618042fa863304b6091435386a506261cc439f82f90d3a1b3c7868967065e29520a3c4c708ae05c40318daf1b6e029c0a34137898e115c256804f0c6a18c4319827d07fe05b419981371b92346c12f8941127a0f3449d4137809e05c4031840502ee344c053809312fe19cc6838731026e149a0bbc405066618cc04d83ed12fe24ec12f896a82db131c22b817100c636bc6888db70132051e20280931e8619cc6d98731026f0dec52140b3809e05c40598129066606640988dfd080a018c6e680a7012619c439f868d0d4a0914097c25b10a225940a28d3b015a04ba094c1311b7502ce31a863304fa0ffc0598333026604a46e48dfd04be124c49e41339a4204c624985ac825318cc1f6893b15fe097c2498dcc816718042fa86331a2236ec6db849307da2bfc60a834d06262a22036c00d00ae0dc403680b301f3130c07acaf9098d02ce027817100c601cc1998199016619c439f868d0d4a091412d88510ef20514099812f015e3dba059c0871b9236146fe80a31715021e2028093014e02946be407389ba36bc6bd8dbb1b6e0d8c24984cd16d101b600683710c0217d431a83ff02c201b426184c709c2119c18d807280db18d413e863309ba02cc199808709261f4c57f8b0915c624f4036817f1a1502ce26e8daf1a2235ec6dd8db707da0d8c2668b4080af05c4031800119d233dc6758ced009e029c20283330332024c33886750e7e1c7434686a50da2091412d825f04ba3374673803f00ae259466f807d015a05140974057866605c40008ce500ae0d8c26184c71e1a1384180846719c102c631a85d71c02349c70683ed184102762b88b7e8117124c4a1808a811f138426040738c6a18cc1ff8161011e0ccc011809d0602369c6bc80731a1d02763198d411aa201cc683408f9b6e35ec6cd8d111a8e0fb40a483010f79021e3198d211b0e37f4039c14907da1f3a02bc4dd000218cc7438cfd19ee33942668b08804718c43198a53149a0f34525400d85060032007c9c900e500362fe85f50c6218cc0068289012205c40b781731bae367c6d88de11a963ca42b885451baa0b44294812d1631003676a86010bea003418d82890122015c00780231bae367c6f08d4b0ae20bf4057804f000233bc1d886310c66294c55a812b1ece1f242638f4f08ae03e4344871d0d3e259c0fb805e804718042fa831b0c6218cc19980231b4a353c6fd804f033202bc1808a5714a618ec2d28df703ca131c35084570dfe1a2c07c40238c0217d418d802300b70be402d406b89263dbc1808da880470ccc31886330ec6293452983cf0926049c2b883d1015e36b47058199098e115c4bf80f90d121a1c38e87310c9e1aa43478013048a04bc011806b04b60514323400f80ae0a2430085f5001a0c6c2fe86310a8a003c6eb8d9f1baa37846a585290ae23492007c5f5051217f42a2805701221804006831b0c660ccc0078da51a9e37ec0b6830114a1003e02b82890122003400785f50bfe0bfa02dc2fb1a89014e119805e801f0ccc30085f5063617fc23a800f00b6014c24980871c15015e14480910c0217d4006831b000233ac6d88db51b36351c6df804f015e0c0420880570762023c263845712fe03e4344871d0d3e02747408d7b012e344401a805f1d1e07dc050cd8d032a077a04ec4c708ca130c0008ceb0bfa17d431a8db709c2026c6888035013a0fec741805f046614f204ec035031601fa047cdbb1eca18ec55d40578bfa17d46d9854502f2124455940538846063c3198a4d083a36a41808d54801f18042fa831b000218cc6748ce119de3a1c059400d801a0a24048805302160034144809100ae3ca41d880530c62023c6eb8d7f1ece37842b88f03001e20d40a48d14811f3ca41d88091011e027478d83d6813b0ccc31886331e95023e1998f29076218cc6c48f6d1e06003c3e981491a4d022e0458e0a80af014c08585f50bfa151402986310c66015c6eb8d9f1baa37841dc85290ae2023a02bc5f50bfa1514319833300ae36946f58dfb10c214a431d82491bee0aec2638ae9069603fc5284057866617d42fe85450c6218cc02d84c3098e119c2708057013a15c458c864b1b4614746d5409d8bea17f42a286331b5a37cc706852115ed016e19986310c66016c2b88b230c763e9a02dc5f50bfa15146f98e0b0926016c02b808b89ba022c70040919de60322047cb1902563c0c426408b8c660ccc4a18b09099a3622043c5711f4d016e319833312862c2c6d685211c19015e11985d512d215a2029c0010bfa17d4318863319d233bc67a8d03066615c45868e871e5215147d18cf28053000467280a519ed00360008ceb021636d41448dbf0822366c027800119d6358476a8d7b001a024c04b8d11001f00d4781805f05622142006cdbf0822366c02786730e621b840068f29098e36cc22b837b02f20eea006c6750e3a1bf4338873f0d1a36fc2088d9b1b6236ec249814702620a5c0078ee2801709140068199026e36942498da88003002c14886310c66015c778800b0002)))) (q (q (ReplayFast.packedGroup 6 0xd845b9400b8c0217d431a800d001635946b58d63016601ac74080c91aea176c189836d048903266b18e811ada00046718d5f009e019c6b280c902f205d40858d3e80d702cc0058d5f1ad6019c0068d651ac618042fa8d7100d635d431d836d06260d7c0f2406b9ae200046718d631abe359430085f50bfe01ac1b683130b5a0d7c17c8a6d096e12c452f8a6309ae042c237406b9ae235940028d5f009e358c6b6806b019319cc398869d1abe013c6b28edd05f2259c0b740b38016357c0278d6b00ce00346b28d63019218c431983711ab605ac1b180a3028e02cc0488d750822024c337873d0d6a04ac76d8ebf04b6166c12c81931dc902ce6b28d5f019218042fa8129081a0f3c6b480b307b104a6051816b00ce04a42dd812b026d04a6051816b009e024c33a871d0da219bc39e86b506c63afc156812902df0a3c6b04129840a35cc0008ce3019218cc120825f06a22bb468481dd02522ba20a3c00d0016358c6ad80a31aca0d8c0b583711abe013c6b580670c0217d431886331ae23c7c049866f0ce61cf439886b50d3a0c4c76e82f91d7e291c53682430b763e8428d85b91ae904de02786310b720a3c28d8f2a8257000467181f9040a35747468d7280170034000863500c6002c6778dd71b3e3704027812b02f604dc0b98e810cf2176c0b7814702f105be6f08d9f0bfa17d40b78d4b1e5215146ea8de30a5204b41244173826e00046778d9f0bde18042fa8ddd092605f41898e8d022236441778d3505d20a844db41379b3e3704027800119de018c0b98201026e05bc14b4137898613240bd8679014e10140008cef02f219bc339873d0e621bbc37081370cae10840c5825b07da092a0b9cdc11b3e05cc6ee836d03061c3c30085f50626124c2078d9f000233bc0318199054a045c6ed82a70b9a377c31682a115710a9e55b8b6f064a329a152cd9f0402013c0008cef0c6216ec2dc851b1dca0a9453082a185fa0a5e0858d4a830737740b9800119de013c0318dd900d6051e33987310d0e042c6a580af05fa03c2095c00b1b3e00346e0804f1bae018c6bf8167014604ac6f08855012619bc39e86930d6a0d9410082af0b7617046ec8147085905f66f08dc10bfa17d431a85d90a7a377c2df8a38825737046bf80a302ce0dc46cf804f00c60d9410082971bba04ac049840d1baa05f40cc870e82fb013c0be85bb030504ae051866f0e7a1ad4157812b0e1d0a5e03186310c66103c2498edb15c62db4120870e8307028c0b3800119de130c2638f290992115c6a580af01e61a0c39e86930d6a060c15581450292096c125c8511a2905f60b3804f0c6216e428d84c71e52078422b8d4b0d4202bc37f868b01e504ae33987310d3a19bc39e86930146059c0958147098504de20286310b76170c2dc8ddf0a3614bc2638dd508ae3cfa095c04f0c6216ec15185b90a360fba005c063001a00040b8800b025605f4740813719ea36946e38dfb1bea013c20580a7012619cc39886870216353c32a8794848b0d7c12585c1048a369a125c63315da2e4c1a68a68848b1b342ce81e585f229b2011c02306922a4204ec6310c660ccc04e41e38c6636dc68d833304be0d7c49b41978c6218cc0c3834d1bce09220c3cad10b4a1e820c2c0010c6218cc6758cf7066615c442c417d8016003430085f502fa04dc6e38dfb1bee18ec189865506be29b20bfc00119d63a1c4a18cfc82fb00341b641778c6218cc046899716fd05b6318863315c62bac24985711c1504ae0068371001605c40318001026e33d46d28dc71bf6360c0278363014604ac6fb816d00d2130c0a386970e3a19d435d80930d0a168c0fb8ebe82db371c6c180a300c618c468c816102921fc43f584c30b5213243ac412b9b0637ec0b880630c66105c31d809316e62bc4337812b0e7a1a4c0c041478992061a09bc00d092216b2099c14909221f92098c5c31c1904be00086310c66340c6758ce50ae20ccc7ab400b851e002a094c03501f3158402f400b801a18042fa86330016371c6da833306260db432a806d86be291a035c0a70812024a02bcdb51b8e18d43198f588017003402b806d1d0204a407c8131026616b407c83331d0205c4249800b0e7e1b3c1af8e8102e23c34085806a8017018c34686a5025e002a099ce81001a000474385ac82630ccc006817100c618d4318863304fa04cc12f8099127a1d6c4a08493079e36a40498199164103e674080f882533a04094406d801a05c403186310c660dc40368d9b1b3a35e4199836301461d9c5758ae3079e124c0498da90cde130c39e84c9163501b6006837100ae013c03681310666051c1af8136828f003402b804f00da0dc409883331afa0d8409bc63315bd04c626184c906e218cc6d78d7b06c6028c2d68adf02e2018c30085f50256061434b871d0cea024c1e78f3d0efe02ce794831a80db013c006837102e2018c318863300da02cc19980f90b5a124c6c3836301462bac1e780930cea1c74368817c81f304c46e640b380d210647bd85ac80db18d4319827d02c201b419980b301f2124c6c38f391a4103e63198ae3127a0d8c12f8d0a816718cc6be8d131b9a052424987d280db36bc6888d7b1b7605241b184930fc9015e006817100c618042fa863300ae01b46d38d9b1b3a10140538333016603e4261813702ee096c189836d06be) (ReplayFast.packedGroup 6 0x49400085ef0c0217d418d800d1df23bec0aa82830136008c3808cef1b3e345469a8db1045a1b1c1788d91123e0bf404e40238c66050c14180a9003a3bec0aa8ef9024a09a448885ef0bfa17d431a85ff00da08b4119891f0a263c44144853d012e3a0408b83c108de114405980a10802008c6fd8d4f1a3236546fb82610c7625b2050c01d002a0eb204bc05b012d0276174890e8137002c48886010bea0c6c3198143002a0494134805f00d9025e017863507fe008c6da8dfb1a9e37d468c806502ea03c4205809b1e1d0246048842280db000467a8ceb0ae20a24681400d801600346eb8283024a244430085f5063609a46d8857105123782006c283001901ae0368422801b17bc00589110c0217d418d800d025e08cc2fe82890a7a08b4177836f03ee01ac04b8151023a02746d28d831bf6365469b8df906c20ba428f89d8813b2444017812504d217bc2ff8127004605d417d80f9084a3bec0b283f708a6122422b80f70d121c7434f89670141025e2fe85f5001a08cc29e86010bde08b417781f7024a09a44888151023a025c6d28dfb1b2a34dc6fc809d05d2147c51f409782a22444017812504d218cc093817505f603e40a1842d003a02a426883c101e23bd4059406b8016049448886010bea0c6c1348635012e09fc2f2806b1be2360c6ca8d4f0caa34dc1b080ab0d8904be00589110c0217d418d800d0253017c088c0370c661dda059c14f1b6502762ce81968047108c09383cd013a008a035c02f00ce049c0988175022215c469e806b015602ca088c1751b3635ec6df8db71b1a36f418080a50a3e07fc12140b3805e019c0938131012619cc398868701e202761808d9b0ae236b204bc36f0016049448886010bea0c6c1348633012e360c6da865506c2027204bc423122200bc09282690c6a019c1e783cd012e02c40ba82fb00460ffc2f280f912ce1a8437f80b281f30bec0ba8d791a5e362c4cd80c986c21b12059c6770d16024c07880ab1a5a029469c40b18c6635146a0836105f202765238241124d025e2fe85ef0c6a144c0178d9b1af634346a38db71b1a36f418080a506c206547728a6b0a962992036c3cd00da0bec0114091879a008e0118a5a811f00e4747406d9a8a35041b082f914b500be026804f1a8900360928269000233d41448d030ae20a0c675400b80160a2c006829301210036005828b001a375c6d8828500da0a4c6f08571005d01ce48c89890656252a036c00d00160a146e0828b1b62375c31a8631052637842b8806d1b2209ec12e820d10c501b60008f1919dd0036039833301660034005828b0c0217d4319808f012e042c18a829302ee02c404e806d1a9d02c63198d5906be0bec523406d9d5601b204bc0b306d9023e059800d00160a2c149800119da33d431a8d0302fe3a042ed818480e7002c14580b302e2003476a80010bde180431a8ceb1b5e36d403981f70456088c1b6827b1b1a0bbc1af808f12ca34c417489dd022e36e2047cd110cca0264393894b0eba0f3c76d4073801a0004005828b19d602cc6d785ef0c0217d41b6835f0216351c18a81111d220bc45358885065a26b202bc0db0d450036005828b000218d431880b3001a33bc6eb8dc11b620a4c6f08571005e017c01b8039006a3d3c13d866502961e8a017cde1051636c46e0800119de18d4318822b044617646ef8d9104f616fc12e89a2801b02cc1b8800b0516000431a86310c66003467a8dc71b0636d402b8363066600d45788aeb052637ec2ce85a515da2ba407c85d8801b02cc1b8800b051618042fa86350c66032404b802f00e60ccc094800d00be08ac11185d904f610ac04788511e060c540bb809d1b1204cc6cc408f851618d40478401013a07bc741400d801602cc14583710192025c039833302523d040588635025e088c13d885102be00342fa85ff1e06045423884c68267097479b412f825e0322095c0fb018902c6199817105163b542fe85f500be07dc11582230a7604ac0a3808f8c6a09f43198dd11b12199479b408b8336074a039c17106e20a2c76a86351b5e36fc6bd841101460d8c039803500be07dc11582230bb236f42df87711e6501ce6bd816102663442017c097001602cc1b880c902e20a2c2f785fd0c6a01cc0458333025204dc115822304f6144c0478131016200ba098c40508223802058c635010221441fd815f06fa03741d6402f80160a2c0598371012e022c19986350c6218cc1ff802f0ed61db41e68768805f18d4005828b01660dc40648137044609ec11581f7012e022c19981711daa02c401781ef02ee027409881e2811f18d413d85f503ee3b542fe8f410a7604ac058885102be17d42ff8f03022a11c404740b18bfa17bc31a851307fe02c40a3c02f0ae2240209bc00b01660dc4064828b012e022c097c3330252017a045c6350bb636bc6df8d7b1b6e0d8c2e0849116dd01ce039808b066637346c3836302d9025e149800a805f00bc04b8d7d0132342a04bc0a3012e344a095c63300a21d9c7828dc4805f024c337873d0cce04ac6be8d8f1a260524017826100dd04ae3328656825318d43188633006e00d47a7803b029610043e987d7079a1f3a064c28b000233b4149812e81670a14005406b9dee3622006c00d1b0e36ec199836102d90036249800d0666250c0b683611b1100366df8d7b0c76)) (q (ReplayFast.packedGroup 6 0x17621e9c1c301ed0f460ba860b079f17f431b43cd8c0605d40a5804707020ea21e5c1b300410eee21c815087730b4c0b943b7873e04da1dac62901fe0c521d9c60f0c6d0d0e12a8342872f16742bc439589da04421c4c5f30c6d0e160c6836e86eb18a407f848308dd0d96278802086c70b0c1b9436183760bc21a8c60b0059039e0738128869f13c42778020868303a40b9433f81ba054219dc2c106e50cd6305863686331a6c19e43118dea1c52187c015039d0c1e020807e86070f8c29283e6860313cc08842ff8b2e1002029c03b00a50bf60e881d305ae03e217dc5ed0c6d00ae27d802a85f30e241c3860885eb092c1d442f3887204ba178c2d318450bbe2c4814e85a313b40a542af84ee18da156c2790c6d0aae2c78636816b02d408142a9808e0ea2153c30f060e1822152c585029d0a861658336852f174c31b4269803e0eaa0c3c1871f1509861be83ac84970e0c1c0860880c30c442fd8318801f01840074247808a3a520dac0df0369091614c8b24848701446ab420d80c223920f2c6331859078e7388b3880ab01847cb404b809601520f0c065048d077e02883b683bb019c1ea41d9809e07820d0c06707a5065e39c872e832b1ce438341938e821aba0c3c73d1e75061636b86b283071ca438b41818e521c420bfc7290e1105de3a2817682fb1d1438641798dfe1c7a0bbc72b0bd505d6305851282e7183c179416f8c6215fa0b6c633068105463068450829f18c42c0414b8c1614420a4c60b0a31051e3058514826f182c28b41338c1a1152097c60d089d04a63068452824f18c42c141118c6215f207cc60f05e103de30782f481e718cc19f40f187920032000c001066903263078e9e81670e141df40b18002340a055c00119f902a60008cfa8143000467b409d800233d204dc00119e5025e0008cf0812700046764091800233aa046c00119d1021e0008ce680df0004672406d80023382035c00119bd016e0008cdc80b300046714033800233ba017c0011a0100b62c98636805713e401040238b1218da009c59704f500361438004801712cc4bd4005800218042fa86350c66002c0928911001a0db418a8269000a33d46eb8dc71a9e3aac1af8a4700260a2c6da824100b609f4640827a802718042fa800b12220c54006836d0c6600146a78eab1b8e375c1af8a4702ea01340008cf5024a09a46d28ee1013a008c6c18ef91df6050c68c81550152026469b80130d8a36d46ca8231051e213c6fd4023800a00346e38ee11b4a0db430085f50016244418a8d4f1d56375c1af8a6d0c66291c3b28175009a049413480a3002636d433e825b1e1616a41478dfa8027259c12081d8800b002c09286010bea244418a8269000a00ac00580131df2001468a8efb02aa34d401681250e0201340068dc1000233bc0a280670c0217d448883150bfa18d46cf82fd0402008c0178db10cfa247c14782311bc2176429e8ddf0b7e061c56d402f8132259c12f866c804700140058001006633ba002c01300163bec0aa8ef9024a18042fa8911062a09a4006836d0c6a01bc21183cf079a0014145827d004600bc02c82230cca0bec02dc633124e24941a4893480b3002c006801300de00ce3198143002a017a017c00b1222003409286010bea0c54134800505160a4c04640238c6a0a2c13e80670c6635246948d071a8e0d7c016809904be025c4ab8937069e003a002c00b024a18042fa8911062a09a4006836d08460f3c009806f0c66050c0548efb1df2019c31a85ff005e016c04883ff1d02045c002846f031600cc07886890e3a19d404980590132008c68f40599b9a372c22d8e6f155500ce6a48d5300470d7c7378b388027002c09286010bea244418a8269001a0db404381f7002635fc6e0805906ca04943808169009a019c134863305fa298452383cf1e16096c120867d1b61004e04381f7001600340198067024a18042fa8911062a09a41b68423079e004c145822300d63b140ba81250c0217d4488831504d20db405480b700da008c6bb8d2d06be0bec362402382ea013417d802280db05d46be8d8f1a660bec064406b80ce24446a08d4901360d8c04b4013801618042fa8911062a00341b680870066004c118806a804718cc05183631db6024c523867304821cc46988687004501ae488812504d201ac02d802f08460f3c08885ef0c0217f431a86331df6050c00d80a9016e0594178807b0cfa075c28883f7014205d40788f0100d902860588d46813b0bf41008884810f002c00680330252002a019c001010e33ba009c371122218042fa831b00ce07dc09281a108460f3c1e88911005e026c3198143015202dc04e8d791aee34b418081950066077c00986530d4102763198143016e3bec0a28175122200bc04e80a306c63c2204ec02f1b3a34cc6c78b85032a1e94011409b922235046a48d4302d6028c1b18edb04b6097433e8d4680df019c77d8155028a3be4488800119da33844ce8cdd19be01340ba802d013601bc334873f0ce205e40498cf7081e3a0467e409b8002096c12f867d19d5025e14586310ede0a4c0934087922200046768b8719c233940ba836302a2337c05580011222338402680671df605140c086950d2e1cc438e86870cea03cc0498457081e131c67e406d80ce021c0498dc901463612011c0ab01e10036142800b1222) (q (ReplayFast.packedGroup 6 0xcac3e54365829205d41d18364927b0c8454a493b85860db249cc4a5140d24de2b185de926b189c18b492f89422112493c4a10f65249622a83531201243e31480ff08dd242e16185da920f0aec1b94905884a1362481c34501e5175e21285d69017202c4ef490185161a5a47ac4ab17fd23be25589f691cb129c40748b9894e1f7a45ac32513ad228e1908aa0913b063c26d465587161952406c01f0032203244dc2db06a605b2436c6270d2d20361c6837f026e052c2b181ce90132034436880909462072436c4a509562ff2406c4a7094212a44064863807e01fa430c8270956301a42dcb3d09561f823d2c761141e1da63d28b568ec31da43b04859863a2b12327c54b0c9d215e19688ae8f470cac3d1470186561c0242ac2bf109f06fc13d480b8b4a27623f8c61716cd1fae18e8a8e8d7b1af43d447db864e21b2365c32b0d951f6619488d28faf0cb445347cf89d615740ba47cd865e21c23e3c47b17811e9618e8a9e8f470ca447d47a1863a2ae23ccc881064627023cac3290f2d1e062ed82bf0ad51dfe30686508efb18e4188874c8ef70c8419688968ef315544f847078e0e2e323bbc4b318d5039e1d080e68eeb1c540ca86488ee72cc41928a788ee30cbc439476f865a22b23b6c32b065a22e23b5c01903a91da6195832114b91b1e19586c68ecf0c845304765887e00823b1c14b026e06fc2b64761939e0c944d946df8dbe275a39ec73d13a91d7619289b6866b18cc19a475b86422ad20d1c1a3033a05d2396c72d14091d6623f8be08eab11fc5ed4753865a241a3a6c54f0c9d1d1623f8bdc8e8716842a789628e8302f409e473f86562d4239ec32513711ce62aa85c68e6f12645144731857a06fc140472f8c36168431e472d8932281a395cc5d0b42315a394c59d0b4a2fb2393c59d0b4a32d238fc59d0b4a316238ec4b1096630ba38dc47d174d1c6622086088e2f03f423a4711864e26e2387c4b718e51c362d286788e13011c1d64187814e061a383c32906562412380c32f0f011bfe1958b528dfb0a5c0a540b5816a048237cc59b18b51bce2ce85550cf11bc6323862f0c2e2872377c41908051a163428bf28ddb0efc2a246e981de118a373c59d12c51abe19586ae8dc72e3418e8ad68dc30cac5b046df864a26ea36ec3a30db7072c09b46d98b42086236bccbd06562de2369c32115791b4665e832115811b3e40286cd8aaa200a365c32d11691b1e1908a648d8b017c08c46bd864a1e9a35dc2c106d91ae61908a9a8d6b11fc23c8bc48d671bd431746af8642299a354c6130d4f18644e146a5864a270a351c47f13e514ae4d7832513e505e620881788a3b186c295451589061472122c54b0a2908362cc8244804b009410646a18a92113a02ac09500a9018e031863100ce35ac6148d6900ca35841458d5f051e35d42fe85f50d410e562c383948d4314a42a287728d3b0a641b84699857a0dc234bc2db062515e60d585788d2b0a641b94693803600540ea41f5833607d2348c6050a811a3e276858702e9049e093816e8d1b181c18b40b5816a048a345c04301d91a2624d84a9094e202a310c6210c2e187466946878d0a3e7c5f846858b4216745f546838c4e13ac29d45518aa2153c2ad88c48aa323242a88bee88d318a423483168d032f9c2ad88c28cff15242aa8bee8a272f9c2898be28cfb14142e985c68cf713dc01046798c26256c31e40c38186050a33bc58909f20f6c0884221808201f2057c2210d5602ba33ac14b0ce7180c094452b8b4214aa28ec6290a3919c62c8863681e303c404e466f89d605d2336c6030bee11c232ec65d1c2d19a62b7856d09d604da2a1c4e509fd14fe2a185f70a7d199e309863c8ccb165c03d84028cc706b4282465f8b1a052a18dc3450635147e32f8e570a3e396232fc5210a5239b232ec1f91c31196e2ca81c90813102461145ab89d615020eec6030c0e06920bcc1dd0b5605e43754655871a1822131c16104c60592329c32b1431194631986368c9f1854317464d8c521822325c43b0755192627384fe8c8f184c317403d82c2057c01e8080881b05d40a58047081918ee16c80d702e518e62cd84e90ae917be2cb807b04f917ae0d4829b04d517962ca86368ba7065439245ad8dee118a2d4c18f06dd169e161894e8b470eac094459f8b3218fa2c1c1c30b031814611457f89020eea2bec4e70a0115e62ab85008ae70094025456983061b2a293c08f06e514960c4836e8a47163431b451d81fe10e40978e8308e102be032874c809b02bc026451981be03da28bc26f0101086630d863e8403080470c82071c75080610d82010432385a28ac55517d9144e2a7854b17c914463a1873289a7139c28144d18b8e124e32c873a824f049c2c483de8343124c0d044cd8b1205ba25ec0c10285013602686f08977011c010447389ea119e3138608810b04dc2c985950109119605e810288bf15dc22dc345047e03ca22ac35305b603ca229c07b02c911460c7841c889f1394280443581b603e2211c0e301f104ee05b813a8843167431f441f8b0a18da20ec373050e0dba20bc1a718450ebe2c685de874f0e9c00c83ae84cb1c640c28264882701041fa840d86fe0ea2204c605026d1016318863687e70b540b943ef85aa03e21f6c39f02510f7607f862908e90f6616983b487af18a418a43d58586) (ReplayFast.packedGroup 6 0xe4e1c98ba08d7f126c64244d389ce10c40bb87030d7e134c22382ea8b9325b462943fd89ce1d1c3a5870503261c4c32c84d304d615d41fe85c89a17260424d89709a132da424d8b4c9987233c24e88ea8e4f01dc0b246438e4e190c6614503885e140a683c4a118c134162508a109a073a4c2be4d01834e05ca1fec06907220f241fe4a198942286267ec499094225ba4fbc4a113ed002e258800a95b712c456d4cfb89ce15da385c499144906160c2870a987b128461e4cf7894212645d44cf589322462679c4a119e530f624c8c3c87fb10641fe4cf389322812678c31d14e90f1e17c83c688df130c2374cef887e39f2676c3c91d9133ae16a843499d3070c0a34ce7887e1822672c3c907220fea65cca070936287a60fcc43053e25ba60ec04102c52e1624c84a1188d2c7e14f85c68eff314c2538c1e8e43129c60d46438b3632e222fc77f163e25ca22dc7230e421c4c73a863d0c86178422f43978e461c843898e75072e116c5c24c07980e3072671c59d0c3e18f2603c4a10946301a60ecc51094e3072670c73b030214b266fc4eb028d33760c483628f9f16343e74cc98b1a05224b9c9731991223e1b1888e8e5b260c3964cd78102058a668c017003e0ea2233c60b09d6119a664cb9709462eaa4d6c563038a0522435c39b026d1f6e43583250fb521ae435832f13592a6630c86151531331e27881b3026d32d619688c08d4f18bc32386a699630c844484cad89322362654c55313d91a8e4f486a313c53286250849b16d1226644c831d063e22da442c32b065a0c84442471b86560cb445446b599421ad438d8bb49827304c0794ca1975631cc5ef4c81831231d60af8465023931ce23d8bba98bb0efc29f4c5b81ba31667a9816298af11f44f24c41945211f45094c3f89d2166c2bb49b58c32185c4da477f8efe30be16a8c2d81d203e250ecc2d145612bc50e477f963e1dfc6134c2d896612c450949dd8932279a3ccc79913b9309e4fc89fa93bf27c42ad886e9107220c4ef4c218b3a19e24fcc4a3093227e20b6cc1302d9305e2518b46982b18645354c1385c20b8c0104a6b89461264544489991320ca45354c0f87ce1002377c0690ddd2a9630b86191549148e305852297fb0e7c5924bf38b3a199a10cc4e90b4a117c10c477f8efe2c7c24c84a31731178e06e85e29643189c0f784eb0abe14f256dc4b316b508a631382288eff1dfc5e4469786a61a5a3bfc77f163e2c4a3bfc77f073e0e941908adb093a2a2c22a835301ba06240b2851706d51dfe3bf8bf317fa0c845904c0d86a61492590cb2117192ffe2ce87350e661c4c73a8397091a199a5fec593080201dc190832d17fa224406e81290c0639cc0d983b697fb226c22a835302ae0a0c1b54bf3963e2b6a5f8c4b70ccd2fbe42c83210656298a5e0c1f1174f0efc2a0477f8efe0f8a5c9c32115752e3e259847d0cf12e36557849d15152e2e1908ac6961b0b6c5864b8785b60d645864b858b3a15d42f0863e92030d4c22a862912010e361c6814a96f32dfc5bc4b1f8c162c7a5bfc4a1093231025bcc99d18992c76313892488b332ec4c88cad197e06b42aa83210dae2b041a984550516018434b80ff0c4e31d4659817d89ca1a84381817f1cea05f439d872f0a3a11643a6481390262c725b0c35306dd2c961bf83e49647127460c4b2188aa0d4c06e828b025217e434b4b1f8b2619423bfc5930efd268625289a0902712942518812963b30642558840963711f45e0477789621dda58cc4a30932303a589cb13093a126460e4b13991a128c60945e98bd20baa587cab916e20d2c6554b0d920203ca585c62709ee1822583cc97093232ba42cc85916f92c0625b84b118f11e863d08b70908b2bfc646849f10892bfe24c84a5107127ee4fd849d143d21d6197887495ef05640944a21944212645164af1864a39ba352c6a513bd2bb619289ae8f672bb43d9849f143d2bb624c84a50f612ba61908abd09322ac2571c0dd02512b6e1958ad795ae2d0424e8b6895af12642518b3e95a739ec3174ad181ba19d2559c7e509321f9a549c60d1523163c32845038d860654175883d0a052a3e2b1814894d313c40d9817494c31634275855d0295295e070802092670c74499483d8722031c09447b7946a12943db4817907a205c2518844907b12ac2528c1c901f20f425184a5101d29465288b4109561f9a528c4a3094a1f7a41ecc17095620f2526ca4d183e12ac4234a4d8946129440c4a4b9962128c6134a47948e27ec25587b2948f128c25287ac8dff1bfc505480d8b1a2032521cc3f093a300251ecc47147312746044a199526126454a49f792de12644b8481d950a1274549481b9036126424f881c903730ec252881a93b3127459e49c9988a126462849c1857e0a024ddc49d13ed26de24d8ca2935306b449849a38b22194219ac58d066920c625488309343126441a499d89361284644483189361284418499b8936129c60a49838936260a384c37f0e11186e2d2861b0c7924b6190892c932f0c84557498d864224aa436c35303de21b24c1c4a713f125fe250849b191923ce5b8832911e525ee197887692e7126c25384a1181925b624d84a1191d25ae24d8caa92d3126c5154883865e220a4b3c32b1161256e21989e692af129c40b4951894e204a4a5c4b30c79250e25087c29283)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86418dc49b16590866246863f086a1da45948c850c7e1c3410c832b1375086631f870d0656065422d8077152217c42f684250b1e18fc5088613130a21cc10c86470a8e3a6a10cc58f0e6a1ccc3898e75043228240f78561063615045018c29077a3432357c6af064a0cac4de475b8eb62892357c6af13b5248e24d875c9233263448c4769886a1d82386c32b1409123631f8435091a1c343b4832b0936289a3b4c8590e1b2d5424d8768891b18fc21a870d091a24b44b5832b0aaa248c373835f09a125ae1958555053e13444b4448d91da123468d470d8ed2126c5a9870d128d24b624d832b14492406313853c91db0cac505485986562832379cc43093a3012246c5550c8e1cec32c87350e26139c379859d0b8e15d42468c1e8eef34846114775864a3af455a476996e62db45b7859d0aaa258c32383450e6a261c0794433886610c45ad47499d7a2a6a268c59d09a2191a386cb4b16aa2d6417185550c261674323896d0b8e097612e8bfe8e172d541928a9c8dbf167468c87150e9215d42468ce28da71b4c3b4849b0f411b4e514849b141d1b4624d8a248d7f33c45964697847e1dd234ac29506e118fe5da849b17a5145e28b849b1471145e4cd8c4687fb26dc62f4185830a09aa132cb71131231bc653829f0c3a167428b8a29035a0ff431f834501e608fc1328cfa8a2f31bc30e898916e2145c75e8b0e8a2f167414f863f082e0ff222fc96b18cd116e2c7842506070c0c1ff43978d2a171a171c59d08b612341cb4195832a117c1718caf0a2e117c0ca82e3195e1a5c516832b06422dd46068abc8d2f30b40ca82e308be1afc624451785aa0b6c3698a2c85c7065422f82e30932324a171c51705b60b54171819508be2ba451045178a2e065422f84990dbe2ac44808517032a1b4422f84990dbe2ac422a828b16322a4c64a82e318d61a5c64c847d0c4e1ddc648854f18411b7e171819508be1b7c1908a208dbf30b4368451785c6065422f851705c6065422f84990da22dac616832b14411b460ca845f18791b1e2508b4e8a2f0b6c16a86c70dbd0b8e0ca845f160d06560ca82d505b6145c17186d114610b8e0ca86070e160b8c23b833e85c71c34171870b0a2e065416d892d035a0c845638b8d0c262a4c4b6855515851c36171870b0a2e065416a89fb146d1c2e4bf8517032a0b6c3858321155e2a52385c517032a0b5465c4517832a145c38582e305b61c32385c517032a0b5438546b98d72282a386c3210c23126455a45178a2e3adc30882e3032a0b6c50c46118a2e3adc30881948c9f21cc1b18a0c8a2f145c0ca82e305b612644764517832a0b5467a819505aa145c16d82e3093228744da8c4114562614379870c8c230b54679451785c6065416d82d508b312643ae42e3832a25fc30382e305c22c4c073c0e700420e645714195943e193c0ca8859191232f422f845915262c8a0cac8591d6e262c273864f10b2265c50f8aa508aa08fc14586970c22189c0ca897d130226544c784b70b4a333431e419590b2265c4c58a1f0c9e2a9422a828b0d2e189c2fc823f06a6065406e8189025205941b580410a2d06560d684e71526190c2bb8715032a09142be4aa5925a06b41908aa50aaa2b0c5498b8c954b2a944b6847701ba32024cbc98b143e193c1958b2e8cf713d433d498b8c9e2f7a4b8c59d053e0ff431e4859943e193c4bf8859193e0c846068ac090b3262c64f897f143e193c58e897110b2126c480899692e30cb464e818906c631dc639855509ce25c46188c3b035a12dc2808e9317e52c76629832112022b1a4c5cc9f12fe287c327898b0c262eac24d832d130223ac0d68189163a25b2652c4f703d2150264fc97f143e193c1958d08993b236423d88e298a7314c23d8c7a943f193c64e89e893f73adc50f8a15096e1bcc5198a9313f5118e585802086371bdc73a8437096e118c32080ef0635327661684350c9e32e258ec55506c6322a551c3990251262e32785c883a7011c1d5801f03a525d61ae84628c9f1264327485d90ba0d8c4ba4949865625224c3c23f0e2633ea4c2c1a91a1d249607780608c9f349c32789011a4a10d44f388ed864229d2386c87719ba289a327cd271a4a10d467b8d2b1316193c23b847d01ba0c840a88aa30bf22492327cb1d06a6115414586970c4e1c344c38c9b035a13942a5864f1cf61402386c613065a23b44b681ad00161c344c248ed8a961554476893b19392c763ad8613131a06b4190896d0aaa2adc5498a6a9317349469484351a4a349c67b8d2b1316329463881ad0c2e25b4190854b15762c7464f4d2b988228945158a1d0de6289c54989f89a5311f45dc4d279a4e34941958b2c9a4f10d44f345ad8b5a1cca692c49917a5140e3a387490a063c52690c1b10382008268fc8a9064a222a536c32b13e91a963528321065629b268dc32b14213466164861f032d2b765ca831d15b91fae3f58b46939318a4760497f92fe272268bc58f080533367748576927b33342274859920224f23b3c85914691d763b3832b0eb91d9e3b389d29267255449989208dc71b8c52047eb8fd627fa68ac9290642245250cc3211431344e1928b529a23245419589468eeb1dd467d4657833202ba053c0a70b82195a634c49b18d12abe24d8aae9a1f15644b64d0d875a0fea642c32b122925b63178e7b0af9) (ReplayFast.packedGroup 6 0x1372204c425010110164b8858d09161014204890e880b122c4b8858d080a1026204803f01a510162c6860b080a1a9c121897114c21634459813702921814278854704b2186c507c0ff1392269614883d691671a9c245824312e229842c6803f039e26944c484f10336052c2a389c90c371db437f84890982283c56d861b1c822554459869c941f1bfc48c898f8942228a459c24115dd1c5e2fb86030e2e0082386c14302bd193619388a9094222ba2d7c2d30c99122e00f8243003216344b884ef026e073c21a860107650bde06d815e848725c45308eff0b1a182c12d807b091618dc31885fd026e0f94139898f013a001404880b106b60a441e0857105ee023404d8199048616bc0f0448b80f625c4530858d0c1613bc09b81c909161c3431b85ff0bea1a9c1f1838f000a0a4418b80ff07891c362c6860b141d186e32386790e661c3473a86cb065a186c4594a0f8c0218da505c10d02bd230625088c0940329c453b847f150127f62da85d881a739f44cb80d293f7189c4c4860893ef10a42ee49d18852177a4dec99701a600824ddc349149126de4db8b568a3f2b6c599851f1c7d05e62b881789267122407e80cd126603124dbc4a116f926d62d9839490eb128438d477190ea274419688aa8e371c6c3b889ce8b932e142e44995862e02fc30440d381a603e24b8ceff12e201044ca808107ea03c429147198c521c622c0c58102e926564b8899513370fd47a9499785ae0b64010497d873a25f24cac9710b1a182c4c78f550bb5262616e8988931f261431b498d93ee264a4c5c0fb023525c64b8841309162ff24b8c97104ea14342c6860b130d262616f8020930f18dc2ec8985852a00124c1ca1d13d105660ab8159024525c603d8949164a25c243ac32b10e925f6074863a8f8f12cc637471d8e3a1f1a4b8c58d12e20ad413d4977851a018231dc63b02e60b5c01049718b1a182c14687a0901710a42ed470d9016276a37fc70d0dfd25ae25084a3181125262c686e29267055c05e8118921b0f3c0ba47a1800a18da3b6c7a10eda24341948b94925b18a422082df0c110356739802101aa0542491c6a30656216248cc32f065621ba48bc14302c5243e42c86a306561a8c42c88ed865223223accbfb0eb22eda236c0ff121e11b421f83c091471e8c5ab489980f60ffa447c0ff00c1221606d80f69107181c18948599672215e594847f165d1f6e5ac849b16e51f1e61884b718751e8e46f8329141d086e1a5834914a90806100821f0436082470a40b9817202ec30447a1910629123ccc551118e2fb42a98bf6804b38740128e1e8e1b1e8c42b8b7c8dff28d443c832f13a91b8e30584048da3185463e46a78d4e22643cc46b99a362d62353c8850fb5122e30583fd8b161012039c073032a06341aa836e80e7086423b819500e60c6e212864e84bb0cac4894073891601cc3148b8680e7065410c84770d72122c039825d1d7a0b8e59a832b13dd09761fe80738916097431f82e306363af424d807286373af468842e385b61a9c75e861f06360cac53682e313cd1a9e3148ebd0d4e1b44370c85916a91b4616d870d0aaa273c5ac81ad0c2615f43818b0d1cea0d14210425d8432122c75e825d07fa1bfc23d86e10da1097610c848b1d7a0b6c12e86e31a2211ec4a489168dc71b8c24d847b14260cac5ad46e38d4e1b8c42c870d85c6346a371c4e7139e2d645aa8b49035a184c2aa859d096e1404749863c8d4f1c345a5425d89160b6c353825d093625da353c48b1d7a0b6c353849b04b90b8e14f859d05c61ce2353c25d18ce283c5ab8c63186e06b430e84b712e1122e10c8477032a122c2c78425152213842f981e502ae0c0a245c2190916065423b86a6891733ac24586df8ec2126c35fc6bf13cd1b4e5368b3a8c3f126c5e845038f8e2ec2245cceb12661b8c27386d313e606b43d08add15020b2430f831d0a062e44671848b0dbd2176312853c8eeb191c317832b0fe117c619585f08d4f3adc06e818b0d4e1da6232815e8e93289c24e89fc8be3155459b457b847e15ea10cc2191d6e06542f8818b0e911d6e24e8a008e930654383c4c709b51ae606e818b026605941fb84c709bd1a9e06e811c8af70f242bd469d8e0e29020d5c1ad0356219a327c18b09c117c60ca8487043115d6273857484cb15642aa88c684bb099465542198432303412e863f19d61ae424d875a88b729f419089ee84bb065410c863f0d3a17cc16a82db04ba17c4548849b13060c8422d45f185aa06342dd82db0c9e2454196885c84bb065410c869d05b60b5431f85f104b91a7610c863f086a1a7460686a71a2a126c48c46a7832a193c24d818d0d4e184c4c2888f0c2626141908cdd10ed1a9e5c98a2a8c9f06343538613130a193c1b1888a8c9f16ec0c683210c9d1a9e4518a108d3b086421a863f181a09740ca85f1831a126c34e8321144e17c4515425d9a2a1da412e8a9d13661d24550425d8c320c845068a110aaa09743534769940a310c6238749835a1554309896c8d3b2adc55d85f18aaa1b9c26883450d390976268825d12d917b624d845b894e2a2210cc45b04320b6c16a89230c7d116e31f821905aa0b6c3b042198c7e086422d85f1125a17b22f8c5ed09361dd22f6c49b16d9116e5a988ed16a60c943a442198432126c22d863f086a123619589e688b7)) (q (ReplayFast.packedGroup 6 0x163401d80c100f606fc4e04157884a3a6a060c04d00760304212858d0ac63a6a080c101078211c207ec101062d03564c48718818300ec02685630b1a03041cf8ad08183163402685630182052c27786050c060354534845704b200ec0ad890d004203341b38157018a03ec07e815d0d4a2fea0aec4c109120d6c0bd873d143a39047168e4f066627fc56f4157819a16340268563029613bc607890d017a055c0ae8489023905762778a6108bd030606085090c0a180c01d839b01aa1634026856302b624341b280cd06ce05e406280fb01fa12240ae41798bee181405e817906b608f41bd89b70436147c3e384c30912393a28fc4eb08bf0f04261871686f7116439e43678bee180c23b86b501fa11ba111c0fb062d05e60f583168183013401d890d0b1a158c534839b004203340ba81a701aa056c060816302be01a41fb817909121ad40ae898901f626b408f8223062d0576260835b0b9205740bdc7c7136e086c727417982f60084066844101fa26b4062846f1312045c11e815d131a26dc10d817905321774149823a82f30d9c36a819304d505763b084a10e790306026803b121a16342b18a6907360084066817501aa115c12c815b07d216ec30580bd0182122435a84c11166047c11183bf0f420d6c14a8a3102ba05e43698bfa82f3130435a84890f8e260c195851e82bb390472a8e691cce38fc72e852106f605e2060c04d007624342c6856314d20e6c01080c1017a035422b815b0c1622cc0ae871909720f5a11ec7db047a117a4d6c5f90bf60312486c58d074626b222bc04d007616342b184ed029626d41f882b90b6617720adc5630b1a182c1618eaf0c6e177c0a583f702b5035601d860b152100ee2c6804d0ac6182c01d81bf121900ee02684570b1a158c534803b10ca261c06a4a3989d628c206ac48701a928c631381ef174d08b6116873c943b287456d44578c16163402685631292115c31b800d13a1261e277839d029508b656b832514d505761ad87a08077182c2c6804d0ac600ec512815d08ae08b24b5c96b167e129c5a542a184820a82116c9870c6e08b40784a2d86562bb239ecbef0e7928960a4817509de0ea211ec3250656270a01dc58d009a158c0e289ad007608f4142823893ff0cac1a489c490cb16341d289ac901718142fb83148a6f079c0d2440d8a6e18220d1c115047505762c684ed081a26d202bc6270a810136026858d00ae068c0e4815c8dfb07cc5d3461b8252141e21e814287db13c40db8174834701341f6805710161a9c2c68507144a09f4140828b0346072c146806101f6186c0104507809a015c2c682b504fa0a0414585070a1a1bf414688649017015c026858d0c1628944ff880a943b0cac50e4a25856a015a505c2df02851f1e58087c7191927fe0c58494931f0f8c002490f804204e40b6480b84fa0a3c405480d8c52339a368c0cd0255188631086d082bb0ad4140405780ae243c02b804d0b1a05741cf8401101a2b8c2c6839f08023a7430186fc82bb015c026858d0c160574305858d009a0fb402b898f0dfe305c25187d8931f148c37f815d8ca203740c5848702ba030c0a845238a460cbc19584a310e1148e25187d681a70734069405780ae148a48cc91913960cb44524523809a263c4ff858d084a0ffc201839b1d3a148a4ffc3ed1442228c4ff8a0a94431c6c48c84a70fad27fe25387d98fb227fa505c4a7168d1f5e3eb89cc931f0fb437f8a0b131d287e4798a289433073c0cd89c88edf1dbc4e94a1389421bfa505c3ed10eb21d437f49d985a611ca4bec5b302dd25c6594847b165525ae24d89d88dfb163430586fd0805104e049841300b5243e2c680e912d6241c487496b8252180c4838129026e24ce21e8e7c921f0e94069897c920f0e7421d812891c316c40b7477f92d61dfa38bc4f10e2d22ce40683e68eaf1284470451f8a3e2cba30dc4ef0736052a2e7c85d18b91256098863688af20341f04413851a125412f809087db01342c6860b02b618da1b8c18906e10c3e00d830e82b70624098c75702c103d61bf802080d70f94277837f026d019e19688bc809b013402bc58d0c16015c31b404d81ea0134033818901ea182c2c686370bfa04dc02083b706760202033c0f50c16163431b8eff00ce0634035406781ea182c2c6804d0c6e17fc77f806700d60da40ad81290a1a0e7c4e8406b807e18c445940678c16163431b86310bfe0dbc002815b07da0f8a026c58d0c3603d477f860b0c6e17f4043813702ea01340c68906809b104c77f804d01521a8c174806b02b603c41b9404d8826027403386010bfe1224499845703123b14037833b06e601640af8f550b9e059c084802902620134036461b807e03d477f858d0c1618dc318861b031a22ce19d8373039e007c1f380f08c3703d401f861b0102062419d461b81ea182c2c68637007e3bfc03d81cf0336186c05486b50a4a062430089c91da5186e300848903122724769836e880b3a7400243df87160f7a07ac97101ea10142d7c0e90252137630380f8880b0cd4202448b890e04ca204c603026d101607a89710b1a101409b860315c5101607a897101ba04a4303803f0d4e03d44b88129026617e421e8e7303360c5c0a18a0a8487182c2d7860b0e3233ba07ac33512e2163430580f5079e04da07ac4050316090c01f840901ea) (ReplayFast.packedGroup 6 0x16b62d6862e867f121c19f484f8b2e3b0a26dc48709b51d2e2ca82bd109d1b2e0d6844e8d3b1a74365887d065e276a2d2c74b199e169466a474b8b3a1684665472f99a6336c2cd8cd88a3b29544ec414f89ca1cbc3a5851c8223053c1478110826b019409a424b83b6092a637c2cb05d531b6776831498d72adc08c424385a6090a221c5870885286607f8ecd1822262450c4c63834e2212045cebb05e2037c04545e9835a1c1436085e90a01167e27185e10b3e05ba152cb710a79081601582a483f708140fd4c5f8aaa2fea1c9c3931765317663184a11981103e1a3834d1675068620781a098a7090461f40bb81761d924ddc9bb00c131260f58357111d310e07181511883181c21d843d1a4205ca60bc28f052a03ca231c2d312c6118a05bc0b702791d9e31281ef1d82223c07f86070c0217cc3028471077a305c4fd473d8a8a15042cc85470cf1082639e8766824f0a241418126840b0824102420796722a0418e89f283f7081410381fb1c2506160c28500987b106c2e249c18b2206f44e040bd86a6226c05e8314987710e421d8a30883f18c420f4c37932e05ca616c1470c0a05ca610c3a10251295652a82f0983f0b4c06f8172982f01746088287046914ee27a83bd0a7530460218039023d303616989c89803165c1404bff86fe0f9a5fec4a90ff12fce2538c1097df31b42598c8694170b6c5054bab8bf2181c18a45e58c1617921cac4f309da15921c1c585072a0e0c088498d8ac626325cac43904050eee24183ba9727165409b433784820cda12cc173072209625c6c0cd08a52c762c58255029d1f4e3e984a916392e0e0108e73154522662cb889896e318142fb83128cff16540df87168a270fd459242458a26091433f8bf6962f010407a4ae7864227aa566c19b0975293e23e847f16910fc61f8842a8a6b0a341b5444389da04da206c5350819077e20a852903bd092e14c8236817f0c24304824b017e39cc22149bb844e0daa0c3c5c1030d259e17c83be8977092c25d487b87e22c9209dc151067e04ea418c591057e2dc21ebcacd17060d1c58b434b869629941a68ae686970d2c1a48a4e875b26241eb421f81fe122210bc96710f5085602280ec84270dfc1d6420b8b6220c2102c2051c66087c70742058426085470b41ff894212943c541fd83fa07fc105820503fa07fc1058e1084230d2c4dd41ff83fa084410b81ff1c2908161028e0e970f0eb41bf83fe970b12a42558c008e6316543984b7d8bf6181429d421d83de08ea105c20b043a085c71846918bf61a421b2c59306c92da62c9814a8fdb06ec4424673873e19cc0ec45798f521fb42bc87848fc32d3425287e095a72b4c324492f8b3a1554309862f09a2060c39d47d3925e209a3e8c7d3093e126c3e847d38fa612a458147d58faa2c2425287d28fab127c24c87d4899f20ec2528c8e8997132c2678eac95672acc252849f16d12dce0c480dd08a51b6e2ca83a50db5268627881b703b121064d08841093e3222288c60b0a212dc60dd827a96db1514059811096d73bfc08c47ad8f5a129c3d7466b894221e202ac66b00a92c8e14a836c963b12946284b19939e126c4e94b0f85220a5429e4b0d863a2a02439c9b3064e21ca388c32d0e212c06196888a95df278c1958b28860f0fdc1834aed956e048a574cbad0aaa2eca56ec2b903d608ea568c165158f3bfc091433d84820cf2561cd0308410fae2cd83eb0c71060e14c818284d30a442a24017802e09a255dc595039219ba32ec1bf041f16540ba4203873e04ba06ac0d5004107f60fe865d1c2507f6107820303fa38d2107ce33041e38ea4bac4390c5203fc23846418c3a25d432044798862187416784b308f225d255bc03501012ad601f8080955f10141bf800486eb10e41ba4aa58afe1204022812e866f0d341668336953b03fc08f452189e61482548c59302912a262d88300910717e4441416b82d602947b84a6d83de08da1c1c383075529ae77d8058802b00545354339859a0ce2185c30b06d529ae00e83aa94ab0b4c02180f88e33163438c471789d61c5a520ca4114b60cac4d84a41864a0c844e64a1d81fe0482507c9b5131227224ffc04703ad160e0e1858d0b0605d24ecc9970042033c07c49b589ea0ef42a049ad85a6283a4c6c58d038629a4742817502e60e0c02280cf0041258e30789d8921b038c07b48e18bf6308a1f5c3eb0b8922ce2d086a10ba7174c39c489d86ae24ea36ac2c30ac60d5c0f586d4906313cc29e481b851a223a0bec54f02f91f6e739812e8f930d5c3d0c06102160daa3aac59912c51d2e0c0874a8e330b0c2b185d88e2f157c0ba46dd83860bc236ac0611d4a0daa352c6d91d261a8211fc28b046d060e273817f030608fc28043978b3a184c1b7834508421d2c32c83968d3f011c07a416d82da02f4010466194ea126453b445f8e6a0e4422f423f99f6069c11f827a8583164416085d880ff01fc14045bb9d760752290c58511c1147e03d82fe87db20c440d43b78b2e1b720ecc593076d012e2ca83ec80071a7c330804b00060762288c5950ca114262538a9a88bf1c1428244578376308a1b3c045075109660d38504847b16342b181748437121c0a8417b837603220bcc7c9093e2ad20aec4871139056e3aa8bb0809b1444323403b8b1a01342b1803b0183070c2c0403b809a))) (q (q (ReplayFast.packedGroup 6 0x12945cd4d298ff6128c3f94d278fba127c5964a2d98422622103ca2d040d346e3c384ab117534660a8843d122d01160a88133087a10ec0a180449a2b03740c5848702ca13847aa81329a2312745e64c7798ee1992022c045075528b65168a591a1f0c844e54691990a1a4262bcc5713d127764ee89e88207040c08f4c5b85b2316a5dfcbd908fa2efa62dc8850382316a686c0e909b9316e0748b830286316a61dc6031875030e19f80dd0316030c0af4d098ab2152c4624b97900a11ec3fb495792ae2e5a681c32311911dce3b98be689f713ec59b4cfb89521ff260acebd182933d60d3857c99e3111c2f44cef8952200a033c06713c532d665a89e899cf0c9c45e4ce3894e2e82635cc6b164d334e06d845292cf183c169896695b7334c56f46b7868a1ada524cadb149133863fa8ba9893e2ea266ccc1516612ff624d8bfc99af330c2aa861e99ab165c03d827e830719640c185c699a70c945244ccf94fe15545404ccd966e155459c4ccb865627b2661c49b179532ee19089e298d70cac4f04af589362bd261fc4ab093e2e6260ec60d083d305619589ea9803033c3bb4b818642279a56dc32113892b2e1cc812e95570ad42a44a8784a2050a480c1f1120127de4fb8b3914b20c8406d89ca93ef27dc06d852a93ef0b9419582068f8307242ca85808bf716241d945c58b1e0eca2b3c5951d8507f62b381fc8a9301ec600445f89ca3382211c59b0b890bf6272854909fd01160228c1c84d31eec19087aa83eb108c07b82d91a422d9424380f70846181c4d581c115462b2c134854703ea0bf422f87d70aaa203a22fcb65090e108c3038aa301ee07044d58ada85fb2d941618363022e07b411d4269935603dc0e084230c0e2a8c5658b65090e205c07b81c11356108c3038aa315962d942418ebb04d2185c30c8a8709561f02134c0f7038226ac211860715462b2c5b2848708ee069c555880f0c5e117c45541f58a8e09144fb82c306c6045c11d41c7838e108c16c86071556038c07b8129008e008448382fc838f108c16c8aab01c603dc0e38021190a038c07b84230c0207d413b8ec283eb108c30385fb0c0a2d9407180f7039226ac1348b811d7615040fa82d91556071c23b821b06e6062478c820106da181460a858b051a05ba60ac2c104ca181c0108aa3034e2c4c420880f198630544b64b8185662c8a2a0c6050bf615041498b7c84d315bc2b586bb052a09a25b2c0e30846181c0a84adb902e2b2e0718ebb1d6e335c0c48165155b11946354aab85ae108a33ac593073e19d24fbc293050a27da532c4f1033605d252fc86f065e272a3e3c76d0f8e260c1958ada8b7b16f42e18e4a934f27c44b1c32114fd23fe1908a788d03183435a8e028aaf0a441b642658aae09943408be48aaf2fdc3408557119123b6643849b189520b65ec8499179919b65e9849917bd00e601c882c88e311c44e588a5065a2ce2238c471065623b2238c9f3065e21ba05fc0ff017d0a8e31484710cda17fc30380d485370a6c15189a691cf185c55648e391c62092455ce73025120361bb88fe81ab203406a488d911a239c5b283271155239e192832311cd22364468aab065e297a47fc051082a3a82458c62705a60c52449c43716951fbe3cb8acb11260cbc53247978f2e23fc1918b808f2f0c9c19288b08f0b1e143cb87b9064e1fba3cbc323065e1f2a3c2c7830f2e0c943c249098716258a471c689095630123ecc7d9168d22de23d847f11c5219e4848867053e22da226c44d1d311d8e3458215026d1c5e2c581bf0e2e13b43b14c1b966e2fdc27dc32b13e107860cc81e084a7162c27d825302dd26ae0dd80f6933f190c65d4999851a0c4a3ebc7d7102a129460d474d9d2e2172257c4b1095e2f1a188c74d062230fa4abc4ab094e1fd2430cb9d09561ff2397c8610952255a205c999134e26ac352899e830f102c0c345bf9cca16fc72345a58b4a1cba657c42504410d06303843b087a34841a04cab9d8a007474e4c9f8bf6181429e422187fe08841fd4c9d80f6165c60747958f2a1fba29bc25309f614da64cc2030c06076264ac4770239324e24f8bc8992310e41dd848312ea252c57ec37d025d24de1088afc860f06fc15f8cc9126e0c1c1404c8f9d9628723f3c6290fcd30ae2ac8b3094770f0433643018b6e0c024a0c1f3111d0f7e61583df08e11f9e2388bab05221a321d6c98907591e9e4a087a68fc306bc0de80208ae73a9c10a43ad8c523bb41d64095812a15ca3ebc4a30956210a3bcc77913e502663f084a909421f9a007c099001d0ca647f8b81065228ea3e6c7d706561f32547c4250bbd1fae52087ea87af06fc547434b86960f5a424cb3113d60cac5f346cd8d9a2122646c483077d2ab630c86131559295e4f4832114ed252e0688a56829f15240a740bd85be02f249bc58d126d14ee30e894a80e713f4039421989fa0862209c6250a750226044841292eb120c4ba49b58c4a26d20aac155016d0b462c382d0951316145444aa588722a92644c6310bea17f42dc8541185226124cac2df1329029e20580a68c43184c31048558b2a2152585c2dd161532161be8387025132065dc8bd509662f221bfc04106fe0fd41d5468d8bf21a3263ec0e3077531de14c84190b951ba621786e9175531ce0f881a494ab138c27f49db9dce0e1243ec0dd0245) (ReplayFast.packedGroup 6 0x116c23145fb896e10dc1898317068a03bc32042a58c4e0a1c14482a484470b7c1114527848a09942938cc30a8e2eb461d833e8a4f2f5c24c8bca897b12e402b82f91461116e0e08c1e836b0b4c75d81b518450b861708a59064e2292170c325065e221a079ca770f75027e212854911321c243324035806a027c4038a8f13ee149c2aa81f519d633bc57440358bf6269c2fd80f3097a2a3c4fb803508b60b840ca8d2b04d20c8469b42e1831e0e5a01ac5fb01e612f44fb8a8f13ce1dcc065818901ba3adc0b2815f08ca03a409c8119023a00d455b84771706013417082571205279e2fd89e704d212a43fa4a578d460c8450049e78bf627dc065834d064220064f184a113d117ee4fb8a8f0bf607d467587f999de2eca2fdca8f097a27dc2fd81f519d60fb40c78397100212a45d845fb951e27dc53981f50c6617ec08147f393c61a2624d89e6855f30fc3f987f882071a244ab40f3951e03cc53f8321064e27c40bd88c681e7201c25e8613151e27dc07982af08b62b7c2ce8adb0b2e040c39d862f0996295a56dcd4913b50abe1f78adb01c60abc4b940f393ee03cc5474adf95be0c84193851b10dd2b7e4d7832d129e0af44434adb8b2e18cc1d942af8192183c31982af129d09566a38a7a81e7162c12a86510be60d5407949378b3a30f2403ca7913ee2a3c19089eb05aa07d421a82f6897b2a0c25e89f714e6201c0fa893694e733ac54749f7840e27dc5478adb0fba3acc5394adb864a2a3c4fb86711d66081a4fbca8f040e27dc1f74a8f800634b4001866d0196177600185dd17be2bfc10380030bba2f7c59c8a81064627dc4428435119207043038997094612845d18aa317691776103800316722a0419188c9149218fa214c2c307aa17742c78428926f12a45db4003800624dc54783211a6a07d405645b18b620f52547c0031a5129de2558a6e926f000c49b8339126e000c6954937840e000c49b8325064e22945248a758fba29ce2548b28926f081c52c832f110e24dc524c487188524de00186718f7612a453846618b1e2a3a24bc48105e5000e00181890839123e75b8e6e8007000c10389f7110a183c21a860105b20b5c108848f0b5e011c5c189db064a2b5a247c9f7040e221430784350c02084453a89f7040e221430784350c0208441a6ca71094229da108c18b02ca19c41558ab481d3320425884b71775000e1088d2d0006084457d8a8117f60d3407480dd1d6e06242288bc502be2f7c16781250e8e1b2424b40e9840e000c0fa800301d208445408b39064616bc07b80f91192011c0d8860705b22e0c19f8b1284231984108848f0ee71dcc1908d348ee7114469546618422198404f852715cd19860018211091e29243308937069a0c8475b845113ca27a462b8772926f12f4330c937068a0e1433049db94de128c53b493795063adc2288a7314ee39bc3b9c4b30099123e1038211800607d41084339864a2aca108c33904220c9469343399a520846001877313b6084419281f51999084600181f513b6000c49b80e904220ce423b8d0d02a10ce630c862f0e6a1b2419c8325167601342478b2c93b7000c0fa8a5901d20cbc48685af01f2221c0dd81b118b51dce53c8bd30ee524de00181f515b50116022807b1a31000e001863e8a370af44a740038006146c3faccbb14e1149e19087788a37000c3fa849b170112f619089f485ef33ec5d6418389521eea081c59d0305000e05680030c7e335c57440038c7e000c08187f5097a191c39a86c90a360bdc579451b8c8e1cd43648af505ef125c092818905ed12f65db849b17a9040e23b818901b622142938122819706344ed4003800602b65fe8ce08007000c056847713ee353442c8a01064a340a056c21106b6000c132856f020639442428adf1502340c59c409f999e29e2001c9370005009e5f48c5f17f1000e001847713ee01c4013897e80e3062c0af8edf0239009e53a8a008007040c108835b00062e5c728400383ee0514108835b05ca159428d8ba913ee388c07b80f9044a08c41178e3d1c36391425e8027013e000c7158071015a032a5d4c103172f12144bf8adf8cc229d619287f799422ca23faca71068f126c53a4103820615bc13287f7068e1fd45cb8971065e353c4434347820615bc13283470fef08441ad87f71ca21ad406d8d4c8fef036c56f4103926e35445d4810304220d6c3fb8e509aa3040c2a387f7068d2e5e2548bb48fef1fdc3facb970fe9353e1928970868f08441a34ba9820611dc1088347126f1dcc49b8cce868f0d1c3fbc4a917510d1e40388050ff21fdc25b804c842308441a38a589a9b062c0b2815f1dfe3b7c08d4adf8912062c0b2840f82be3bfc6a1410381b60d6c442843505b2103c35a8489020608c43b98661068e394449bc63f064a3332207c43501b6062c25e815e868f08442078ade842324dc1a382111505075601f81d49a9712ac5d14d498642309a6a3c32113d9351606e818902ca057c55b8d439dbe04626a0c4a50ff934fe25287dc9a6b34d43d54d3d8aa62f8a69dc49f17a107d607181f5038d34e63fe849f17952f4e19388c301c607d2246c48d17a534de25289e89a6b127c4f34d2d9a5a20123f9c49d0fe534ce3fe84a517ad34c607183b89a5f038c75d4d2d893e2f4a695c7bb094a29da694c7bb093e29d25cdcd290956)) (q (ReplayFast.packedGroup 6 0x1bf40f94787919612ac3c54709894e1e2237ec54701720d744ef870906561e1a2b9c48501fe287408f818b0ae502e61ae80b903e51546083868c87cb151c0a38c2d077f13bc27880d684870a1413d41f38aa2231c2a98bec817f22dc1df40b9804e13ac3138547017e16540f980b9130e1bf205cc1f309121ad405f80270a8e13ac10785950296189c05c837d0b5600e405485e4817307cc24486b5004e151c27580bf041e072c02586270c1602e20f9c0bf004e07cc305854709d6083c0e58595130e10e44fd814b073e18c41f280050c4e2c3a05cc021131202e20f9c0ff017e009c2a384eb041e072c3138a0f03e618044d241f38a8e009c27580bf041e072c2ca814b0096182c4968021073625ca095c4eb0c4e151c0ba8cdf0c6a0e941ce8bc10bad02fe0958547004e02fc31a824303e51e1e452855b166d07ce31384131d9a259c0f94243804e02fc095850f0b2618d427582431d9a25cc4ba8c8d05e514f627583a50bad04ae013854719be189c095841306fa07ce0f985aa882713ac31386fc825704ac14a89408257009c2a384eb0c4e14f205fc0270a8e19bc275814b008e189c0958413017e3af40e78ecd0f0d104e2a388651d9a104c14a83d890cb011c1d4830f89860dd2095c0270a8e19bc275814b008e189c305839f0736262409586b5174e12240f880b9004104ae01385470cde13ac0a580470736262430580ff10ca0c3c2208ebd019e04aa432c0270a8e13ac0a5866f008e0e6c4c480ff0c4e0084532831686bb151c013858d06ba3a6a3c3ca65174d0d7601388cf06ba1e1c2c68547130e219453489459ce622ee4a5821a8f0f233c2128027007625143c384ab1176154c5cf47878f0e154c3ff435d804e233c01d835d0205274e38c82951275269e0028287011125162a384eb1289268e030828b052605ba4c5c0cd1315251631385b50a7b07cc29e4927949e2d7423d8b4c825704ac4fd40b981f60c5c01c80a90172047a080c6290201233e01388cf00762e6a32fc32b148d0aa62c6865f055205d2431c86304f9240e30289029203151c48049038bee31b2480c021069e0e6c32f48d58a8e05241cd8364919f009c2c6803b0ef20fb212ec25d128921f62a382c185820a5435d47798a8e261c1cf8675029613c44a5474d89062e52123c4ef147504ae77d80c4817f011c27586270a8e02fc4c38ba7131207c42eb80211ce6252c77d812a817f011c27586270c16151c66883a909121ad41be85ab007202a412380bf023d078e14a8900804f078c43e87790e9a009c52488488187183406e818b090e030c09984e113463d540b241e383c6009c3a6877910fa152c52488c399962cca44fc6330b892046253881090fb21f44618ebd113d230e43e82f6913f009c66c487d83c6152c44f887d1d7a27b244fc1e30a962ebc25487fe90fb078c013854b06562cca436c1dd11551de63bc8bd710da1de460a87791a8121b63bc80271661217e1958a16900f0cac51f477983c6152c5ec854b03c6009c599832b13da3af425287fe8ecf34445cf4027804e078c44e873c8e9b078c39ecd091a7a230a384c18f05491b3e44f81208d9b047409080d900bd0db6243885e85770464765812883c7078c1ab81e3004e0aec1b6466796362f6a2fdc4a1094e233a2f8c0f10111175e3068e7313f50efe46a847d11b103ae38e866681af03ac06b41e3804e16d40f186270a8e07cc1df45398a3a054409783991295147621d8e7312960e84099446189ee118227acecb0235118630184f5129605421eec627174e015c21d8afc83ab09ec0ea827c83c7118426181e30bae30340f8853907ba10fc28e45d78a8e104c0f185d703e214722ebcc0d03c5123624d84a11611078e0f1848d0656297a230c0270b6a121423045558b1e175a230c54708c207cc2aa4437954a10da2aac53f193e11a2246cc2b114911862a380ff03e61d321aec54702ad078e013835d03c5055e2c78156886f0eac179435d83de151c2aa89c883c717ec01385f103c610dc4f2835d08ee11ec23089e286bb009c2f884370a8e17ec4f289f503de0d744e985470bf610dc4fa89e503de12322fdc0270be2078c19585fb08ee11844b845fb804e17c41958b2b167607bc2a385fa88c307bc31382230a8e11822f8c3570be10efe29e853f09ea0efa0f1c1e303de10dc4fa89e513d2272c2a3847d091b0d7424641e38a8e07bc19581e316762cac2fdc35d165917c60f786270a8e0c4c2aac5b5193d10de0f786270446151c21b45278952249a013c24504ca149c62480268a4f099401385270aaa07bc6068c1a804f009c12244bd831621f2013c02704c910de30782d308b60c4c33d84bc86bb10dc31385fb096e18141ae4027804e149c2aa8d3a88c330ec10d812f01c219ec518837d00ad009e23085270d9e009c43685270aaa030c30f8ae888c3149c2f88ebd08c21de22f8c5270aaa1b32230c5f10a4d009e12285270aaa2f74132802708c2129436644618a8e2f745e181ef08c22ecc61d8627044611f42598ebd01ba2b8c60d818902ca010433d8a31190a1cf2329c4b9080911e63298b6288c310c4259847d0c4e0d743028b71062e0d14077847886bb184c31380570a7a0ec42cc846106ba199a320c4850ecd035e06b8020854b0d5c0f982a506d5149e2938d3888c7189c0f782230c1e) (q (ReplayFast.packedGroup 6 0x152c1908027066a29e20cbc7ff0a9e200a0a3c0270006051c0238547068e27bc1ee89ed13c6244c4d789c5048213a4192858d0c460b344e583d50b3215dc38a895b032d0d1e3908347004e1de601d80028e43011c38cc3210cd7009c53d854f14fd0d1e19080270ce109a65d7854f1765051e02381e3008e051a0e7c1e3028f0c8401388870aa629ea023c1cf028e011c013854715763acc00141cf804e081c0a381cf0cfe21f41a389de839f009c1038721028f19ac1348027039e00d4023814705c119ae3bc8269808e009c0e780350cd6011c38c8d1504d11c662a38047004e073c01a86951a92011c1348547004e073c01a86951a2a276a134c1cf008e009c01a82690cd70f4c0e3454193c212ac3d542698a8e011c01381cf006a1a542a0832104d218ee25589e08a83151c0238027039e00d434a80f2839f011c2a08a61074a1f3c0e781b90a8e16344c38718839f009c1038541039e151c01385410076011c34a866b01e5173e4ac849d12bd15060138003008e3acc3bc804703ea173c2d385408b9f009c0018195008e2a4c5cd414789d6151c0e18147074a0e7431d899701ae07a40d2828f0b9d1a5627580ac8ba3070c44243d3828e0f4c763839d05ae035a1ddceb701ba06240b28aad02bd086624184391596252c1dd41cf808e16345308547039e08641b6818f0ba21a520e7ca61074a151c2da81ce8f13290425587a88f0712ac5204719932e035c07c41cf8f9e1634275871910ba29940e7468989562a2a335c7cf008e189401d83210f6518960e181c68ab71f142528abc868f009c4b1855b02f70c84443404782f60d1c0238bb30ab622f431281c3110a18941a380471766156c45e817b0a8e070c337859312ad18961a380270fe90d1e0bd8027068e19ac31287828cd70d1c0bd866b0ab61a243c181c3019623023c1c689110a0d1a344c66b0ab60d1c0bd8689038607340dc84eb0a8e27641218d1a8d1305ec2a3866f0b26040a335c027008e29fc1a3817b0cd6070c19388c68cd7011c0bd85470cde164c67143478d12009c19083468c5b12a43d542f58952129c40a404782f61f3c02382f5004e1e94312c1c305c114fe25484a10f1d0bd60bd87cf05ea070c023803b004e12a43c242f5808e05ec01d802709520aa419083250f510aa63d387b884331764142853e808f05ec3e7802710fa011c53887f50386339a023c17b008e151c161803b07da198408140478a8e05ec2c682190552298402382f48a7f3c1c29f4219843205ec3e7803b09d6009c2a38789064e14f6254894285eb0f942fa83b285530a144fe4219804e05ec01d87cf043213ac2a38ecd0c5a055c154404790fa05ec02385b50e31011e2a3817b09d618943e78a61008e00ec305866b0f1214f43c182f507522abc14889b48f0716341cd87828f13163476682a90f070f9c657466b82f600ec1f6462d864219aa10cc4a90f0505ee01380350c5a08643c4817b0ef11e2643e8219804e08640018bad14f212a43fe8ceb15cd1d9e307843501b6221430082108b8b236c2548790885310a449d4219804e000c10c8767004e000c31985c502051d9e013800304321d9c3bcc027040d1d9e2a085a707d915ce2b98a968e43009c43e803482f7009c01a800310fa05ec17046fd864222d2214c35b0b4e16d4214457389362ac22a0c5410ab20cb44f5454190de0c8401388868a7b151c2a083bd132d149e4ea84a31399143e55b816489c333f4685424387362da2021c28b048500fe01f804302c90f9627585ab06fa2e9a1aec52712721eba0f1cca910dd040622081008217164c46a40bd873a14f2056c39f16d1009e05e810b015a0d7401385470dba0f7405c8a39073a078a1eec9f10a9e27b20a3c1c307c902f61ee80bd0a9e042c05680270a8e051c1cf839d14722e7c2a78d10828f009c1ae80ad021602f42a783dd09c2078c5cf84a3028e2f640e281b3090e1f6a0f1c5470c1613ac0f78b21187628c47548c8916160064455828903c513862c9877887bb042c05680270172145209fc9bb0231031621e812a817b0d74172810b004e02f41cf8ba118360d7422884a317b902f61ae82e5021602b40138147038a06cc7398ae3183602f42c984510fad02f60a381b3038a39cc2a3898702962624095894b0bee03ec05e813f0189051e2a381470c0613bc278894b0251078e08a821c8217078c270854f02162eba0f1c4e10216153c1ee410b815a009c59085470c4e07bc2d5835d05120a5427581e314620df45b4810b12e513861ae8bb306ba187a085c5470c4e07bc2d584eb044608dc030821d0256043c085837d16d210ac27043cb8796313c2518c048797128439041e3815a009c0f181b3038a070c07f835d0172182c2a383cb090a091c1518e8316d2114460d854f0ecd0f2e1ae8027015a02e41e5854f17b2104e2508bae83c703fc0568027017218a4305854703c618d42c982f108261214123814719a215cc02e82f513120df4151441383c6009c2c9897287bb126c5e643cb99ee2f720f1c0270a8e0f42095c1c5079502e60f78b21052a223a056c35d03e6009c1ae80b9015a078c697848708261654275854702560f7428789530265104e2a389870825078e013860b0872120455281f3040604bc275839d13f618c459280050a8e078c64840ad8dfa3af405646fd86ba) (ReplayFast.packedGroup 6 0x31419086a70f520c1c2d58782858f03142d782c703771fa42548b4e80ff183c2c889ab03760afc15580df00fd0b1e001861909ea16bc21982c70e6a25c431742c789ce1c1478a857d058e105a219c4330d7916be27a852789ba0efa27ac321018a1ea4214c49f0eb908f64c681c30c0a08f21dfc0c5156508461cf83bf068224cc09440b592ca214405a40c5818a062c687860f01b603e4442816502be1804108846502323bfc2e88034862310a4385831116a113a61218e7d06c91166307889f0b1e18dc1ad8cab00090cde0c584870266292427a43198316059403a8453067e121c32581328483164c3348a9081ef069c31240d3831603742438c74818b186400180c5124e0c9c07b862f0e6a1c14069824109421e942e888a881ef000c5a68b5d041222bc21880db01f203dc0a385d1058e069c5bb8b7509d224f2120c4a10f4a2d3c67a80f681a7036c19084a1139d031673880dd00060c9c0628209115e16bc06980f91d6626ac19b8c5907222dd41638ae5129a0494324824106321c0a062c3210006186406e862f0e6a116448380d30d4e149c1cf8673018a2b8a22cc70501ba000c3aa834108b20e4432486fc88b316bc22c46fd8dfa035c07c4755964e1274596474f8a1a199239ec66902911c3e2a4828319a9034e2d7839d01a51a561ce89968c4b31dc2a446238f7212ac52d45ab8b1a158c657824307cd15ee494849b125512f660184a3189911364a38b5516a2314c570442995c209044a343bf83b20efc33940d78c0e035a1ebc2d50c450c1e2b18306848f13ac1234387890e12f21b2c24306c907d631281f48703109468b4367870211321a5c59507ad090e2778242868310ec551413b8c52283a072c5070275034e06980e48673157c34a42b199aa15ec28f425989422d4a0ffc59302e907b60f682b10469055e158823682ab180422b4147828e157c27581c319d219bc2c9890d11c203dc1b3837d03da16aa0a3c3870ef6051c1b1815705aa0fbc0aa81e482af158421441478e7a1dec2b081470ece29240ab810a828f1dec2b0835b0006051c12c88e703fe036c44281a70d6a12243178e271ca21cd41a587050a0a25b42238d130e9d09660a3877b0ac207fc21a888505b234840f689b4828f038c63e81470e1e000c473862f0e6a1c1419b83390ab631040948aa304b10cde1a08aa3066d096606b8258828f000c3bd856118fa1c3c0a38c7d11ce18bc39a870501c610d4442834115c60cdc0d38391190a14145be8a4b06961d523bdc035070f0b4c31381ef06260c5c1c383b9050e118e0838234870f0b4c31381ef062612e4111845b08c6348433d83870ef30a542a24777978e11ec5db473d85aa188c21a801d027b04f40f247219a0e32fa267c4cf0932127c42344dd81c6137410d47199686128c5ba470f95e239c2384ca9709422af206bc2d701ae30844cb46e786921b9a246c4e10e122674120848c8e131c241208b0309322c12384cb7f18991af64498b488d13265c34445bf864e1af22dec5bd0b7d17ee2fd88d90946232a363ca2f0942282235ec77b137d1a264ec801b0eed1946071857e8c4730041f74519838214620f4c1e91ce5073e0e78b588b07160c25084a9107d160e62584a510410f761ee8b85102116063d684a911dd15de2bb8951104515de25484ab18050bd617a88e28aa711fc23d8a148a7f14fc41284a5189d14fe25084a9108507a612881e88a7b01d44e04413864a1b1c5ba41e383c6104a12ac61504a912c65f784b10e1d042e11f83250215104e47a881e87bb2e144104147828e29421eacecb01110f4e190872c866b0cd454584a715290cde07281c1036226f20f4c1e903b90cd625184a11509039661180f701ca265a0a3c325028e1294344426984d220a4253881884d312a42558c08847f216c25488b883ff026419281f38a7a2a5425287be83c712a447241cf928e2b8419b8b528033006403e419789561af20a3c7bd09461f0a085c10b150a12ac3df410b8952129c3de40c18f0e12a438440478a7e07fc46c4003808e000c0a3824503e61744060854f0006011c0a3810b1742051c0238003048a07cc1e984a704d1042e122810b03e503060238003032e0cd40018047028e091401385470b260302085c1c303c6042a001c14700061d9c0018147004e011c11f81950ef1000e0a380030a8e160c0e783d50aa6346a1eac047000616340a380270a8e03020e7c547028e000c2c681ce818329ec19380c11189000e023800307aa152c43043d58ffe0cd62558b9e8007051c0138003008e151c0ab83350a9634ca19acbd91d66104a11fc547047e1f0439e423f906206ec15f823e84ab185c30c8aa683c70b6476341cf8b0207340dc8901003a27620a3c047028e1c641ee4147808e078c4f6854b13d600ec0f1804713da152c4f581470a8e1eac2a084a5039e27a20f1c32103c609542a98027066a221a0f1c2550a96009c47f41cf8b1a10941cf8661080621a46644147808e051c39083dc828f051c0e78591008e009c2a3803b00061cf432882bf0be6305c2ec41cf839e051c023854703c627b42a589eb060f16441834255808e009c12a434790c609ea0e7c147008e009c2a38255039e152c15f88ff037e08fc42a4147808e051c0f183dd13da152c4f58335804e274c10341478e42009c023814704aa))))) (q (q (q (ReplayFast.packedGroup 6 0x42a05bc10b1d7a02da28eca4309362fca211c42319da1df21f7c4e50a5902de085851d07de0b4c05b451d82160b4c28e862703de051c4e4863109e616dc4b385448a3b05a408580270fa229d43fc837b0dce0d243a183dd0902326c24f884c886b168458f437b86f612a421a42118832084228cc5190952127c4b745198f36126c3ce448d87220bf221ac49b1075084e212840304260882176c3a50d2904f62468a748217042c675813c85ab0b54250899f0c860bb439042d58a321c7c395413d8216174421a410b82160f5c00e82d50279146663286f918c11236192867083870a7c459410b8386042c24084dd02d2006421444818a32149c34484f90a3910a62148c45093e209a085c16909022d940854481838605a4243810b82161cba0e1c1c307d910de293851c838724340e1843582d21772011c63100450bb62d08cb283c7078c17a83dd0d4a09a216cc8130fae205c2688a4c82d305a421a843705da0b5416c816903121c3221bc88502d1099e246826709c110761ab86ba86d3120424b837d086d05a60b4894f0aae0da420e45578b5205a22a9c4d104d111ae2b7855283eb237c25088fa82d307d41f6406d88ea0424235405982ce05a402c891100d9154e132802e8867212c24f8c9688372fdc5d1841b17bd104e21984128a4f0f6c344451d8b120442285cd4b100905be015816e8a130a5464f43c5878a0e3a25ec2850aad12be28583b288ff187c5d940e981d232042578be088671a1c21944739906329c25b8cda88b316744ae444d8b7a39ac72485c11cc510ce3948bf8885312a424d883883eb07d448644138d0a2fd2202c74517650efe67186f286f720a424f8c4686bf131c482435b96b6127c3f143378a3a2cfc24f87de86330b5c3d8849b0f5d0b5e254849f14090aa63c6849b0f15084638287130c9233942ba420781ba0c620bcc83f093e321a0aac78f093e23aa08dc4730cf627ea05ac6150c2e2d7a00cc019016a05e406bc019016a035c1088a6681af0aa405a801901ae2b640c58a6700062b2410382d701b6055454d811b02ca057c4988073155201a422c8a5308f62b541a486470e861cd45678193028e17ac44a42a9816a006454680d701a61422108c6af065e174444a4207816a1aba06bc019016a184456040b5803202d406b8670839f0d7c2e340d781ae084424281cf0316081c06d85d115a1084600c8211030602d400c8a708423081c0e780d70316036c2e8815f02ca11945b542078dbe02d60e780d70032034c05a80c501e502d600c81cf01ae034c05a874d01e502d606b81cf01a6121c00c80b5055212ac3f540d39d6e034a0e7c0d70032081c19b857301ae081c0e78019066e19c408dc48501b6084408d807300e108460aa8254839f006406b8207066e19c400c80d7040e0cdc2b9820701ae000c10881ce866f34a416bc651066d09562f6881c83e710a415441cf8316036c442815f034e119464a896c81af00640e780d7069a03141cf81d904121a9c0e281b3094a39cc57182a883b319cc0ec80d101c20d3a06bc01906f6035c16b8a0081af0dec00c800301ae07cc3848885034e25b430a82550942298c55f832f028e224212ac01914ba0cbc12a40d786f6073c00c800318fa038c1088341077e156c4b680d71a010b5e63e8e6e84ab006444581471531084630b888d028e09520e7c01913b50316071821080330c9400c407f897a129c2508c1880332cd419280c5040e31f403f82d706b6006419385af039d006616b807f06b60314219820718fa006404c435b88fe0b5e16b8207018a036c2e88ceb06b612146a6435b840e0b5c2e880c518fa193216bc07f0866081c16b84130a4e006401a41cf9152051c0e7856908990066307858f084a0d6c31b830300321012293c2d708ff081c16a81e587de02de05b81e488270b5c062847f040d0b5e10380c501b60b5c2428ceb00e10b5e1038885034e000c30c80c518fa21644b6841280ff10cc10382d700fd0fce0e4859702e60fcc302886a87e707240b98c370c0a0eda03fc003040e0314219852707e600d42cb860f084a01fc1558e9b056a1ab42da856a8a4f000c0628433040e0fcc23fcc7d01310fce1f982d783920b5a1f9c1551d6e1fb430c83270fde221445788a9034e0fca07bc39101ed0fce23f896c85e7120c179431b890a0c6a08dc4850316036c0b2815f156e046c76f8ab507e510ce192843312d5115e5aa849b16dd10ce22b80c51d6e1944219451d895612743f24457864a29441928457018a3adc42b4457864a294422b80c51d6e14742e8864c89eb13d459e84a3169914760628eb70ec213d625084a71681115e116871914a218640018c6312d9031619280c482ab062c669407f82aa01fa16bc5931846181416c82d7026e0e6c1d18020866f038c0c58769066d0efe071834101ae10d2188c9e508f6278a05ac593082e326410180d3073e3b3405a8132858f3bfc0298280816b02d4607423d8aa6280c23e8a06818b03141df82c709ea14741938527018a0efc163823d09ea14740e180c912e2051c22b83110b5f12a43ee44579356115c32d80df132e0e6c11f451d890e038c0a889070c0e10f473e81728407268428e820288670c843c444178b260e7c1018cc70a3908f621982c7082e08f406283270a4f1e1425488a88867149c20bc2c7077e) (ReplayFast.packedGroup 6 0x30619780c082bb0bc40ae422786d225d20cbcb3313961b2c12e415d806e0f5c01b815d032e0bb44534197806e0574255878482bb00dc0ae8037000e065c3f5415d86420cac31140f38b0a0a344be40ed8b0a03b44f64037806e2e6a076c5610b6100de01b818f01e603b40ae84c7090e323c24b40ed806e03b419680c0806f03cc2d3803708fe040a076c0f305e2160201bc18f05e218a4242822d143a253c01b822706da088c07640f382d203ca080c01d020113e627b84f886970d2c38b451d88762b2a28bc7c70dfd10de3e687d8873b04a4024886c83fb0e4445540bd8c322a82035c28b03f900f60e3807f00d60c2c33f803d086e02f4215833701ba121c6a640bd89d62e4c1ce86db0c6614d405e430b807a01ac03f81c7086e0c2c3e684a30dfe345419b4437807a01fc035830b038e2882185c52705122c82035c4370616145c03586310acd145e0e3807f061610dc68a84f595ae0cac613442b8a461bfa185c4f5061610dc03f81c7062210ac491430b80fe071c1e884f5086e10ac1854457865625aa185c1c700fe02d40f1807f0c5e1cec32c81c7061510ae242842b0c9d0c2e22b830b0a2e168428e45118e7e282227ac03b086d0f4627a832b0e590efe07783b886170c2c1df81cf12d501ae01d85950ace01ac1e88005097215b222bc45706561d22247c65f14a110e6738832b18ad10de03f81c7066f0cdc19585408813102409743c189060f0205ac6170c2a217c05a4405900e2e221e9c23f065616020adc0ff090a047a072c285111d01fe07282b300fe11dc157803b07a602540f182f5080a056c3ac8189072d0f4e2158eb0878310e44ba83c1043f0e7409740e580fe11dc10f82af07a6144406e818901ca057a1e9c07f08ee0bd606e818915da178a16ccbe108fa2f1a10fc75f086d01fe10f848f007601fc16c8595057a144439e8ecb05e90f2e2b683d285eb03740c48d431d710b6610f82d900fe02540ca8d44817b13e405e42d9843e01fc01d836c80ff123c15b821f00760254247829903c601fc01e821f007610ac7778557098d01fe1e5807f09a21dfa10fc21f091e02543e7829903c60b6417a821f0f9e0db6215836c85eb025410f87cf091e0a640f185770aa60bd22abc18f01fe08b424286ce843f00f404a848f0206087c14c81e305b2071c01e848f0206087c16181c0843f145423f41238246087c08c418d831a17ea29ac63304a2175a293c55f14d913e616e8c72891f1d7c4a78b9a8383291c19681c088ff131c0ae445b8f4208d221bc94f10110f4e481817486170efc28b87430a390b3607f8485048d095611a830b023108b60c7848501fe04720b6c35304ae05b4030418d865a1cb2092c1891439035e22a889b05161d04030403d838e116c116803d1482034c21b403d845a049422d818d091e0f4c0c681c708b600f401d80d708fe04940f18255065a156a12ac4f913dd08b60e3822d1482129c3d2422d831a049419a418d8196116a092c18d06420c9c01e845b038e155c11680d78e960af40c48534807b116c1e9803d0776035a01ec18d066a116c1e9818d038e078c19082550a5a065419089ef0c32035c31787350d9227e419082cd0312049401e43d387a6149a2adc89109462222293c18d0a4e0cd2296ceb718ad149e12a83d38c62161c7614255838e0f4c0c6c45b01a602540f181c708b614b412a832101ae0634293874889f326c427c89b8859b246c16689c68aaf21c425188788a4f27bc29383970eb514b601d845a8a4f289c1cb8a2a8a072c044d944f98d52270c3178493126d13ce2528a2e88ff16fc23f44818e2232c443c447f912e0c8443f4463941a1284519445b838e03ce07983210a81110e5c58a36812b161c371405580aa0252188c97106560c4221bc4a30411071e44281c687bb07c463983d9851a220a0e3c2f102d2071a1ebc327065e188a0f1c5470d1e000a0e3cc23038e001c3c284a907ad071e00381e3038e0062109c21311bd0f5e68f832f064e297214dc29b10cd0ee630b85ac86c334bc1f64349800e0cf60d88a75065e142a14ec4f316d90a6e14d8b9105360a7218bc0cf01be0082166c2cd06790be646b84a111d50a7614e895485db0c9444442a9865e2aca109c32316ad07965a3832311a5078e1768442838712643c641c182aa126425188cc83630aa424f84a911ad042e739821a800f042c003417381c610a2003c0070852001c26e884482173af40854147820e0182064c60309f2168a003c00706c2042a003c0070dba042a05bc62f0e6a1c144b6844f17d5001e0858d2f000e02dc2c7810b1d7a116c064807d042503260858ebd07d902de0858ebd055d001e0858d2f0216001c0a3863103de189c30784f3132a0b4c05b8d2105f216dc2a240b785a60c4c1dc8287062d001e08582d31d7a0794085845b019216e405b847705a6183c0d8862907b2303407f8173050e079c1518021000e0be20d8c1690216009c05b80c91d7a0bdc3108527034e25c4281877708fe2b0c1a487d082e70b4c067846302e50326307810b05a602dc31881e3019206c40e081a702d23af41eb84f901aa10dc2408a7505ee14643fc81c307b9120651e847b1816127463841e38a4e042c75e81690902069c3e88a7506f60d240f1446381f6088c01c811e862f118c18b40b7821634bc05b452785e2)) (q (ReplayFast.packedGroup 6 0xd5406080dd0a7a13f406480f3035e037c45582db06862c7409c869e81e7009c05a84390c5e1ccc73a873b03020afc2c8809f09fa08dc14081db03ce22ac00a8b17070616641f78405096218f206fc53d035e22ac00a869f122e09cc10240c18c1a02d401384390c5e1cd439d87050e2619641fe82e309ce15f432481a707220ac446184fb07d631aa024c05d0091027e04f89ad03d9027e0f681690246064412681ed0b220bc40d38ebb019e038c06f8ebd05a6027c01381b50cf609e4060842501e6176c13a830281830304134861312da15da060c0c112e109e63188909151109c65a9832f11b9093611781ec847f184c30b8b67065e23a2117cebd06c103ce297853101e5089607f801f18220eb20f6c09f0246107448c419189fa027c2b54123813e13f42b74047808e0cb41ae410f8ea627ba079c6270ef20c4a04fc4fd013e043c09182bf0ac216440798191006e09ec14783d681e712140c580f3143a08ac4e441918b22089407989c8824713f42b2810f0c82027a087c10f1892027a088c81b04f5043e04f810f03da0afc0888191044a048c40d85ee8323165c13d81eb1035048e3148007044a08c4111868b0322048a0f6c09f01fe043c2cb84fd0aca07bc07989348223043c04f82f312ea0dd428a8399074214cc4c48468821f0db40878eb7013d043e003848e813f0444087807b04e2027c15e84b506e206245b9848906a605844c58142813f043c088800709fa08fc188827903da0afc04f41ed89fa043c088823f000e0c4413c818b08a6031c13880270aca189c0f783730e6a0e5438286c103da001c0d3822f0afa17bc4f7832b18de09345754279847e09c403d83e903ee096c24480a91cf2347402a8cf884e308cc1188548847f165c30680dd068208fc15f8aab0bde08943f080fb12ed08fe2b283890c6d043e0888523022213f408781e9840e001c08dc457022f278425389e2821f0db419a8007087207bc3138111004e13f406e837f047e0e24022823506e63b0c39a827104f21c141ce83910c9227bc19586d709462d12022c1ef07121834313822300ba011416d81e90235011606e8045021e045c49a8a0b1d710e2630084b904510dfe0038027034e06bc0de88ab072214140bf873b06e50cd608884fd0aca164415f83350056089405bc28b04f500ae2c880f305f614f400382bf004e00ac05b81a7133209ea079c601071102de18880b5016d00ae2c882fb0446107c01585f301e60c4a1b6c00707a10cd608884fd0aca0afc0618c1d03d60abe003843901ba02d401382e312da2b4c0d38391046a2b8c099810f0d1908fe2c5837e82230cd428d83ed066a0abc1e281ef0c4e088c11f85970a360e54088836d108224bc26741118a36165c15e802708ee18ac16c86670a3a1f8422d834502220db21e2c4fd113a15921cac59706ff16dc14e43738eea1bc219ac335000e084219ac007066a08f41aa8363890e14740f7862708c20d8c1b7c2950dd90d8e0f7822911060b7445d435595660cac3d9433589fa159411e835f066a001c3d9433586562aca024c07901c20e84024426787320f6c1e2423d800e0cda0bbc1770656118a0bbcb7b09422d5207bc0b5034a18bc39a873b0e0a196407b86c7047a113c2a184a1034e0e443128a3281ef1cd43828733065603dc2508b7716ba1394227843105ce05da07bc73b0cb21cd43828b5101ee2d5211eca0d141203de22780f70a85084618c832b14e9026604c832b06b90696493832b047905be2fc85f7025e06941c8869681db045408b8452817b05a409e80bd0a9615640b780ed06423374443416f89fa00d205ec451017a04f40c4816f01ba3adc2f18eb908ca01d408c852300bd05be108872d02de084605e813d03122dcc24082bd091a1a6205ec13d019604f405e83bb017a1cb40b7c321066902f609e80cb017904462ce842108b208443a340bd817a04f406e818901b20d040b7811106aa07ca088c16f017a04f475b88e701ba06240af8465023a11dc31787350e0a178c2c484fd0a4e0e441bf8a55022105be05e813d01ba062475b815f08ca047423b88e7032a05bc1c8852682df18bc39a870515a614144f78321135102f605e80cb027902f609e818904ce04f406c80bd09fa0dbc2c4828d050e0a4414a816f099a006c0eb8395090102f605e826786c6120205ec13d088605940348a57017a0dcc32387350326065414c82668887031c2688372817b110c27987350c5e128405e44f38e0a1c84250857d12f206b450844d18532295c26887350c8e1722268c53516f2172426884628903120425084f28a6b0c842f4857a8a4f186c0af43f987f22bda291c2bd0ebd123614685ee85f717d417d40d981b21c9a05fc0bf065a08f21cac395046d0e3e14a84cc817b184c05e401f803e1daa192c48d025d07ce1c7890e81db000c076886e827b148c0f980070f0a04f41938325093e22b209ecd2b03e6148c26e813c83e7148c3ae81f306420c9424f87a883e707cc291c1690ee50d7e243835e8a070c6419681b089e7140c1908872892f13cc3da41e18d5607821ebc4250f0215521c7c2571825070e32a838e82ab055425281c286db0db424c849f10850db664584a5106d0da61b48499093e1e7a1b4c981094a1e72176c01713fd08fe2b082c082bb079c4e4403782ba00dc19b422d847e) (q (ReplayFast.packedGroup 6 0x10c06e8341004e01ac00f85050a020e442718ae30246181c2fc81ef06de08a200fc043004e069c00f80b50c5e1cec0c08659004e13f42b280b5032101ae013817f0e7618bc30b806b16ba12645ad406b8656279200fc0dd0682189c00f81ef0742088c5c1898904520a3427c4043808601ac75e834880d7010c08d40478bce0cac0d682e90892251a021c01509fa010c2438047000e34c407181d30265011e021801509fa011401b848705da04bc099843b1296066c34681050e0d01160c580dd0a1e0e1a021cd2f09e9007e0f7862715c6180c21d836f1105005600a8169002a009c17889ad008e183c00383fd1d7a007c0d380430089011e003823e808b25b4138849b179d010e003897100570cbc0d8401f803e137400a401f845e005601580150566253a00ac02b00d6005404f81890549005600a84fd013e01ac00f8047008600dc17983a10089010e4ba83bd090603fc3498c11004207c409d401f802a011c035802b013e007c01b82b30086189c1ab836b01be044c1a040438a3a010a00fc60d013e009c05f859701da027c03584fd002a007c05f80430c4e00ac1ab80df86d6044c0868bab145a0c52021c627008502fe00a81c080d70054015806b017e03d40c4875f01ca0d4c0c6807b04c502fe0358015013e00ac160848901be03d40c480bf031a1b3466a8453020e231c14581fa81eb01ac00a804681bf01ac24486b5002a027c12d8027008e051406f808f04ea009205fc0f705320054013802b0c4201ac05f862f0e7619640c485cb0832063466a807b08a60364312889902c2033454380f481ef005403585490319037e3af802a80d7145430680150056027c013806b0bc63bfc01782ad0ebd01ae06f80150056027c1608027006e01ac14c80f7118e0cb44f840f78c42165c085862f0e6a1cec38286590e72172c2cc841901ee0bf42d0859b0722043c20182530cee252c03c88aa81ef125c19680f68217188423b8c5705b22efc2d088b309ca1ce417387231e2a1c14217832480d7037c00a802b006e027c16084fd0b2e0a0477f827b00d6055206fc60d013e009c06f827701db023c017863681bf13f400a801f0056037c5b9818906e23ae401f83530756141c57140df802a037c78c8027013e0704310862f0e6a1c142cb84fd034e113c076819b040203de3c984a511ed03b60ea828b0402055206fc01518ae0cb40aa4015813e00ac15e801503de1f2410e40b798f6128461c40b381fe18a4080876508dd015e1a98262802b00ac624809f0056015c2cb8015004e1ad42448e051c0618da02bc2bd002a1ad40138489058213f421383a71ca60e4c5cd844d052a0dc200ac2bd00ae009c28a8621002a14e423b862f0e6a1c1415e8597016602dc11b40b3857a015c29c860d034e06f428085051ce6138c1c88129022604540d1894b06d600bc1868305078e070a00ac2bd00ae13f45cd81890bc60dc406e815f00ea0d4c45580150285015e0f381af046d0156765811e808b04ec0f88c90805700ac48c404388c22e9c0f88538805700ac0f7809f0086223c28489c8808700ac31381ef0446027c27e8043008a062c103805501b219ec02b80b304c2147a02ac043008a13f40f44045808600ac10883630479010e015862703de088c04f802706aa10e4021804509121a047028e78808b189c61d8ae301ce3c1c652404386aa00ac04f84fd0236189c0f78223187603745718389002e010c0228238808718343f08691097500ae27e805500561214076822501be3adc0218a2081db0154015848501fe18a404f80ed0b220afc2ec866107be261414a86370be60ed2076c055005603fc242846d095a1f9c1d884fb0da6053c46140df80561454108402b9232015406f8591013e009c15f85d90b3203b406183110056076c07b40ed80aa027c06f82bf0cc20f4c02a809f01be0afc3308037037a06bc2c885d9052a2b740f581470215037e48c805501da027c01384fd040e0c441b987350e0a048c0d380de81db246419b80ed0421064627d86d3118616841f7824b0e71048e27d86a1118503b60768049837a0122076c09f00aa121c28e89451312079c0d78537046e08e414c80c10722032627d88c30826174c17e40c1825e154409940558182032475b805510e9010e2cb8cd5051a010a02ac1f70182032475b80ff0c52027c12d802702460fa403d892302ae0c5425c8e791c06348c076805519fd055e30085f31cf1048e06080c91d6e25ca021c043111d03de36988c30c26117c32340df83d6055a064c0c10a2a0262060c0c110ea032406f80c10dfe1dc423e8027016a18bc39986f71cea1db416784b3068a1ba4571842b072203dc569869c8193030406440f78b2203da06fc0c109fa10ac2cb80df00f621d430680dd02c61c3c3498ec50c6d037e05a80c10dfe1dc423e812301be011a091c0270c5e1cd4382869d09ce1294380857881ef1db429d82cf096616641a282530cee1ba44a58c21004203ec40589a281e7088c01040df818210ac318884e81930aa40aa40c1816a009c06081a5019203cc15f80f70a92069c06f896d13de0cac12c86d681bf0afc06f40f78182046a079c0c90182009c07b83d081930264060c0b5004e0d5406e80c1057e14f421c862f0e6a1c1406482e3055e19240f381fc81930d5406082bf0192037e12785ee8193) (ReplayFast.packedGroup 6 0x106c21385bb1c4a0ba471b40f5936e12843d140d78092002c00f80d7110224840d48a3509fa074452287b71d6e286c259856f098a38e206bc00b09fa007c0e881ab01ae0b1414d80e58ade38d206bc0e508aa0d4c06b828306e1035e1a980d681cb007c07080dd0bc6062420740e180162112060c6270a420a2c105409f85be03f2039c2dd01c901ae66284a118cd007e00f800b0c7d01860d682cb09a501360c480d8807f168401f4049801625fa01fc1cf0db1007e026801f013e002c026801f0186142a00fc04d0016007c01f8049090e14744c4853901ca011c0f381af09fa0d8c2dc85a5048a15941e18e5b1cd608e400a821b01c2041c0b78e2908ba31fa01fc00b009a007c27e82070a15007e026800b01ea13f403580f7090e14e40f3801f0a3a034400382450aca01cc0d3819d033e041411d8107018201841c883450a0a102c381869b068a0a541ac84cd028216941f3803f1c5e124472f4105890e14e40f384fd01ee1594039819f034e0914023851d05320a1c1448883024e04bc26385a5072239b433e847281ef121c29c804706c503d600580f50099007e24381330afe086c035800709fa03d429c8363048a15940f380731106069c0ce834508160a1c11d8851003e16e42d28e211c86097c72640f58a1601ae035804481db094422a40e181c2252c4c481e70df608e200ac1af002903960d78536817f01f420040bb80f6058c2cb863705f6055c25c8750809b002c336403f962228a41508ca2803f10f430386030bfe17e430689ff159a06741c78882802b079c1ec81dc8017007c0b4800b002a13f400f804d017e140a00ac01f009a005423b8c490175005600f804d09fa005400580bf004e03b432387350e76146418c87050bd219640d686630afa0e44223810301ca1fe407b8299007e03d40a98589104503de1ab8fba81eb172c377803e81db13f400f800b009a02fc1bd40e5858610942c78fbb052a242a05fc02b08fd02ee0c78706809b002c026808b82aa0cb43d9404d809a002c1f6404d89fa00ac005804d0116324c3fd408b894a126423e882a809b13f400a802b0016007c05d87b3004e191c39a804d06a6226c3a08bab01160da2026c0270c8e1cd4364870506d21f540d6808b0bd2113c2178607009a1fec0bc814d0d6e08a2026c0270c8e1ccc73a84a5093220ac02688328177133c005c01f0196002a040c1890101002e005801f017611dc05f80df065a200206fc2f90932126c46c40bf8312037456385e28177002c00a8027017602fc323873509c22004382832d0cc617a417c8447195902fe05d800b01ca0cb43ab88fc8177002c00f8189002a020603b8b611a8901de0c480dd02be178c06c83411dfe046476f835303e60652005c01f0196002a01fc1ad007d01a64b48a10807f09ac0c286b10bc21aca005c00b003e062401f84770d6a18a407f8047024a047402e80bb08dd00fe00f8c49007e009c00f818900160054270848919ee32e432387350e0a06b42f486630a02031c22385e7023a1c741df8c30809b07bc05f403f8b92002e00a801f08a2006c23b800a80370bd429c801b0191002e0c4845101be184c06e815f0bc63adc01386470e6a1ccc3828e75007e01dc03480c9003603ec21e88ab027e0fe41c88345051a2b4c27f804d0b3e002c4c840778bc601dc2e7403f88a2062406f80270c8e1cd40c985e301ba3adc01f8069019203ec21e813f01160d144c1804c80d302042f1403f80d2062402e8077007e095461382990c89037e5ea849917c1032606e8341031203640af8b8303ce050c22a816d0329022e38285e9107a198a00fc01f002a13f40648c0d000e022a064c0c9003e13f4015871b01be126c3b740df8192007c27e802b0e360cac197849b10ed032627e801f0056084400f80df09fa005406480e7808e1214320818b063628742b2805d03ae07ac4478287046d032600f84fd005603243fb40e59a0a28da06fc4fd003e00ac08d404785ba0572015c02b0a2a086416e81f1139100ae113830e803f007c0238ebd005629d2038c32f117a11ec45f402b808e007c75e80070055011e697801f803e2462021c32b0a221ae448a84350dc1007e00f8015004e0c4402180b50c5e1cd438280df032d010e00f804303de037c58c8015004e0c441b9873506621c14023807119e20972038c071004e0c441b987331cea189c00a86b9128e2d240d6896d16a6162414e859917e22d2a023c0470a09037e19587f281930cac40040bf804e0b3c2598345124a0ee2038c6130fe1011e02384fe803f010c00f835f00e1027e30684870a3a194c155401f9232007c02184fd00e2121c29c81e706c6159403981a7013e2cec05f835a813f010c2438539033a067c0d3832b13e2037c0648391013d03260978883068a27b435289f4813f121c00a80430192027c030888305de041409784c707e2137a06fc015026605441c8888301930e3c04f4073846e01cc0a88287110502fe27d817d1665027e19589f104ba0a7c0644073846e08e4083828700c101c61aa801f9232010c00f80c3002a009c0388073087202d431787350e0a065a039c32b01862772038c0dd0682189c0f78561187628c411184f701cd007e48c8043002a01ac21c80150086007c035c0dd090e062c19f85390266180c0388165133601cc12b82ee803f)))) (q (q (ReplayFast.packedGroup 6 0x9c32e403f803e006c00a80450cfe1654242804700b900ae0058432803f006c033802b037e00f401f80670036005401581bf007a007c33f83c10131007e0df82bd0e6201e40f5801f046a011c1a78074807f01ec48f85e4804f287411982310456044200fc629013d005600d8015057e007c01381bf060e00de2a4803c804f002c4248015083a006a00fc0150036009c01b80150036002c00f8c25094e12ac62a80c31095007e005801f086500de03580150036009e01d8306802b00fc013801b008a19fc01b8015037e00f40ec851b00d21b8201fc037003601140df8015007a076428d867f00d21ae2013c01b006e146c022867f002a02d401381bf007a0764188862f0e6639d439d8659007e01a4288403f804e2bbc2d0803f0952171c14c85490fb9005631f801b006e01142ca81bf090e038420483a501ee005419f850a806f006c02281bf00aa018403b8c83186a00f423c8037095220ba03bc06100aa02dc033802700c2015435a801b008a191c3998e7500ee128463440778cfe30cc2d080ea80c3015400d804500c206fc039c03d180d018602a80610b91019e02a897e80c3015400d806118ba14fc01b817680c3015424486b50036011433f80610b720b54703835080c3006c022867f00aa1ad40df860b00e613b41a5868f076e0e6c2a3802100ce01dc030858280ef16845c78679096e2f22033c7d300c3033405d4055803601140df81d9007a2c4a022c01b008a00ae00d802b0016148c424402b8016203c00d802b008b002c28d88488057002c00d802b109200de03d82bd03120dc4229816106a603340a1402b801634ca00dc00b003601840158037090a03fc02280ed14320b3401e80b3193204042c98081026e00ec02a4045808a00dc03080470056324408d4045803600dc0238c910c8212140058101008a039c17b4045859a01da01bc02b006e11c2021c76f065625ea01bc01b006e00ac03080c90ac6163401d8a6900ce0c2c0e280fc806f032403080430056006c01b80450235010e01580610036032401b80450182010c034c49b0622009c1b987331cea1cec32c8b2d065601a4513803f1445011605c8044806f03240158061003603d401b81c5036603f61e980f7890e2514739821e81eb032401580610036038410840438622009c1b9873b0cb2010c59440e1890e105a064c00b00c200ac66c40b981ba0e7c24540b38f9e03fc3058593048219bc1d18017139207c429982a280ab085402a408181fe164c1e5406180c200ac238405d859a040464880ff090a182c3b1815b00ba0084151837d026e08c40a54077808e3244242859300ea2a7450e818b0ec501d62c9805d0042090c1cd8231026d019e2b185ab0b661552030c63f003601842438417008a142a030c00b17cd00ae228801b803611c400d802b196a00ac00d84990942128c033801b011601dc5cc404d917e0cb44f2402b803623245ef84a101662ed200dc01b005619b40058bd713d20cac36a8b2e803701d4015866d17ba27a41958b2f00c2006c02385150099006e0308bd917ba2f8404084770d6a105c00d8b9a8103168401380e90cf101d6015800b17ad00ae0158075010200ec3d940818cda0cac01580750daa00ec69f4075810200ac33684a100ea2bba040c081005602e406484a10a2a2eda064c081005602e433684a1019214545d940c9894214541f680c9175d020601580810cd9032630980270b42132c070408181920b645fc84a1094a2edc24c84a301022e92064c061093220b45dc802708fa12cc33c85a117a100ae336800b13d60cac598802b19ba3502015c00b0cda27ac1958b3117d2009c5f284a1175a00ac5de847d096619e425185a1173a03245f140ed842e0cbc19689d681cb039427880ac81cb090c4a5867481af13b406b855f0159035e3a680d6816707dc4228077162501362e483ed12e6013447680e108ee02ca070c0270c8e124c070407580ea13d2070c0270b421d0c2e3834505320dc2064c1ef0c4e088c00580c91a65035e276839f03b2331c0e28e731156099c4a540c18abe13ac1218a308103164c1cf8cc703b2071473988ab15c6252c05f824307920f6c2af88350efa20ca03ac593073e331c0ec81c51ce62b8c1aa406b80162c1a030c2b716462c82024c5930929005e1cd83a31311002e00b8ebd001605cc75d80178016005c4f9401f8b22030c0c5807b084a03645c38380802f005c024801f00d6002c03080c300e90186005801f009201ac27e801700c2081c03ac8a3093623ca035c00b003e01243ca849f11e501860d584fd03a20b1414d826501c9012600b80cb002e007c2ab800b002e11fc2144017801627cc00f804901c206245b080e10016005c75b897e802f005c2a3801f09fa035c005801f002e03842a380ed0a9a020403a806b001603d44c98b1518f2314465b861d00c2030465e40f589422ed2040c01f010103b6005801f010201d40fa40d785820992040c4fd04c9005e00b8081003e1bfc00587368103005c00f80498dfe002c0244017802e007c00580e112fe01d60c4833b0101005e00b800b13e5012624c88f2802f005c00f86ff001603d400f80170dfe035c07084fd0c1a128c21b85970e1e3c642358636802f035c07080490312178c75c8b7300ea005c73980ed0a0d005e06e801f001613f4094856f002e) (ReplayFast.packedGroup 6 0x84011ceff00b201ba010c6310a1a0fec6148f351df6018c1f48eff003b061c050401590d22474746800514d60244049806f013a0a540b380a301620a442b88411002a023200bc60b00f60124305802300f6165400e80170cca0ffc1cd802d02c61c3c01081391de100b600e80170cca0e6c0668044803b036c1f94017803a01ec2ca860b002e327473f8005005900760c5804700f6182c00e8243073613bc28f8b9318520e2c0df8e8d00ba0a5c026405d831618cc2fa89171d0201b428b80aa809b10b43a7870e808b00843874043883e263c31b401f8016007a01bc60b026e18d4304403580160b82001c00b009a05a401b80430006011401a832100fe29bc0df84ab0f760eec2538a70808b000c5d1804d094611445ef40038016000c01a801b809a114433640038036002c01b8045064229c40c1800b006e0114190860b009a012c0c48a830006008c1cb8a7c8007013401b8189008a0c840b480430006078c032866a808b18fc00dc04d02d200dc021800b008a038402e8d250035017600583211a5101163a681d9073e062406c80dd1156057c0d984650d8900de02681690016012c4d789f3064e00d430c886f008a27b42a780610f5600dc2c9806913d2019c02e80d7073e14b421189ee80d301340b480610f56012c00589f3135e00d4193886f008a00dc3058385005a008c1a286870b723782033c169100100de0b489f30f5600dc1dd811680c301340b4863b028a01340b489f3001600d44d7832710de1ecc0b480e105ad0116005804d02d227cc01a89af064e21bc02281c5036601844f480f713c6032c3164061809a05a44f9800b135e0c9c4378061006901962c3855f05a2090c09580cd02ca0fd4180406182d212943d58cf30cfe157c27580ad0775017626489f30e4a129437a87ab0c5e14b4351404d809a015602a80578016015c1958b0c80af002c52c832116710156005852b13950136005804d000e0b84540404d8016001c1708d030016001c1708b388097002c0268a7f13e2012c0b48b36809b2fdc00589628097012c18e89f08097001c0b488c7166e002c1918a7e806f0af40df8036808b13ac2af81ff0079010e021804180160102021c32d001605ea020ca8111920c7c4f94021839606dc010403f87c221ec1c6402b8ac616347468ecb026d009e032880c804b002c05e8018803f2ae424c8ac50936127c54f80d30f95006e00d81a703b1006e2c980d7067232dc00d8cc10ac6039200dc1d90b260e7c6638007146a07140df88ab018e007c38a86c30035007e4c98cbd073e164c31c8c5307922c540ca80be8037002c17582c9158900560278040801700544d6800a802f0a34143827c80170054003801b002e002c0138a610aba007c5578287075e3d541ea401f8036002c00a82d3002e2984233836701f1005e00f8017002a001c0058027058a006c75e80250056189c16989350626041c767808880570bc40718007058a00e4148809311620a6c084802b0151009600d801505a6007c00b800b08ce00fc18b8ebd01c6001c0128243067900fe27582d303720f72012c015001612bc178400b802a007c0058ebd01c60bda00dc0151d7a005400d800702d20094116802500361cba012cd2f0029006e00d801f002a00940e681b9004e001c067831709d20e6c2b6803f00fa0e0201fc361002900ae0388970804f0724178402585e2005200fcebb0029006e00a8017000e002c75d80e30b8a00ac19781ba802f05a400ac015003e005c02e849b0085005e0058017002a007c034801b090e080c021849d086d007e2288017804a006c03380270096007c75b859501fe240c0a58629002e25ca013c01b00ce165400a80270aba013433480150036007c033860b004a13ac01f81cb008a3adc02a404581fe18a40c48057077a011202bc9890042272406a84410da200e4429404d80ce009400f8eb700360054026805594260172026c50d1d6e01cc023c1890b2a182c0354027803e019c00a8026808b10fc2618474804b005401280610dfd01060cc8134804f00ec2b640258036019c2ca860b003e009431384eb004e122435a818900820114337814b079a072c1d483e506fa00e434180a902420c24206404580ce007c00d803b0b2a0054022875f1d96023c33440458a8e019c00f801b00760054012802709121ad40208427031213ac30580a9024203bc29282a7085e13040748e61009a106a020c07b03120acc02b8370804f019c01284eb003e006c01d860b002a01140c480dd0bc63ae44838eff02b2214c4fd85d7089600fa012c067003e006c01d8595002a15b4020804b004e122435a818900aa289425e875f008e3b2c13a8131007615b42ca818900aa0f340208a250c16051412d898b02420d3c3cc82a7004a09d41b8405584862e3402a4027807615b402580410b2a261c013802101a203ec0c482ba80d701ec24a4067802a002c033806981da0ca2033c01f00360acc3af40618932010a02ec71b1145010e0218a1e808f16540a584ef00b9005e1cd80170746011a026c3b9009901762ca814b029217dc0e580f2808316540e5873d008223e202ac04b0042072c1b24047804203ec4688222808b16540e583a50e7900fe2ca84f1036e04da013c6030db639ca00fc0150116211200ac0150036007c01f80450b2a121407f818b048e)) (q (ReplayFast.packedGroup 5 0x163430581751e32269c31b400f856a00ec000858d0c16003a002c5d90bb60a5c2c685d90c1617f4002803b005617c4041800f80860a341a34001807610944a4858d0c16003c31b82fb0bfe17f43008001006e2ffc008400f884a25242c6860b0c6e0c0c00088690026177a006c58d0c16003c00680150c6e00ec0008012802b063c006803b002d00362c6800d09ae3a6a006c58d001a135474d400d9292163448284d9007e16343058637003a0a5400685d8801f0054003818f038e002c0c5801f001e1e1200ac18f0042163400a8e9a8043109401e84250316142a00ec60b0b1a109402140178ac600d428540158ac611c2009c4250a1a24fc68b40118b1e0882007c4ab095205a40f280c5042500260048169100225fc190800b069900263fb800900160c741a640099002001c06f800b06460d32000c5ff0bea17f43008001037e00dc25c8aae800317f41db80170b2a0004121820f0296002443483f71dfe0ebc04980a1005e170c025400980be18c41f389a6800318c400b83e90b2a096c004828b002209b42868273051a0a3c17f8403079230a420c8e8d00023cd404b8a6b0126016c0588415006212fc00740118012005c77d80630c0217f42fa85ff0b2a00dc1cd82c714d6021c00882811d3a03c2008c6330c620a2c046804f04b6144c1fb826f000a028404981f900220a5405840118b32170405385db11e204b445040098bfa0edc31880170b2a002413f80850026144c02980f0801317f42fa8631002e1654286800904fa0bfc20185d5051230a474680b101360a145358091050e02342a280330a520ccc12440098a1a005c1f4825b0022005448e8e8d1d02001404b8a6b01220274055829505220de40d08009011a1bac2b881e0802b005c43485950a1a096c1fd801500423bfc3188c291e6a0f245358091012602840008eb5011a02c42038199052a00cc1998171015d0056286859507f60f2400b88690b32176c00a82910072025c5358091012600cc05080011d6a0ccc0b88026802b18c4286859507f630a41e4801710d20fa477f85990bea17f42a28f351df6018c3198a6b01260284000808d003a17046f1852912c1004601180170b2a096c00a802d0c6214341fd8c29079200440108f351dfe29ac0488033014200a4000808d0666101c32b4021852600e4058401190d218c428683fb18520f2477d80630022008401c809714d6024401980a1005200041998027841a009a008c599012637146e48d7d1b8600446e0803900a20ddc0b58d9d0dca077a016c6310a1a0fec61488691df6018c14a8009052200b46e28dc91afa3cc46e18d9d0a520294406402d8012) (q (ReplayFast.packedGroup 3 0x16002801a8013000c04a80070c62006c2c2800b017a0ecc02a40058012002c09e84fd000a30bc5474005801602f4002849900161afa000c00100050036172800d03ee0cb4020400d801a002c001888713a6015a006c2e5064201040018001001a1114004400d8006158c190858d0002015c5da82c301ca2742003c007001a27aa003c00b14f2001c0b48796801b002c53c832117cd001600580bd0411000601d80010206001400684da800b163400285630002182c00785d9052a010a007c2b9000b131c002800d15f10016000894907c61634305800f0b9a1754002400f8b1a182c1e78001001e00ec041894907c6) (ReplayFast.packedGroup 1 0x1b001200040128006800300040048005000e006c0058003001a006401d81690f65)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34363 : (runProg 6 (evenMask 217) (s34363,get4 s34363 0) p34363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h64 h76 h87 h94 h100 h109 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s34363 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4998 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z975 28),(R Z5372 u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1975 u110 110),Z5712,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2960 121),Z6688,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5086 u124 124),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1128 u94 94),(R (R (R Z5452 u36 36) u100 100) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2269,(R Z5813 u127 127),Z2269,Z2269⟩,Z3417⟩,⟨⟨Z535,Z5184,Z535,Z535⟩,⟨Z1358,Z5538,Z1358,Z1358⟩,⟨(R (R Z2582 u54 54) u58 58),Z6024,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3763⟩,⟨⟨(R Z779 u12 12),(R Z5285 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1694 65),(R Z5641 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2770,Z6324,Z2770,Z2770⟩,Z4905⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5016,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z997,(R Z5391 u109 109),Z997,Z997⟩,⟨Z2054,Z5738,Z2054,Z2054⟩,⟨(R u57 Z3032 57),Z7036,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z341 7),Z5112,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1198,(R Z5472 u127 127),Z1198,Z1198⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5832 u109 109),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3505⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5206 u124 124),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1398 28),(R Z5582 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2623,Z6092,Z2623,Z2623⟩,Z3826⟩,⟨⟨(R u65 Z849 65),(R Z5306 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,(R (R Z5660 u36 36) u100 100),Z1756,Z1756⟩,⟨Z2830,Z6420,Z2830,Z2830⟩,Z4932⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5038,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R Z5413 u124 124),Z1032,Z1032⟩,⟨(R u121 Z2125 121),(R Z5764 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7682,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5131 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1223,Z5490,Z1223,Z1223⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5850 u124 124),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3564⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5231,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1496 u94 94),Z5601,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2663,Z6176,Z2663,Z2663⟩,Z3875⟩,⟨⟨Z904,(R Z5325 u124 124),Z904,Z904⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R Z5676 u36 36) u100 100),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2888,Z6500,Z2888,Z2888⟩,Z4957⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5068,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5435 u109 109),Z1082,Z1082⟩,⟨Z2210,(R Z5785 u127 127),Z2210,Z2210⟩,⟨Z3355,Z7843,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z481 76),(R Z5156 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1279 121),Z5511,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5964,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3645⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5253 u36 36) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 Z1612 28),Z5621,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2699,Z6248,Z2699,Z2699⟩,(R Z4249 u127 127)⟩,⟨⟨(R Z940 u23 23),(R (R Z5352 u36 36) u100 100),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R (R Z5692 u36 36) u100 100) u127 127),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z2939 57),Z6600,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5002,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u28 Z979 28),Z5377,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1986 7),(R Z5716 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),Z6704,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z303 7),Z5091,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5456 u109 109),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5819 u109 109),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3427⟩,⟨⟨(R u76 Z576 76),(R Z5190 u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1381,(R Z5559 u109 109),Z1381,Z1381⟩,⟨Z2596,Z6040,Z2596,Z2596⟩,Z3780⟩,⟨⟨(R u76 Z796 76),(R (R Z5290 u109 109) u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1701 65),(R Z5646 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2806 126),Z6348,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4910⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5020 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,(R (R Z5395 u109 109) u124 124),Z1003,Z1003⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5744,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z3060 121),Z7292,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z387,Z5117,Z387,Z387⟩,⟨(R Z1204 u23 23),Z5477,(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5836 u109 109) u127 127),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3522⟩,⟨⟨Z606,Z5212,Z606,Z606⟩,⟨(R u28 Z1405 28),(R (R Z5588 u36 36) u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2632,Z6104,Z2632,Z2632⟩,Z3830⟩,⟨⟨Z877,(R Z5311 u127 127),Z877,Z877⟩,⟨(R Z1760 u100 100),(R (R (R Z5664 u36 36) u100 100) u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2839,Z6440,Z2839,Z2839⟩,Z4939⟩⟩,⟨⟨⟨Z87,Z5044,Z87,Z87⟩,⟨(R Z1047 u23 23),(R (R Z5419 u36 36) u100 100),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R Z2160 u58 58),Z5768,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3319,Z7728,Z3319,Z3319⟩⟩,⟨⟨Z459,(R (R (R Z5136 u36 36) u100 100) u124 124),Z459,Z459⟩,⟨(R u57 Z1239 57),Z5495,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2454,Z5863,Z2454,Z2454⟩,Z3591⟩,⟨⟨Z654,Z5238,Z654,Z654⟩,⟨Z1557,Z5608,Z1557,Z1557⟩,⟨Z2667,Z6192,Z2667,Z2667⟩,Z3883⟩,⟨⟨Z908,Z5336,Z908,Z908⟩,⟨Z1871,(R (R (R Z5680 u36 36) u100 100) u109 109),Z1871,Z1871⟩,⟨(R (R Z2902 u54 54) u64 64),Z6516,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4962⟩⟩,⟨⟨⟨Z247,(R Z5072 u127 127),Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),Z5440,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2233,(R Z5789 u109 109),Z2233,Z2233⟩,⟨Z3373,Z7850,Z3373,Z3373⟩⟩,⟨⟨Z485,(R Z5164 u127 127),Z485,Z485⟩,⟨(R u28 Z1302 28),Z5516,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u57 Z2518 57),Z5980,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3666⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5257 u36 36) u100 100) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,(R Z5625 u109 109),Z1640,Z1640⟩,⟨(R Z2715 u100 100),Z6268,(R Z2715 u100 100),(R Z2715 u100 100)⟩,Z4377⟩,⟨⟨Z947,(R (R Z5356 u36 36) u100 100),Z947,Z947⟩,⟨Z1924,(R (R (R Z5697 u36 36) u100 100) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z6628,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5007,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z983,(R Z5381 u127 127),Z983,Z983⟩,⟨(R u7 Z1993 7),(R Z5727 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z6795,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z315 7),Z5095,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5463 u127 127),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u46 Z2304 46),(R Z5823 u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3446⟩,⟨⟨(R u76 Z583 76),Z5194,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1388 u92 92),(R (R Z5564 u109 109) u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2607,Z6056,Z2607,Z2607⟩,Z3789⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5294,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1712,(R Z5650 u124 124),Z1712,Z1712⟩,⟨(R u126 Z2813 126),Z6368,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4915⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5029 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1012,Z5399,Z1012,Z1012⟩,⟨(R u57 Z2086 57),Z5754,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7490,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),Z5121,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u87 Z1209 87),(R Z5482 u109 109),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2404,(R Z5842 u127 127),Z2404,Z2404⟩,Z3530⟩,⟨⟨Z621,Z5218,Z621,Z621⟩,⟨(R u28 (R Z1415 u12 12) 28),(R (R Z5592 u36 36) u100 100),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2646,Z6124,Z2646,Z2646⟩,Z3854⟩,⟨⟨Z892,Z5316,Z892,Z892⟩,⟨Z1765,(R (R Z5668 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2852,Z6460,Z2852,Z2852⟩,(R Z4944 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5050 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,Z5426,Z1054,Z1054⟩,⟨(R Z2185 u110 110),(R Z5772 u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3324,Z7792,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z470 76),Z5144,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1254 57),Z5500,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2485,(R Z5867 u127 127),Z2485,Z2485⟩,Z3610⟩,⟨⟨Z663,Z5242,Z663,Z663⟩,⟨(R Z1574 u23 23),Z5612,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2673,Z6216,Z2673,Z2673⟩,Z4121⟩,⟨⟨Z912,Z5343,Z912,Z912⟩,⟨Z1888,(R (R (R Z5684 u36 36) u100 100) u109 109),Z1888,Z1888⟩,⟨Z2914,Z6532,Z2914,Z2914⟩,Z4969⟩⟩,⟨⟨⟨Z269,Z5077,Z269,Z269⟩,⟨Z1106,(R (R Z5444 u36 36) u100 100),Z1106,Z1106⟩,⟨Z2239,(R (R Z5795 u109 109) u127 127),Z2239,Z2239⟩,Z3384⟩,⟨⟨(R Z514 u12 12),(R Z5169 u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5520 u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u121 Z2542 121),Z6000,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩,⟨⟨(R u7 Z719 7),Z5270,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5630 u109 109) u124 124),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2735,Z6284,Z2735,Z2735⟩,Z4457⟩,⟨⟨Z958,(R (R Z5360 u36 36) u100 100),Z958,Z958⟩,⟨Z1951,(R (R (R Z5701 u36 36) u100 100) u127 127),Z1951,Z1951⟩,⟨(R u121 Z2951 121),Z6648,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4990 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5011 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z987 28),Z5387,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2030,Z5734,Z2030,Z2030⟩,⟨(R u57 Z3022 57),Z6837,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5100 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z5468,Z1182,Z1182⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5827 u109 109) u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3498⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5200 u109 109),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1392 u92 92),Z5577,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2612,Z6080,Z2612,Z2612⟩,Z3809⟩,⟨⟨(R u1 Z823 1),(R Z5301 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,(R (R (R Z5655 u36 36) u100 100) u109 109),Z1743,Z1743⟩,⟨Z2825,Z6400,Z2825,Z2825⟩,(R (R Z4925 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5034 u109 109) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1020 u92 92),Z5404,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u121 Z2112 121),(R Z5760 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3228,Z7564,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z421 65),(R Z5126 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u87 Z1215 87),(R (R Z5486 u109 109) u124 124),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2417,(R Z5846 u127 127),Z2417,Z2417⟩,Z3547⟩,⟨⟨Z631,(R (R Z5223 u36 36) u100 100),Z631,Z631⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5596 u36 36) u100 100) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2658,Z6152,Z2658,Z2658⟩,Z3861⟩,⟨⟨Z899,Z5320,Z899,Z899⟩,⟨(R Z1790 u36 36),(R (R (R Z5672 u36 36) u100 100) u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6480,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,Z4953⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5059,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1074 u69 69),(R (R Z5431 u36 36) u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2194,Z5780,Z2194,Z2194⟩,⟨Z3335,Z7831,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z477 76),Z5150,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1271 121),(R Z5505 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z5871 u124 124) u127 127),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3632⟩,⟨⟨Z683,(R (R Z5247 u36 36) u100 100),Z683,Z683⟩,⟨(R u87 Z1590 87),(R Z5616 u127 127),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2681,Z6232,Z2681,Z2681⟩,(R Z4187 u127 127)⟩,⟨⟨Z916,Z5347,Z916,Z916⟩,⟨Z1897,(R (R Z5688 u36 36) u100 100),Z1897,Z1897⟩,⟨(R Z2926 u128 128),Z6584,(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4976⟩⟩,⟨⟨⟨Z292,Z5081,Z292,Z292⟩,⟨Z1118,(R (R Z5448 u36 36) u100 100),Z1118,Z1118⟩,⟨Z2243,(R Z5800 u124 124),Z2243,Z2243⟩,Z3390⟩,⟨⟨Z519,Z5174,Z519,Z519⟩,⟨(R u28 Z1346 28),(R (R Z5529 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u121 Z2550 121),Z6014,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3722⟩,⟨⟨(R u7 Z725 7),(R Z5276 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z5634,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6300,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4693⟩,⟨⟨Z971,(R Z5365 u109 109),Z971,Z971⟩,⟨Z1969,(R (R (R Z5706 u36 36) u100 100) u127 127),Z1969,Z1969⟩,⟨(R u121 Z2956 121),Z6668,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4994 u36 36) u100 100) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4999 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,Z5373,Z976,Z976⟩,⟨(R Z1976 u110 110),Z5713,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2961 121),Z6694,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5087 u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R (R Z5453 u36 36) u100 100) u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u76 Z2272 76),(R Z5814 u124 124),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3422⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5187,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1359,(R Z5543 u109 109),Z1359,Z1359⟩,⟨(R (R Z2585 u54 54) u58 58),Z6028,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3775⟩,⟨⟨(R Z780 u12 12),(R Z5286 u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5642 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2771,Z6328,Z2771,Z2771⟩,Z4906⟩⟩,⟨⟨⟨Z35,Z5017,Z35,Z35⟩,⟨Z999,(R Z5392 u109 109),Z999,Z999⟩,⟨(R Z2055 u36 36),Z5740,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3033 57),Z7141,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5114 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1200,(R Z5473 u109 109),Z1200,Z1200⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5833 u109 109) u124 124),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3517⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5207 u127 127),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1399 28),(R Z5583 u127 127),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2625,Z6094,Z2625,Z2625⟩,Z3827⟩,⟨⟨(R u65 Z856 65),Z5307,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,(R (R (R Z5661 u36 36) u100 100) u124 124),Z1757,Z1757⟩,⟨Z2833,Z6424,Z2833,Z2833⟩,Z4933⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5039,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1041,(R Z5414 u127 127),Z1041,Z1041⟩,⟨(R Z2131 u109 109),(R Z5765 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7687,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5132 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1226,Z5491,Z1226,Z1226⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R Z5851 u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3566⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5234 u127 127),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R Z1498 u94 94),Z5602,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2664,Z6180,Z2664,Z2664⟩,Z3880⟩,⟨⟨Z905,(R Z5326 u127 127),Z905,Z905⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5677 u36 36) u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2897,Z6504,Z2897,Z2897⟩,Z4959⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5069,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5436,Z1088,Z1088⟩,⟨Z2212,(R Z5786 u124 124),Z2212,Z2212⟩,⟨Z3357,Z7844,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z482 76),Z5158,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1280 121),(R Z5513 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2507,Z5968,Z2507,Z2507⟩,Z3649⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5254 u36 36) u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1614,Z5622,Z1614,Z1614⟩,⟨Z2705,Z6252,Z2705,Z2705⟩,Z4313⟩,⟨⟨(R Z942 u23 23),(R (R Z5353 u36 36) u100 100),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R Z5693 u36 36) u100 100),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨(R u57 Z2940 57),Z6604,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5004 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z980,Z5378,Z980,Z980⟩,⟨(R u7 Z1987 7),(R Z5724 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6708,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z5092,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5457,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u46 Z2296 46),(R Z5820 u109 109),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3428⟩,⟨⟨(R u76 Z577 76),(R Z5191 u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1384,(R Z5561 u109 109),Z1384,Z1384⟩,⟨Z2599,Z6044,Z2599,Z2599⟩,Z3783⟩,⟨⟨(R u76 Z797 76),(R (R Z5291 u109 109) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1703 65),Z5647,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2807 126),Z6352,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4911⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5021 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1006,(R (R Z5396 u109 109) u127 127),Z1006,Z1006⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5745 u124 124),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u28 Z3081 28),Z7366,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u1 Z389 1),Z5118,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u23 23),(R Z5479 u124 124),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R (R Z5837 u109 109) u124 124) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3524⟩,⟨⟨Z609,(R Z5214 u109 109),Z609,Z609⟩,⟨(R u28 Z1407 28),(R (R Z5589 u36 36) u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2634,Z6108,Z2634,Z2634⟩,Z3833⟩,⟨⟨Z879,(R (R Z5312 u124 124) u127 127),Z879,Z879⟩,⟨(R Z1761 u100 100),(R (R Z5665 u36 36) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2848 u23 23),Z6444,(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R (R Z4940 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5045 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u23 23),Z5420,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2164,Z5769,Z2164,Z2164⟩,⟨Z3320,Z7729,Z3320,Z3320⟩⟩,⟨⟨(R Z461 u12 12),Z5138,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5497 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2455 46),(R Z5864 u124 124),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3594⟩,⟨⟨Z657,(R Z5239 u109 109),Z657,Z657⟩,⟨Z1560,(R Z5609 u109 109),Z1560,Z1560⟩,⟨Z2668,Z6200,Z2668,Z2668⟩,Z3884⟩,⟨⟨Z909,(R (R Z5340 u36 36) u100 100),Z909,Z909⟩,⟨Z1873,(R (R (R Z5681 u36 36) u100 100) u109 109),Z1873,Z1873⟩,⟨(R (R Z2904 u54 54) u64 64),Z6520,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4964 u124 124)⟩⟩,⟨⟨⟨Z259,Z5073,Z259,Z259⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5441 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2236,(R Z5790 u109 109),Z2236,Z2236⟩,⟨Z3375,Z7851,Z3375,Z3375⟩⟩,⟨⟨Z486,(R Z5165 u109 109),Z486,Z486⟩,⟨(R (R Z1313 u30 30) u58 58),Z5517,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2535 121),Z5984,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3668⟩,⟨⟨(R u7 Z713 7),Z5264,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5626 u109 109),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R Z2716 u100 100) u124 124),Z6272,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,(R Z4389 u109 109)⟩,⟨⟨(R u87 Z948 87),(R (R Z5357 u36 36) u100 100),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1925,(R (R Z5698 u36 36) u100 100),Z1925,Z1925⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6632,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5008,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z984 28),(R Z5382 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1995 7),(R (R Z5730 u109 109) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z6804,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5096,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5465 u109 109),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2310,(R Z5824 u109 109),Z2310,Z2310⟩,Z3469⟩,⟨⟨(R u76 Z585 76),(R (R Z5196 u36 36) u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1389 u92 92),(R (R Z5565 u109 109) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2608,Z6060,Z2608,Z2608⟩,Z3803⟩,⟨⟨Z811,(R Z5296 u124 124),Z811,Z811⟩,⟨Z1729,(R Z5651 u127 127),Z1729,Z1729⟩,⟨(R u126 Z2815 126),Z6376,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4916⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5031 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1015,Z5400,Z1015,Z1015⟩,⟨(R u57 Z2089 57),Z5756,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7499,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z5122,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u87 Z1210 87),(R Z5483 u109 109),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2407,Z5843,Z2407,Z2407⟩,Z3534⟩,⟨⟨Z623,(R Z5220 u124 124),Z623,Z623⟩,⟨Z1461,(R (R Z5593 u36 36) u100 100),Z1461,Z1461⟩,⟨Z2649,Z6128,Z2649,Z2649⟩,Z3858⟩,⟨⟨Z894,Z5317,Z894,Z894⟩,⟨Z1779,(R (R Z5669 u36 36) u100 100),Z1779,Z1779⟩,⟨(R u87 Z2855 87),Z6468,(R u87 Z2855 87),(R u87 Z2855 87)⟩,Z4945⟩⟩,⟨⟨⟨Z141,(R Z5052 u124 124),Z141,Z141⟩,⟨Z1056,Z5427,Z1056,Z1056⟩,⟨(R Z2187 u110 110),(R Z5773 u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3325,Z7813,Z3325,Z3325⟩⟩,⟨⟨Z472,(R Z5146 u124 124),Z472,Z472⟩,⟨(R u121 Z1265 121),(R Z5502 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2487,(R (R Z5868 u124 124) u127 127),Z2487,Z2487⟩,Z3613⟩,⟨⟨(R u46 Z670 46),Z5243,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1580,Z5613,Z1580,Z1580⟩,⟨Z2675,Z6220,Z2675,Z2675⟩,Z4123⟩,⟨⟨Z913,(R Z5344 u109 109),Z913,Z913⟩,⟨Z1893,(R (R (R (R Z5685 u36 36) u100 100) u109 109) u124 124),Z1893,Z1893⟩,⟨Z2916,Z6572,Z2916,Z2916⟩,(R Z4971 u109 109)⟩⟩,⟨⟨⟨Z270,Z5078,Z270,Z270⟩,⟨Z1108,(R (R Z5445 u36 36) u100 100),Z1108,Z1108⟩,⟨Z2240,Z5797,Z2240,Z2240⟩,Z3385⟩,⟨⟨(R Z515 u12 12),(R (R Z5170 u109 109) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1339 u94 94),(R (R Z5522 u36 36) u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2544 121),Z6004,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3696⟩,⟨⟨(R u7 Z720 7),Z5271,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5631 u109 109) u127 127),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2738,Z6288,Z2738,Z2738⟩,(R (R Z4495 u36 36) u100 100)⟩,⟨⟨(R u87 Z961 87),(R (R (R Z5361 u36 36) u100 100) u124 124),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1954,(R (R Z5702 u36 36) u100 100),Z1954,Z1954⟩,⟨(R u121 Z2953 121),Z6652,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4991 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5013 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z988 28),(R Z5388 u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2044,Z5735,Z2044,Z2044⟩,⟨(R u57 Z3029 57),Z6852,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5107 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1193,Z5469,Z1193,Z1193⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5828 u109 109),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3500⟩,⟨⟨(R u76 Z594 76),Z5201,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1393,Z5578,Z1393,Z1393⟩,⟨Z2613,Z6084,Z2613,Z2613⟩,Z3821⟩,⟨⟨(R u65 Z840 65),Z5303,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R (R Z5656 u36 36) u100 100),Z1744,Z1744⟩,⟨Z2826,Z6404,Z2826,Z2826⟩,Z4927⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5035 u109 109) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1021 u92 92),(R Z5406 u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u121 Z2117 121),(R Z5761 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,Z7586,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5127 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u87 Z1217 87),(R (R Z5487 u109 109) u127 127),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2425,Z5847,Z2425,Z2425⟩,Z3548⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5224,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5597 u36 36) u100 100) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2660,Z6160,Z2660,Z2660⟩,Z3862⟩,⟨⟨Z901,Z5321,Z901,Z901⟩,⟨Z1791,(R (R Z5673 u36 36) u100 100),Z1791,Z1791⟩,⟨Z2878,Z6484,Z2878,Z2878⟩,(R (R Z4954 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z5061 u36 36) u100 100),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1076,Z5432,Z1076,Z1076⟩,⟨Z2196,(R Z5782 u127 127),Z2196,Z2196⟩,⟨Z3351,Z7832,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z478 76),Z5151,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1274 121),(R Z5507 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z5872 u124 124) u127 127),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3633⟩,⟨⟨Z689,(R (R Z5248 u36 36) u100 100),Z689,Z689⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5617 u109 109),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2684,Z6236,Z2684,Z2684⟩,Z4197⟩,⟨⟨Z917,Z5348,Z917,Z917⟩,⟨Z1903,(R (R Z5689 u36 36) u100 100),Z1903,Z1903⟩,⟨(R Z2928 u128 128),Z6588,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4978 u127 127)⟩⟩,⟨⟨⟨Z293,Z5082,Z293,Z293⟩,⟨(R Z1124 u94 94),(R (R Z5449 u36 36) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2245,(R Z5801 u127 127),Z2245,Z2245⟩,Z3412⟩,⟨⟨(R u76 Z522 76),(R Z5176 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1347 28),(R (R (R Z5530 u36 36) u100 100) u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u121 Z2551 121),Z6016,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3741⟩,⟨⟨Z758,(R Z5277 u109 109),Z758,Z758⟩,⟨(R u1 Z1672 1),Z5635,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6304,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4707 u127 127)⟩,⟨⟨(R u28 Z972 28),Z5366,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1971 u110 110),(R (R (R (R Z5707 u36 36) u100 100) u124 124) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2957 121),Z6672,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4995 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5000 u36 36) u100 100) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z977,(R Z5374 u109 109),Z977,Z977⟩,⟨(R u7 Z1981 7),Z5714,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z6696,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z298 u69 69),Z5089,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5454,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u76 Z2275 76),(R Z5817 u109 109),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3424⟩,⟨⟨(R u76 Z573 76),(R Z5188 u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1378,Z5544,Z1378,Z1378⟩,⟨(R (R Z2586 u54 54) u58 58),Z6032,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3776⟩,⟨⟨Z782,(R Z5287 u109 109),Z782,Z782⟩,⟨(R u65 Z1698 65),Z5643,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2800 126),Z6332,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4908⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5018,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1000,(R Z5393 u109 109),Z1000,Z1000⟩,⟨Z2070,(R Z5741 u124 124),Z2070,Z2070⟩,⟨(R u121 Z3058 121),Z7165,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5115 u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1202,Z5474,Z1202,Z1202⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5834 u109 109) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3519⟩,⟨⟨Z599,Z5208,Z599,Z599⟩,⟨(R u28 Z1401 28),(R Z5585 u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2626,Z6096,Z2626,Z2626⟩,Z3828⟩,⟨⟨Z859,(R Z5309 u127 127),Z859,Z859⟩,⟨Z1758,(R (R (R Z5662 u36 36) u100 100) u127 127),Z1758,Z1758⟩,⟨Z2836,Z6428,Z2836,Z2836⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5040 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1044 u23 23),(R (R Z5417 u124 124) u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2136,(R (R Z5766 u109 109) u124 124),Z2136,Z2136⟩,⟨Z3317,Z7701,Z3317,Z3317⟩⟩,⟨⟨Z436,(R (R Z5133 u36 36) u100 100),Z436,Z436⟩,⟨(R Z1234 u72 72),(R Z5492 u124 124),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R Z5852 u124 124) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3581⟩,⟨⟨Z652,(R (R Z5235 u36 36) u100 100),Z652,Z652⟩,⟨Z1553,Z5604,Z1553,Z1553⟩,⟨Z2665,Z6184,Z2665,Z2665⟩,Z3881⟩,⟨⟨Z906,(R (R Z5328 u36 36) u100 100),Z906,Z906⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z5678 u36 36) u100 100) u124 124),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6508,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4960⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5070,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5437,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2220,(R Z5787 u127 127),Z2220,Z2220⟩,⟨Z3359,Z7845,Z3359,Z3359⟩⟩,⟨⟨Z483,Z5161,Z483,Z483⟩,⟨Z1288,Z5514,Z1288,Z1288⟩,⟨(R u57 Z2509 57),Z5972,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3651⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5255 u36 36) u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u28 Z1623 28),(R Z5623 u124 124),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2713 u100 100) u124 124),Z6260,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,Z4319⟩,⟨⟨(R Z943 u23 23),(R (R Z5354 u36 36) u100 100),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R Z1922 u69 69) u109 109),(R (R Z5695 u36 36) u100 100),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u57 Z2941 57),Z6612,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4983 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5005,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z981 28),Z5379,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1990 7),(R Z5725 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6712,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),Z5093,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5460,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u46 Z2297 46),(R (R Z5821 u109 109) u124 124),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3443⟩,⟨⟨(R u76 Z579 76),(R (R Z5192 u124 124) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1385,(R Z5562 u109 109),Z1385,Z1385⟩,⟨Z2602,Z6048,Z2602,Z2602⟩,Z3784⟩,⟨⟨Z800,Z5292,Z800,Z800⟩,⟨(R u65 Z1704 65),(R Z5648 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2809 126),Z6356,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4913 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5025,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1008,Z5397,Z1008,Z1008⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5750 u124 124),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u28 Z3091 28),Z7392,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5119 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1206 u23 23),(R Z5480 u127 127),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2401,Z5839,Z2401,Z2401⟩,Z3527⟩,⟨⟨Z615,Z5215,Z615,Z615⟩,⟨(R u28 Z1409 28),(R (R (R Z5590 u36 36) u100 100) u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2635,Z6112,Z2635,Z2635⟩,Z3835⟩,⟨⟨Z882,Z5314,Z882,Z882⟩,⟨(R Z1762 u100 100),(R (R Z5666 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2850 u23 23),Z6448,(R Z2850 u23 23),(R Z2850 u23 23)⟩,Z4941⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5047,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 Z1051 87),(R Z5423 u109 109),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2171,Z5770,Z2171,Z2171⟩,⟨Z3322,Z7732,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z467 76),(R Z5140 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1248 57),(R Z5498 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2463,(R Z5865 u127 127),Z2463,Z2463⟩,Z3596⟩,⟨⟨(R u46 Z659 46),Z5240,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1566,Z5610,Z1566,Z1566⟩,⟨Z2670,Z6208,Z2670,Z2670⟩,Z3885⟩,⟨⟨Z910,Z5341,Z910,Z910⟩,⟨Z1879,(R (R (R Z5682 u36 36) u100 100) u109 109),Z1879,Z1879⟩,⟨Z2910,Z6524,Z2910,Z2910⟩,(R (R Z4967 u36 36) u100 100)⟩⟩,⟨⟨⟨Z267,Z5075,Z267,Z267⟩,⟨Z1103,(R Z5442 u127 127),Z1103,Z1103⟩,⟨Z2237,(R Z5791 u109 109),Z2237,Z2237⟩,⟨Z3378,Z7852,Z3378,Z3378⟩⟩,⟨⟨Z491,(R Z5167 u109 109),Z491,Z491⟩,⟨Z1322,Z5518,Z1322,Z1322⟩,⟨(R u121 Z2538 121),Z5988,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3670⟩,⟨⟨(R u7 Z714 7),(R Z5267 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5628 u109 109),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2717 u100 100) u124 124),Z6276,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,Z4405⟩,⟨⟨(R u87 Z950 87),(R (R Z5358 u36 36) u100 100),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1928,(R (R Z5699 u36 36) u100 100),Z1928,Z1928⟩,⟨(R u121 Z2949 121),Z6636,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5009,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z985 28),Z5383,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1996 7),(R (R Z5731 u109 109) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z6807,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),Z5098,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5466,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2313,(R Z5825 u109 109),Z2313,Z2313⟩,Z3471⟩,⟨⟨(R u76 Z587 76),Z5198,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1390 u92 92),(R Z5570 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2610,Z6068,Z2610,Z2610⟩,Z3805⟩,⟨⟨(R u1 Z814 1),(R Z5297 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u36 36),(R (R Z5652 u124 124) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2816 126),Z6380,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4917⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5032 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1017 u92 92),(R Z5401 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2093 57),Z5758,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3197 126),Z7520,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z415 65),Z5123,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u87 Z1212 87),(R Z5484 u109 109),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2411,Z5844,Z2411,Z2411⟩,Z3545⟩,⟨⟨Z624,(R Z5221 u127 127),Z624,Z624⟩,⟨Z1464,(R (R Z5594 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2652,Z6136,Z2652,Z2652⟩,Z3859⟩,⟨⟨Z895,Z5318,Z895,Z895⟩,⟨(R Z1787 u36 36),(R (R (R Z5670 u36 36) u100 100) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u87 Z2858 87),Z6472,(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z4947⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5057,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1058,(R Z5429 u124 124),Z1058,Z1058⟩,⟨(R Z2188 u110 110),(R Z5777 u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3326,Z7827,Z3326,Z3326⟩⟩,⟨⟨Z473,Z5148,Z473,Z473⟩,⟨(R u121 Z1268 121),Z5503,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2489,(R Z5869 u124 124),Z2489,Z2489⟩,Z3615⟩,⟨⟨Z679,(R Z5245 u124 124),Z679,Z679⟩,⟨(R u87 Z1581 87),Z5614,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2677,Z6224,Z2677,Z2677⟩,Z4173⟩,⟨⟨Z914,Z5345,Z914,Z914⟩,⟨Z1894,(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),Z1894,Z1894⟩,⟨Z2923,Z6576,Z2923,Z2923⟩,Z4972⟩⟩,⟨⟨⟨Z290,Z5079,Z290,Z290⟩,⟨Z1114,(R (R (R Z5446 u36 36) u100 100) u109 109),Z1114,Z1114⟩,⟨Z2241,Z5798,Z2241,Z2241⟩,Z3386⟩,⟨⟨(R Z517 u12 12),(R (R Z5171 u109 109) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5524 u36 36) u100 100) u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u121 Z2547 121),Z6008,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨(R u7 Z722 7),Z5274,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z5632,Z1659,Z1659⟩,⟨(R (R Z2740 u54 54) u61 61),Z6292,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4603⟩,⟨⟨(R Z967 u67 67),(R (R (R Z5362 u36 36) u100 100) u127 127),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1957,(R (R (R Z5704 u36 36) u100 100) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2954 121),Z6656,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4992 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5014,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,(R Z5389 u127 127),Z989,Z989⟩,⟨(R Z2052 u36 36),(R Z5736 u124 124),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3030 57),Z6879,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z339 7),Z5110,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1195,Z5470,Z1195,Z1195⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5829 u109 109),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3501⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5202,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1395 28),(R Z5580 u127 127),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2619,Z6086,Z2619,Z2619⟩,Z3823⟩,⟨⟨(R u65 Z843 65),Z5304,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,(R (R Z5657 u36 36) u100 100),Z1746,Z1746⟩,⟨Z2827,Z6408,Z2827,Z2827⟩,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5036,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1022 u92 92),Z5408,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u121 Z2119 121),(R Z5762 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7601,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5128 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1219,Z5488,Z1219,Z1219⟩,⟨Z2427,(R Z5848 u124 124),Z2427,Z2427⟩,Z3550⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5227 u109 109),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5598,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2661,Z6168,Z2661,Z2661⟩,Z3866⟩,⟨⟨Z902,Z5323,Z902,Z902⟩,⟨Z1805,(R (R Z5674 u36 36) u100 100),Z1805,Z1805⟩,⟨Z2884,Z6488,Z2884,Z2884⟩,Z4955⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5063,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1077,Z5433,Z1077,Z1077⟩,⟨Z2198,Z5783,Z2198,Z2198⟩,⟨Z3352,Z7837,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z479 76),Z5153,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1276 121),(R (R Z5508 u124 124) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5956,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3642⟩,⟨⟨(R Z699 u94 94),(R (R Z5249 u36 36) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1606,Z5618,Z1606,Z1606⟩,⟨Z2693,Z6240,Z2693,Z2693⟩,Z4201⟩,⟨⟨Z926,(R Z5350 u124 124),Z926,Z926⟩,⟨(R (R Z1918 u103 103) u109 109),(R (R Z5690 u36 36) u100 100),(R (R Z1918 u103 103) u109 109),(R (R Z1918 u103 103) u109 109)⟩,⟨(R Z2929 u128 128),Z6592,(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R (R Z4979 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5084,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1126 u94 94),(R (R Z5450 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2248,(R Z5810 u127 127),Z2248,Z2248⟩,Z3413⟩,⟨⟨(R u76 Z523 76),(R Z5177 u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1349 28),(R (R (R Z5531 u36 36) u100 100) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2560,Z6020,Z2560,Z2560⟩,Z3754⟩,⟨⟨Z762,Z5278,Z762,Z762⟩,⟨(R u65 Z1689 65),(R Z5636 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2766,Z6308,Z2766,Z2766⟩,Z4709⟩,⟨⟨Z973,Z5370,Z973,Z973⟩,⟨(R Z1972 u110 110),Z5710,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2958 121),Z6680,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4996 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z5001 u36 36) u100 100) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u28 Z978 28),Z5375,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1984 7),(R Z5715 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z6700,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z5090 u36 36) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5455,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u76 Z2281 76),(R Z5818 u109 109),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3425⟩,⟨⟨(R u76 Z574 76),(R Z5189 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1379,(R Z5551 u109 109),Z1379,Z1379⟩,⟨Z2590,Z6036,Z2590,Z2590⟩,Z3778⟩,⟨⟨(R Z783 u12 12),(R Z5288 u109 109),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1700 65),Z5644,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2803 126),Z6340,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4909 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5019 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,(R Z5394 u109 109),Z1002,Z1002⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5742 u127 127),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z3059 121),Z7168,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z344 7),Z5116,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u23 23),Z5476,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5835 u109 109) u124 124),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3521⟩,⟨⟨Z602,Z5209,Z602,Z602⟩,⟨(R u28 Z1403 28),(R (R Z5587 u36 36) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2631,Z6100,Z2631,Z2631⟩,Z3829⟩,⟨⟨Z864,(R Z5310 u124 124),Z864,Z864⟩,⟨(R Z1759 u100 100),(R (R Z5663 u36 36) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2837,Z6432,Z2837,Z2837⟩,Z4937⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5041 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u23 23),Z5418,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u46 Z2154 46),(R (R Z5767 u109 109) u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3318,Z7723,Z3318,Z3318⟩⟩,⟨⟨Z440,(R (R Z5135 u36 36) u100 100),Z440,Z440⟩,⟨Z1235,(R Z5493 u127 127),Z1235,Z1235⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R Z5859 u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3589⟩,⟨⟨Z653,Z5237,Z653,Z653⟩,⟨Z1554,(R Z5606 u124 124),Z1554,Z1554⟩,⟨Z2666,Z6188,Z2666,Z2666⟩,Z3882⟩,⟨⟨Z907,Z5333,Z907,Z907⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R (R Z5679 u36 36) u100 100) u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6512,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4961⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5071 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5439,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2222,(R (R Z5788 u124 124) u127 127),Z2222,Z2222⟩,⟨Z3372,Z7849,Z3372,Z3372⟩⟩,⟨⟨Z484,(R Z5163 u124 124),Z484,Z484⟩,⟨(R u28 Z1290 28),Z5515,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u57 Z2512 57),Z5976,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5256 u36 36) u100 100) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5624 u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2714 u124 124),Z6264,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z4369⟩,⟨⟨Z945,(R (R (R Z5355 u36 36) u100 100) u109 109),Z945,Z945⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z5696 u36 36) u100 100) u124 124),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨(R u57 Z2945 57),Z6620,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5006,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,(R Z5380 u124 124),Z982,Z982⟩,⟨(R u7 Z1992 7),(R Z5726 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6793,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z311 7),(R Z5094 u109 109),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5462 u124 124),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u46 Z2299 46),(R (R Z5822 u109 109) u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3445⟩,⟨⟨(R u76 Z581 76),Z5193,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1386,(R Z5563 u109 109),Z1386,Z1386⟩,⟨Z2605,Z6052,Z2605,Z2605⟩,Z3786⟩,⟨⟨(R u76 Z803 76),Z5293,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1706,(R Z5649 u127 127),Z1706,Z1706⟩,⟨(R u126 Z2812 126),Z6360,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4914⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5026,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,Z5398,Z1009,Z1009⟩,⟨Z2083,(R Z5753 u109 109),Z2083,Z2083⟩,⟨(R (R Z3092 u58 58) u64 64),Z7397,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z5120,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u23 23),(R Z5481 u109 109),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2402,(R Z5841 u124 124),Z2402,Z2402⟩,Z3528⟩,⟨⟨Z620,Z5217,Z620,Z620⟩,⟨(R u28 Z1412 28),(R (R Z5591 u36 36) u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2645,Z6120,Z2645,Z2645⟩,Z3837⟩,⟨⟨Z891,(R (R Z5315 u36 36) u100 100),Z891,Z891⟩,⟨(R Z1764 u100 100),(R (R Z5667 u36 36) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2851 u23 23),Z6452,(R Z2851 u23 23),(R Z2851 u23 23)⟩,Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5048,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 Z1053 87),Z5425,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R Z2183 u110 110),Z5771,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3323,Z7791,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z469 76),Z5141,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1253 57),Z5499,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u46 Z2465 46),(R Z5866 u124 124),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3608⟩,⟨⟨(R u46 Z661 46),Z5241,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1569,Z5611,Z1569,Z1569⟩,⟨Z2671,Z6212,Z2671,Z2671⟩,Z3886⟩,⟨⟨Z911,Z5342,Z911,Z911⟩,⟨Z1885,(R (R (R Z5683 u36 36) u100 100) u109 109),Z1885,Z1885⟩,⟨Z2911,Z6528,Z2911,Z2911⟩,Z4968⟩⟩,⟨⟨⟨Z268,(R (R Z5076 u36 36) u100 100),Z268,Z268⟩,⟨Z1105,(R (R Z5443 u36 36) u100 100),Z1105,Z1105⟩,⟨Z2238,(R (R Z5794 u109 109) u124 124),Z2238,Z2238⟩,Z3382⟩,⟨⟨Z493,(R Z5168 u109 109),Z493,Z493⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5519 u124 124),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u121 Z2541 121),Z5996,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩,⟨⟨(R u7 Z716 7),(R Z5269 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5629 u109 109),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2718 u100 100) u124 124),Z6280,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩,Z4453⟩,⟨⟨Z952,(R (R Z5359 u36 36) u100 100),Z952,Z952⟩,⟨Z1931,(R (R (R Z5700 u36 36) u100 100) u124 124),Z1931,Z1931⟩,⟨(R u121 Z2950 121),Z6644,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4989 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5010 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,Z5385,Z986,Z986⟩,⟨(R u7 Z1997 7),Z5732,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z6816,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z336 7),Z5099,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u87 Z1177 87),Z5467,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2321 u61 61),(R (R Z5826 u109 109) u124 124),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3472⟩,⟨⟨(R u76 Z590 76),Z5199,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1391 u92 92),(R Z5576 u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2611,Z6076,Z2611,Z2611⟩,Z3806⟩,⟨⟨(R u1 Z817 1),Z5299,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u36 36),(R (R Z5653 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2818 126),Z6392,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4919 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5033 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1018 u92 92),(R Z5402 u127 127),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u57 Z2095 57),(R Z5759 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7559,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5125 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u87 Z1213 87),(R Z5485 u109 109),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z2413,(R Z5845 u124 124),Z2413,Z2413⟩,Z3546⟩,⟨⟨Z625,Z5222,Z625,Z625⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5595 u36 36) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2657,Z6148,Z2657,Z2657⟩,Z3860⟩,⟨⟨Z897,(R Z5319 u109 109),Z897,Z897⟩,⟨(R Z1788 u36 36),(R (R (R Z5671 u36 36) u100 100) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u87 Z2864 87),Z6476,(R u87 Z2864 87),(R u87 Z2864 87)⟩,(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5058,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1067,(R Z5430 u127 127),Z1067,Z1067⟩,⟨Z2189,Z5779,Z2189,Z2189⟩,⟨Z3328,Z7830,Z3328,Z3328⟩⟩,⟨⟨Z476,(R Z5149 u109 109),Z476,Z476⟩,⟨(R u121 Z1270 121),(R Z5504 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2498,(R Z5870 u127 127),Z2498,Z2498⟩,Z3620⟩,⟨⟨Z680,(R Z5246 u127 127),Z680,Z680⟩,⟨(R u87 Z1584 87),(R Z5615 u124 124),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2679,Z6228,Z2679,Z2679⟩,(R Z4185 u127 127)⟩,⟨⟨Z915,Z5346,Z915,Z915⟩,⟨Z1895,(R (R Z5687 u36 36) u100 100),Z1895,Z1895⟩,⟨(R Z2925 u128 128),Z6580,(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4975⟩⟩,⟨⟨⟨Z291,(R Z5080 u109 109),Z291,Z291⟩,⟨Z1115,(R (R Z5447 u36 36) u100 100),Z1115,Z1115⟩,⟨Z2242,Z5799,Z2242,Z2242⟩,Z3388⟩,⟨⟨(R Z518 u12 12),Z5173,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1341,(R (R Z5527 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u121 Z2548 121),Z6012,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3716⟩,⟨⟨(R u7 Z723 7),(R Z5275 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z5633,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6296,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4633 u109 109)⟩,⟨⟨Z970,Z5363,Z970,Z970⟩,⟨Z1963,(R (R (R Z5705 u36 36) u100 100) u124 124),Z1963,Z1963⟩,⟨(R u121 Z2955 121),Z6664,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4993 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5015,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z990 28),(R Z5390 u109 109),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2053 u36 36),(R Z5737 u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3031 57),Z7032,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z340 7),Z5111,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R Z5471 u124 124),Z1197,Z1197⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5831 u109 109) u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3503⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5204,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1396 28),Z5581,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2620,Z6088,Z2620,Z2620⟩,Z3824⟩,⟨⟨(R u65 Z847 65),(R Z5305 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,(R (R Z5658 u36 36) u100 100),Z1755,Z1755⟩,⟨Z2828,Z6416,Z2828,Z2828⟩,Z4930⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5037,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5411 u127 127),Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R Z5763 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7627,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5129 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1221,Z5489,Z1221,Z1221⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R Z5849 u127 127),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,Z3563⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z5230,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R Z1495 u94 94),(R Z5600 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2662,Z6172,Z2662,Z2662⟩,Z3868⟩,⟨⟨Z903,Z5324,Z903,Z903⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R Z5675 u36 36) u100 100),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2885,Z6492,Z2885,Z2885⟩,Z4956⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5065 u109 109),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1079,Z5434,Z1079,Z1079⟩,⟨Z2207,(R Z5784 u124 124),Z2207,Z2207⟩,⟨Z3353,Z7842,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z480 76),(R Z5155 u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1277 121),(R (R Z5509 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2505 u128 128),Z5960,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3644⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5250 u36 36) u100 100) u109 109),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u28 Z1611 28),Z5620,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2696,Z6244,Z2696,Z2696⟩,(R Z4221 u109 109)⟩,⟨⟨(R Z938 u23 23),(R Z5351 u127 127),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z5691 u36 36) u100 100) u124 124),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R Z2930 u128 128),Z6596,(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4980⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5085,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1127 u94 94),(R (R Z5451 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2254,(R Z5812 u124 124),Z2254,Z2254⟩,Z3415⟩,⟨⟨(R u76 Z529 76),(R Z5181 u124 124),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1352,(R Z5534 u109 109),Z1352,Z1352⟩,⟨(R (R Z2581 u54 54) u58 58),Z6022,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3756⟩,⟨⟨Z774,(R Z5284 u127 127),Z774,Z774⟩,⟨(R u65 Z1692 65),Z5639,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2767,Z6316,Z2767,Z2767⟩,Z4904⟩,⟨⟨Z974,(R Z5371 u124 124),Z974,Z974⟩,⟨(R Z1974 u110 110),Z5711,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2959 121),Z6684,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4997 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34363 ok34363)
