import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s15250 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7674512142180183867400) (lf 155653) (lf 155653)) (lf 1396180759362191382) (lf 3178761) (lf 13422362664)) (node (node (lf 1695889) (lf 936859785516154954) (lf 1695889) (lf 1695889)) (lf 44535120453641) (lf 3375461) (lf 1035922480349102124)) (node (lf 828750302635262088) (lf 14295793812) (lf 9329115200) (lf 119854821228602)) (node (lf 126455515504774) (lf 15638233288) (lf 774704905331245084) (lf 1053954471044661324))) (node (node (node (lf 11074117765) (lf 855785094202769428) (lf 11074117765) (lf 11074117765)) (lf 1441187619047702560) (lf 3326229) (lf 125351842578472)) (node (lf 3288604689) (lf 120410416455883) (lf 3441009) (lf 13422362678)) (node (lf 85837127663781805736280084) (lf 8120868937) (lf 7379400274593406222360) (lf 112157702848576)) (node (lf 26941055131685) (lf 7315693645) (lf 85769960505372) (lf 116556286525524))) (node (node (node (lf 79791760533807327459983364) (lf 936849888300892192) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 125907571876035) (lf 3195179) (lf 1035922479140782124)) (node (lf 83418980732527781374738436) (lf 114362968260804) (lf 3219847) (lf 15704342582)) (node (lf 12819112095) (lf 6241820701) (lf 83570937298968) (lf 125351842578496)) (node (lf 1433647) (lf 1007715) (lf 954848890963263516) (lf 119854821408858))) (node (node (node (lf 42334217805837) (lf 855785096081817648) (lf 42334217805837) (lf 42334217805837)) (lf 8412670172895966150788) (lf 3375425) (lf 8633995055385167888428)) (node (lf 18143619768341) (lf 114912791199944) (lf 85771236081692) (lf 8053588026)) (node (lf 88521290481808) (lf 15369535652) (lf 83570937692184) (lf 117661435084876)) (node (lf 62126769446959) (lf 893021) (lf 918828887084204072) (lf 126451891175526)))) (node (node (node (node (lf 1597573) (lf 936849886690279432) (lf 1597573) (lf 1597573)) (lf 11585104751533025091610) (lf 3195149) (lf 112158239719464)) (node (node (lf 1433735) (lf 1044949475913236548) (lf 1433735) (lf 1433735)) (lf 5436416009) (lf 3539301) (lf 4295442486)) (node (lf 85231410240267290920763402) (lf 6376054807) (lf 14228185172) (lf 917562)) (node (lf 26940786647049) (lf 131407411765419) (lf 981870486713974812) (lf 963886876543598676))) (node (node (node (lf 13221798021) (lf 6494001593950499291158) (lf 13221798021) (lf 13221798021)) (lf 5033746499) (lf 3277079) (lf 8053981224)) (node (lf 10805715085) (lf 120410416439491) (lf 3359091) (lf 112157702848566)) (node (lf 87971467575444) (lf 1794139) (lf 85772107743256) (lf 116555749425216)) (node (lf 33538124898341) (lf 62129856929895) (lf 981870486714056732) (lf 128657222615126))) (node (node (node (lf 7379382255801213173892) (lf 1044931881579446308) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 117111747322053) (lf 3391789) (lf 918828887084367916)) (node (lf 117108525703317) (lf 5436465223) (lf 3441021) (lf 125351842578486)) (node (lf 12819095703) (lf 122610245099679) (lf 8043699234030272217112) (lf 128650914381888)) (node (lf 4228243499) (lf 958549) (lf 981870488190664732) (lf 15301804132))) (node (node (node (lf 112710479093893) (lf 1071957878195994672) (lf 112710479093893) (lf 112710479093893)) (lf 127007083520195) (lf 3547567) (lf 954857687056285740)) (node (lf 2214797335) (lf 5839167571) (lf 116557561364534) (lf 1026932871938015290)) (node (lf 55528088969251) (lf 13208400238163494748198) (lf 981870486713860124) (lf 125358016593996)) (node (lf 62126769446953) (lf 1958111) (lf 94566053412904) (lf 792724801734443046)))) (node (node (node (node (lf 1409359877) (lf 7010483400919983849484) (lf 1409359877) (lf 1409359877)) (lf 4094124061) (lf 3162383) (lf 14362001448)) (node (lf 1695919) (lf 128106595131529) (lf 3457383) (lf 126450682773558)) (node (lf 119857237680266) (lf 14430027926) (lf 15436144742) (lf 126451891093562)) (node (lf 58827831877675) (lf 130857655943338) (lf 85766202408988) (lf 126458065109076))) (node (node (node (lf 319495) (lf 1071957876451164182) (lf 319495) (lf 319495)) (lf 111063963566275) (lf 3293467) (lf 954857684640120876)) (node (lf 11879456905) (lf 8043708269824413548682) (lf 3252619) (lf 14362001462)) (node (lf 2214846491) (lf 14899962058) (lf 94568200896536) (lf 14630469696)) (node (lf 97318390292645) (lf 16040943847) (lf 1053928081825726492) (lf 117655798153302))) (node (node (node (lf 221195) (lf 1044931881713664038) (lf 221195) (lf 221195)) (lf 117111478853765) (lf 3408183) (lf 1035922479140831276)) (node (lf 14295408773) (lf 7449731143) (lf 3383707) (lf 128650914381878)) (node (lf 35736342732817) (lf 7181492323) (lf 954846691940007960) (lf 117661166649416)) (node (lf 12819243183) (lf 7986798679) (lf 10469900316) (lf 15704457322))) (node (node (node (lf 7527046280383705464964) (lf 891817192172601406) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 7896134315035445444742) (lf 3260743) (lf 125355869110316)) (node (lf 101715094462613) (lf 51132995625029) (lf 1138742) (lf 14227767354)) (node (lf 125905692565637) (lf 130857454854342) (lf 774704902110019612) (lf 13691191372)) (node (lf 11879678096) (lf 3162371) (lf 119852807700520) (lf 882802292242808880)))) (node (node (node (node (lf 10000343173) (lf 7010456383720266088468) (lf 10000343173) (lf 10000343173)) (lf 35738356244535) (lf 3178773) (lf 15301640232)) (node (lf 2214731789) (lf 1044949476249747592) (lf 3441003) (lf 125351036977206)) (node (lf 18143888236557) (lf 8120885333) (lf 1106040) (lf 109959216431168)) (node (lf 95669055742090) (lf 7315742765) (lf 981870486714007580) (lf 1026937270790029396))) (node (node (node (lf 1368199) (lf 936849887898239002) (lf 1368199) (lf 1368199)) (lf 55531042086981) (lf 3211553) (lf 94562295431212)) (node (lf 1812111379) (lf 8634058124478159274122) (lf 3449251) (lf 119854284357686)) (node (lf 4228112411) (lf 6241869909) (lf 10201022488) (lf 15435874368)) (node (lf 96768634470564) (lf 62129856716849) (lf 112160655638556) (lf 1026940569861783642))) (node (node (node (lf 1269899) (lf 127555698212902) (lf 1269899) (lf 1269899)) (lf 125907840311429) (lf 3440955) (lf 8043699245025388494892)) (node (lf 84023517438318590189256710) (lf 13893198023) (lf 954848892238331932) (lf 119852807749690)) (node (lf 88521223381137) (lf 128108474179749) (lf 128653061865496) (lf 13422690376)) (node (lf 16040452267) (lf 1007723) (lf 1035913684256079900) (lf 1053967664647323748))) (node (node (node (lf 1187979) (lf 1071964475802632260) (lf 1187979) (lf 1187979)) (lf 8486466157489704943750) (lf 3440987) (lf 8634103141776224976940)) (node (lf 101715631349897) (lf 1745092) (lf 116557561364544) (lf 14630469690)) (node (lf 56628540153895) (lf 128108608659657) (lf 94568469331996) (lf 1026932873280389196)) (node (lf 12349374612) (lf 3449251) (lf 116553870213160) (lf 15570763893))))) (node (node (node (node (node (lf 286725) (lf 1044925282630533128) (lf 286725) (lf 286725)) (lf 1515672) (lf 3211529) (lf 13690830888)) (node (node (lf 1302667) (lf 127557308973136) (lf 1302667) (lf 1302667)) (lf 4899528713) (lf 3391845) (lf 1053936878321745964)) (node (lf 1269787) (lf 1761367) (lf 13422878792) (lf 15301640250)) (node (lf 26940786663461) (lf 59930565173291) (lf 774704905868115996) (lf 112158240014412))) (node (node (node (lf 13221601413) (lf 936849887495585812) (lf 13221601413) (lf 13221601413)) (lf 1441187618913386528) (lf 3162391) (lf 125352379449384)) (node (lf 5436088337) (lf 120410282221763) (lf 3457393) (lf 981896874993221686)) (node (lf 85837127663781805736230924) (lf 5704851481) (lf 7526974227183351070744) (lf 112158239719488)) (node (lf 33538393350187) (lf 7315693613) (lf 900805692213428252) (lf 981902374564741206))) (node (node (node (lf 110511187370117) (lf 127555698163744) (lf 110511187370117) (lf 110511187370117)) (lf 117111747289283) (lf 3244331) (lf 1053936877918699564)) (node (lf 10182981044251920580612) (lf 114362968260748) (lf 3375485) (lf 917558)) (node (lf 10671579287) (lf 6241755165) (lf 7527172385566955733016) (lf 125352379449408)) (node (lf 3288719403) (lf 13651140118578578866258) (lf 117658213859356) (lf 126459138850916))) (node (node (node (lf 80999653353768227677749252) (lf 891813893100847152) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 8412670172896167501956) (lf 3408193) (lf 918828889500385324)) (node (lf 13745439023113) (lf 114912791199888) (lf 1105960) (lf 13422362682)) (node (lf 88521156264080) (lf 65428391780423) (lf 774704900767809564) (lf 963882478497087564)) (node (lf 35737416605737) (lf 892989) (lf 11543085096) (lf 128650914431082)))) (node (node (node (node (lf 1597575) (lf 127555697967112) (lf 1597575) (lf 1597575)) (lf 11585104750433446215706) (lf 3244301) (lf 981901273039798312)) (node (node (lf 1695879) (lf 1044949476047454278) (lf 1695879) (lf 1695879)) (lf 128106595147973) (lf 3359079) (lf 116553870164022)) (node (lf 85232590831888008332066826) (lf 5839052823) (lf 14362402902) (lf 983098)) (node (lf 1333091880732508196) (lf 15973834954) (lf 10469425180) (lf 119860995244116))) (node (node (node (lf 7231862348606289805445) (lf 828759098526138390) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 13356277955) (lf 3162395) (lf 94561892745260)) (node (lf 11879456909) (lf 129206509461699) (lf 3391859) (lf 112158239719478)) (node (lf 87971467575436) (lf 104576584825608357357961242) (lf 10200875032) (lf 116556286296128)) (node (lf 33538393350181) (lf 62129856929871) (lf 10469507100) (lf 14362214486))) (node (node (node (lf 900799099506311300) (lf 127555698196516) (lf 900799099506311300) (lf 900799099506311300)) (lf 125907840344261) (lf 3440941) (lf 954857684640202796)) (node (lf 14295441557) (lf 7449747535) (lf 3473789) (lf 125352379449398)) (node (lf 14966579351) (lf 1004422578034032798) (lf 112160387203096) (lf 8053981248)) (node (lf 7449600047) (lf 8121147495) (lf 125354795368476) (lf 15435956326))) (node (node (node (lf 112711552966797) (lf 1044943977012838448) (lf 112711552966797) (lf 112711552966797)) (lf 127007486189767) (lf 3342661) (lf 117659287601196)) (node (lf 18143619751945) (lf 6107603027) (lf 119856096297014) (lf 112157702848570)) (node (lf 55528357437477) (lf 131407277777095) (lf 10469310492) (lf 126457528238156)) (node (lf 97318457409680) (lf 1958079) (lf 442408) (lf 792724802137096230)))) (node (node (node (node (lf 1409392645) (lf 6494001588452941152268) (lf 1409392645) (lf 1409392645)) (lf 4362575917) (lf 3211535) (lf 117655797940264)) (node (lf 7600842271574581133446) (lf 128107132035209) (lf 3539303) (lf 8053538870)) (node (lf 119857371897994) (lf 122060220711062) (lf 15704580202) (lf 128650914381882)) (node (lf 90067113590792198824411146) (lf 7584194667) (lf 900805692213379100) (lf 128657088397396))) (node (node (node (lf 581639) (lf 7010483408616565243930) (lf 581639) (lf 581639)) (lf 1613893) (lf 3490077) (lf 11543167020)) (node (lf 11879587985) (lf 8634004080183119200394) (lf 3375481) (lf 1035945568885194806)) (node (lf 2214846487) (lf 14899962010) (lf 774702706844860440) (lf 119854284357696)) (node (lf 95119232770189) (lf 16040943823) (lf 85769423683612) (lf 126458467762266))) (node (node (node (lf 352267) (lf 8781442903887011250214) (lf 352267) (lf 352267)) (lf 125907571875973) (lf 3522871) (lf 1053936877918748716)) (node (lf 1237015) (lf 14027448523) (lf 963853892201398296) (lf 8053981238)) (node (lf 87045020344130017658339344) (lf 13134604257418382426180) (lf 117657945423896) (lf 119860189937736)) (node (lf 16040468655) (lf 7986798647) (lf 10469965852) (lf 983152))) (node (node (node (lf 7527046286980775231620) (lf 936853188446388286) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 8486430125394151096454) (lf 3342673) (lf 128654404042796)) (node (lf 88520954929289) (lf 46734814781461) (lf 9329115190) (lf 116556286296122)) (node (lf 15369281669) (lf 130857454854310) (lf 7527046286976412385308) (lf 8486529206778466173004)) (node (lf 1515685) (lf 3195139) (lf 475176) (lf 936845487368699952)))) (node (node (node (node (lf 11074084997) (lf 7010483405318030360596) (lf 11074084997) (lf 11074084997)) (lf 12819218590) (lf 3195157) (lf 15435874344)) (node (lf 3288473613) (lf 1044949476249731208) (lf 3457387) (lf 126450682822710)) (node (lf 51129505521691) (lf 5839167513) (lf 983051) (lf 981896874993221696)) (node (lf 128654404575370) (lf 7584194661) (lf 10469457948) (lf 1026937271326900308))) (node (node (node (lf 1630343) (lf 1071957876719599642) (lf 1630343) (lf 1630343)) (lf 97926090784102505085681668) (lf 3244321) (lf 918828887084318764)) (node (lf 1812127763) (lf 1679437) (lf 3473785) (lf 119854821228598)) (node (lf 4228112407) (lf 6241869901) (lf 83570937249816) (lf 15704342592)) (node (lf 96768634470540) (lf 1657386792662171696) (lf 918820093407363100) (lf 1035947768579670106))) (node (node (node (lf 1400971) (lf 828759099868315690) (lf 1400971) (lf 1400971)) (lf 125908377182341) (lf 3506491) (lf 112161729380396)) (node (lf 86871620378758) (lf 14966972619) (lf 981870490002604060) (lf 524346)) (node (lf 725166411895472272) (lf 15571132612) (lf 10201530392) (lf 13422755912)) (node (lf 12819226791) (lf 1007707) (lf 1053928082765594652) (lf 1053967665184194660))) (node (node (node (lf 1187975) (lf 936857586492899398) (lf 1187975) (lf 1187975)) (lf 1646665) (lf 3490139) (lf 1026915280557473836)) (node (lf 720660063086346376) (lf 1745044) (lf 119856096297024) (lf 1026940568519524410)) (node (lf 88859811084653856798556166) (lf 15638249700) (lf 8412490002516081475612) (lf 1035940071998275660)) (node (lf 34638307581975) (lf 3482023) (lf 119852807749672) (lf 15570763899))))) (node (node (node (node (node (lf 286739) (lf 1044926382142177288) (lf 286739) (lf 286739)) (lf 34638576050203) (lf 3227913) (lf 1026932871938015272)) (node (node (lf 1433739) (lf 1071971072872398928) (lf 1433739) (lf 1433739)) (lf 5436416069) (lf 3424613) (lf 1053936878858616876)) (node (lf 32437539397651) (lf 5839151127) (lf 13691314252) (lf 15435874362)) (node (lf 22542605918217) (lf 109412288176133265261609002) (lf 85765799723036) (lf 117661971955796))) (node (node (node (lf 11074183301) (lf 1071957876316946452) (lf 11074183301) (lf 11074183301)) (lf 1597507) (lf 3211543) (lf 126451891093544)) (node (lf 5436219409) (lf 129206375243971) (lf 3482023) (lf 13690830902)) (node (lf 88521223397517) (lf 8120868889) (lf 7895909108658213191704) (lf 14227767360)) (node (lf 26941055131661) (lf 7315497005) (lf 918820090991345692) (lf 125358687682646))) (node (node (node (lf 110511187435657) (lf 1071957877122252832) (lf 110511187435657) (lf 110511187435657)) (lf 125907840311491) (lf 3309867) (lf 94565516656684)) (node (lf 10182981046451145187332) (lf 112713499443340) (lf 3391869) (lf 983094)) (node (lf 12819095707) (lf 122610245099727) (lf 109961363914776) (lf 126451354222656)) (node (lf 4228259887) (lf 991349) (lf 963856090218020892) (lf 128658162139236))) (node (node (node (lf 81000833945388945089052676) (lf 936849889374634032) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 98530627489893313900199942) (lf 3440961) (lf 918828890037256236)) (node (lf 1677910037) (lf 114912791167120) (lf 11543830572) (lf 981896874993221690)) (node (lf 2886000675) (lf 61029808136231) (lf 85765799608348) (lf 119860458373196)) (node (lf 62125695672361) (lf 761917) (lf 1053936877918584872) (lf 720652914045222924)))) (node (node (node (node (lf 106661890015364) (lf 7010429357724455305228) (lf 106661890015364) (lf 106661890015364)) (lf 4362575931) (lf 3260685) (lf 14227767336)) (node (lf 1433759) (lf 110514274869385) (lf 3408231) (lf 119852807700534)) (node (lf 120407194837147) (lf 14899929286) (lf 119856096542810) (lf 125351842578490)) (node (lf 1333088032240467976) (lf 15973834922) (lf 85769423601692) (lf 981901275053113428))) (node (node (node (lf 73735) (lf 936849887629803542) (lf 73735) (lf 73735)) (lf 13624713411) (lf 3244315) (lf 94562295398444)) (node (lf 14026940557) (lf 129207314800843) (lf 3424627) (lf 14227767350)) (node (lf 86321998758028) (lf 104576584816600607743361050) (lf 774702703086764056) (lf 14362001472)) (node (lf 90673421238059478307651620) (lf 62129856929839) (lf 1026906483658850332) (lf 14362280022))) (node (node (node (lf 900803497552822404) (lf 7453250308979743342630) (lf 900803497552822404) (lf 900803497552822404)) (lf 112713432342661) (lf 3522861) (lf 11543248940)) (node (lf 10537312389) (lf 5302214727) (lf 3506557) (lf 126451354222646)) (node (lf 1318945) (lf 6913040483) (lf 918817894920978456) (lf 112163608428616)) (node (lf 11879702699) (lf 8121147479) (lf 126454307012636) (lf 15436021862))) (node (node (node (lf 6346382602072256233604) (lf 1071984266475061296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 127008023060679) (lf 3162439) (lf 119858310889516)) (node (lf 88520954929301) (lf 6107619411) (lf 442375) (lf 112158239719482)) (node (lf 11611185285) (lf 131407277777063) (lf 85769960357916) (lf 128656551526476)) (node (lf 11879694508) (lf 1827007) (lf 126450682740776) (lf 127554489901094)))) (node (node (node (node (lf 4630683653) (lf 855785093665898508) (lf 4630683653) (lf 4630683653)) (lf 4362575901) (lf 3244303) (lf 14630469672)) (node (lf 1187857) (lf 1044949476249747652) (lf 3359083) (lf 112155286831158)) (node (lf 1286173) (lf 122060220711062) (lf 1106032) (lf 8053981242)) (node (lf 90068884478223274941366282) (lf 7315742821) (lf 918820090991296540) (lf 14227996756))) (node (node (node (lf 1122439) (lf 828759098794573850) (lf 1122439) (lf 1122439)) (lf 42336097181763) (lf 3522845) (lf 94565516623916)) (node (lf 14027202705) (lf 8634058124478226456714) (lf 3408249) (lf 117655797940278)) (node (lf 4228128799) (lf 14698496154) (lf 10200989720) (lf 119854821228608)) (node (lf 97318390243469) (lf 16040943791) (lf 85769960554524) (lf 128657491050586))) (node (node (node (lf 614411) (lf 909828290939273254) (lf 614411) (lf 614411)) (lf 125908377247941) (lf 3359035) (lf 94565516705836)) (node (lf 47832447000599) (lf 14027448519) (lf 10201653272) (lf 109955995140154)) (node (lf 10625473221738958618640) (lf 13134604257418382426148) (lf 125354526933016) (lf 125357748158536)) (node (lf 11745452199) (lf 7986667575) (lf 1026906485001322524) (lf 1035953266137808996))) (node (node (node (lf 253969) (lf 1071961177267748926) (lf 253969) (lf 253969)) (lf 8486466154191170060422) (lf 3359067) (lf 11543642156)) (node (lf 101715631349911) (lf 6241820741) (lf 116557561364538) (lf 14362001466)) (node (lf 125355869642884) (lf 127558852591782) (lf 7822194192156302082076) (lf 8634103159368411021388)) (node (lf 1515669) (lf 3227907) (lf 128649974464552) (lf 127555160940592)))) (node (node (node (node (lf 13221568645) (lf 828759098391920660) (lf 13221568645) (lf 13221568645)) (lf 35738356162593) (lf 3227925) (lf 917544)) (node (lf 2214731785) (lf 1663051) (lf 3285391) (lf 7516717110)) (node (lf 15944730714125) (lf 8120885321) (lf 6346382606463792283672) (lf 13690830912)) (node (lf 128654538793098) (lf 7584194637) (lf 1053928081825677340) (lf 1035944470581657684))) (node (node (node (lf 1122313) (lf 828759099197227040) (lf 1122313) (lf 1122313)) (lf 112713432342723) (lf 3227943) (lf 981879282807029804)) (node (lf 1220629) (lf 114912724082829) (lf 3539321) (lf 15301640246)) (node (lf 10805829787) (lf 6241869853) (lf 918817891968090136) (lf 917568)) (node (lf 95119165653132) (lf 1657386792527724592) (lf 918820093944234012) (lf 1035947769116541018))) (node (node (node (lf 1663115) (lf 936849888971980842) (lf 1663115) (lf 1663115)) (lf 8412670172896167502018) (lf 3522875) (lf 8412634126500250615852)) (node (lf 117658348609670) (lf 62127843418185) (lf 10470121500) (lf 126450682822714)) (node (lf 88521290514584) (lf 15571132580) (lf 1035911485232824344) (lf 116561923440716)) (node (lf 16040452263) (lf 1007675) (lf 85769960947740) (lf 125352379547748))) (node (node (node (lf 1302673) (lf 127556637884486) (lf 1302673) (lf 1302673)) (lf 4899528773) (lf 3318163) (lf 1026915281094344748)) (node (lf 828750302635278484) (lf 14295793812) (lf 1105984) (lf 1035947767908483130)) (node (lf 11678310534) (lf 128108541542600) (lf 8486276978811053899804) (lf 1035940072535146572)) (node (lf 1396180759832092710) (lf 3547567) (lf 524328) (lf 936859781019861066))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1044931879700398088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11585104751533025091626) (lf 3260681) (lf 112157702848552)) (node (node (lf 1695883) (lf 1044943978355015748) (lf 1695883) (lf 1695883)) (lf 4899512329) (lf 3457381) (lf 94566053969964)) (node (lf 50031738724379) (lf 6376054855) (lf 13691347020) (lf 15704342586)) (node (lf 26940786663433) (lf 109412288167125515646877738) (lf 918820090991263772) (lf 963886876006727764))) (node (node (node (lf 13221666949) (lf 7674737328758622568468) (lf 13221666949) (lf 13221666949)) (lf 4765294659) (lf 3227927) (lf 128650914381864)) (node (lf 9731940489) (lf 129207314784459) (lf 3539313) (lf 1026932871938015286)) (node (lf 720662262378037388) (lf 8120770585) (lf 8043483061248158040088) (lf 1026937269984591936)) (node (lf 59926672416811) (lf 1957999) (lf 954848888547180572) (lf 126458199326806))) (node (node (node (lf 684626317392527492) (lf 1044926384021225508) (lf 684626317392527492) (lf 684626317392527492)) (lf 125908377182403) (lf 3375405) (lf 94566053527596)) (node (lf 10537345173) (lf 114362968211596) (lf 3416479) (lf 1035953265466703926)) (node (lf 14966579355) (lf 14967070935) (lf 7896125281440327368728) (lf 126451891093568)) (node (lf 3154468903) (lf 958565) (lf 119857237147676) (lf 15301738596))) (node (node (node (lf 95118293049477) (lf 127555698294832) (lf 95118293049477) (lf 95118293049477)) (lf 118210990497987) (lf 3522881) (lf 116559775957036)) (node (lf 18143619768329) (lf 114912656949392) (lf 94566053412871) (lf 13690830906)) (node (lf 1351717) (lf 13208400242012121219110) (lf 954848888546983964) (lf 981896876469731404)) (node (lf 62126769446957) (lf 14020074998952721350716) (lf 94565516541992) (lf 720652914447876108)))) (node (node (node (node (lf 872488965) (lf 7010456379322219577356) (lf 872488965) (lf 872488965)) (lf 4094124077) (lf 3293453) (lf 116556286296104)) (node (lf 1695903) (lf 128106595147913) (lf 3424615) (lf 475190)) (node (lf 86871888846986) (lf 14899929238) (lf 15301927012) (lf 125352379449402)) (node (lf 1400875) (lf 15772237994) (lf 85769960472604) (lf 125358553464916))) (node (node (node (lf 188423) (lf 127555698081814) (lf 188423) (lf 188423)) (lf 13624729795) (lf 3277083) (lf 918828887084285996)) (node (lf 10805715081) (lf 129207314768067) (lf 3539315) (lf 116556286296118)) (node (lf 87971467526284) (lf 122610245001371) (lf 7527046284777389129752) (lf 117655797940288)) (node (lf 90673421238059478307651596) (lf 62129856897071) (lf 1035913683047809052) (lf 1035945570093285462))) (node (node (node (lf 106507) (lf 7305703377987562766374) (lf 106507) (lf 106507)) (lf 125908377215173) (lf 3359031) (lf 1026915279751872556)) (node (lf 14295474325) (lf 7449731147) (lf 3539325) (lf 126451891093558)) (node (lf 35736342732825) (lf 7181475939) (lf 116558433779736) (lf 116561655005256)) (node (lf 11879702695) (lf 8121147447) (lf 128653330300956) (lf 15704391786))) (node (node (node (lf 7526974222789667537028) (lf 882809992917844030) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 127008023044291) (lf 3227975) (lf 981879284820557868)) (node (lf 84122774184073) (lf 1744981) (lf 1105974) (lf 981901273039798330)) (node (lf 15369347237) (lf 128108608413863) (lf 774704901707366428) (lf 13691125836)) (node (lf 11879694480) (lf 15973728446) (lf 8053506088) (lf 101166881873968)))) (node (node (node (node (lf 9463472261) (lf 936849886958714892) (lf 9463472261) (lf 9463472261)) (lf 4094009373) (lf 3326223) (lf 119854821228584)) (node (lf 1140957193) (lf 1044945627757707400) (lf 3391851) (lf 524342)) (node (lf 18143888236565) (lf 5839167561) (lf 983047) (lf 13422362688)) (node (lf 129204361732267) (lf 7315742797) (lf 954848888547131420) (lf 14228062292))) (node (node (node (lf 1237127) (lf 855785094605422618) (lf 1237127) (lf 1237127)) (lf 55530505183301) (lf 3178785) (lf 94566053494828)) (node (lf 1543675923) (lf 8634058123378647646346) (lf 3424633) (lf 14630469686)) (node (lf 2080595991) (lf 122060489179290) (lf 83570937217048) (lf 15301640256)) (node (lf 792728653582860428) (lf 16040911023) (lf 109961632350236) (lf 14630715482))) (node (node (node (lf 1155211) (lf 936849888703545382) (lf 1155211) (lf 1155211)) (lf 117111747289221) (lf 3391803) (lf 94566053576748)) (node (lf 84022336846697872777953286) (lf 14966989007) (lf 85771235622940) (lf 116553870213178)) (node (lf 88521357631641) (lf 13134604257418382180388) (lf 126454038577176) (lf 128656283091016)) (node (lf 12819226795) (lf 206716307161204) (lf 1035913683719208988) (lf 1035953266674679908))) (node (node (node (lf 81605370723245044590002182) (lf 936856486981271620) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 8486466157489772093574) (lf 3391835) (lf 11543707692)) (node (lf 101715094462601) (lf 5704818709) (lf 1138746) (lf 117655797940282)) (node (lf 1368103) (lf 130857387475110) (lf 8043555121041219354652) (lf 1026932872743518284)) (node (lf 1351829) (lf 3260675) (lf 8053538856) (lf 127555160989744)))) (node (node (node (node (lf 10000375941) (lf 1044931880505704468) (lf 10000375941) (lf 10000375941)) (lf 1441187619047702576) (lf 3277077) (lf 983080)) (node (lf 3288473609) (lf 58829979623499) (lf 3408241) (lf 8053588022)) (node (lf 18143888187405) (lf 8120885273) (lf 702645109048705048) (lf 1026932871938015296)) (node (lf 1417261) (lf 7584194605) (lf 85769423634460) (lf 1053958869091172436))) (node (node (node (lf 79790579942186610048679940) (lf 855785095008075808) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 117111478853827) (lf 3457321) (lf 11543199788)) (node (lf 10182728842672787832836) (lf 112713566560397) (lf 3187075) (lf 15435874358)) (node (lf 10805829783) (lf 6241820749) (lf 10201071640) (lf 983104)) (node (lf 96768634421388) (lf 974947) (lf 116558702215196) (lf 1053962167626055770))) (node (node (node (lf 1155085) (lf 1071957877793341482) (lf 1155085) (lf 1155085)) (lf 7822338331541218279556) (lf 3350935) (lf 8486421102795223040044)) (node (lf 1253401) (lf 12396576851988690042896) (lf 1053928084040663068) (lf 7516717114)) (node (lf 88521290514576) (lf 127558718357668) (lf 1053925883742339096) (lf 954875279242330188)) (node (lf 1450033) (lf 1007725) (lf 94561892663336) (lf 1053968764695822438))) (node (node (node (lf 1433745) (lf 1071965575314260038) (lf 1433745) (lf 1433745)) (lf 5436416071) (lf 3514795) (lf 1035922479812231212)) (node (lf 828746454143238280) (lf 14295793812) (lf 1138752) (lf 119854284357690)) (node (lf 15436406918) (lf 15638249672) (lf 8633850931400998748188) (lf 1053954470507790412)) (node (lf 1396180759832092694) (lf 3383707) (lf 8053588008) (lf 7305577260705321746440))))))
set_option maxRecDepth 524288 in
private def p15250 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb9416140ed81da020c06d80f111c613c426e881509fd0cde02e8059066d239610688e491cf13fc10c84f091cb0f3c10c847a91c7015c02c88e301da04b2471c08301b6015c02c80c7024d238602b8059025920fe241846907820d52406c819023e203a08cc1170232203219bc347066d205602b88e311c2205408c883e91c7016441b88e1843213da103c3990322130c461820680ef02ec03b48df828a043a0e8c1cd036206620a0c14103a112fe05784be91bb0e6c1714895912a0f5a464c21304410c4e01b83128837084c0f3889c862700ec189440f834a018c20788c883a3074410d40c1850e0bdc020841b018101de017807688fb04dc084847d01b1236e048818091b3050c06e48d785b2235a0f8c14503ae086a0f6c1f100fe07b236bc06b025d165e2cb82150dad0b8e1a68354815b02b417148d7845e09ca131c47f0931097612e800904c5231625783fb0779097e116825e80ab0e5402a48b384aa0bfa449c24f060113261538330886710cc264458186721602232c465044106be0f381ae911b130c461820a80ab0154029834f07091606175832c859f0154167841089bf047c03144d1802e01ba1a2c345066110260a1810e82a7018c20481548277087409a815281af04ec0fd80d6899f023445940b5816a07ba0a5c14b01b513361c784de8997110c21388ca898f081409c8108887307444624227844e00ca204c4090871131605f8423083110de20884368983107c00344bf803622d216ac2d504f112e61a688968963018c205841d017d12961f384670441101614788ba8327014c0c943878172101201fc02d007d01060168040870b0f641c3426587b20e12084c051021106560298194821701440854063809e018a019c03304c9036601780d881af00bc06b4065809e01921ebc3c507ad081e1ee8206865b0f6c196420b87ba082a104c3dd0411126e4498580891f084c4464357878e0d5a1a9c3c706a50d561e3835488eb12e423a44858972123a23fc4b9090911a626384c48893131c22443f589620fd220ec4b10839104625f841087e312fc1f8446788d2119a22ec46908b91136234844c886b11a421a443388fe10ca24ac4a5093512462528490890f129424343f789a20fda245c4d1092911ce268848a88bf117c239446b88be11aa1f9c4c107e50f9e26783e6899313341f344c5898a0f9a261c4c307cd12be26583e6895313241f343c3895e0f0a1fbc4a90785001e1fb800687eb0fd400343f387e6001a1f8c3f1000d054e04e802d02a522de05d802f116d235605380171169011e01a804685c3016c17042b180ba0ac2039c05700e501c602b80708567017415942b780ba0ada0bfc03902fd060601c8180833b016c0ce419980b606620cdc05b033509ce01d827281b700dc06d40dd806e0372024c035009101be02b806e80db015c036404b806a012a087c059021d044602c811084eb00ec13a4277807609da138c22f04e1228600d88a091a700dc09f80f501b5054e0a9803e81db04fc01b80ed01b5230604f88c091a302a40b040f3806e04fc07980da919704e401881fb119509e601d8278913f006c44f442b897e10aa467c26d062122ee01a801b0095058e00d8162893b0ba444c441f893a107a15ac05d056901de03b88bb01b1105e20b8076919b09141b04411882201da255c4c709560f0a23ec4270859111623e8444880b0044016809d022e010420d80be82a710140a948cb8176035a0c9c205032505f601c817c9193014c0c948c7887e12ea22bc4c708ad103e222847d081d231605581b503d522fe02b80ab036a22fa232c44108c912de1eb83e7096a131c262443f894a10fa0bec1cf02f911de263847688c307a410f445588aa13442304441897212da1ffc21f07fe115220dc41b0982100a023c0af01e6011a0adc0af02b5104e0ca80770826110221ec4b10879101621d84b10809230601881871181230e26884549183004401f44098982102244cc3c307ce226425448ad878622b424048bf804201b20bdc03102f5105620a807688df12c4237417b82ca05ea45ec05d05a6024a213c4b1084d22ee21384b10829108e25f8422917300e40be442f893a10ba45bc13701ad22d601a804688db12fc23644138982104a21bc43702a922ce03e81ea9163054c05f8439115f130420d48ad89a212a224bc4c7092d22ae01c81db02f9013601a804c89470eec1fdc3fb0945044e02c811288a7092417c43fd87fa114a230c4610441048608381209153056409743f9896e0fe4232821e87ff0ffc23048a7804205d2256c0cf05f511ee11081ff08f31184227c4d1089d032606482fa81ab03540ff4475895a0f0a22dc47b08fe116a195c4d108e90b9e19583c308f212e425642e183ae0662040c2e101020b9a44fc0350162011a238c22f113d0ae602e82d9045e0ae2214c471093a10a2452c08701160032451c3e7090a12e4264427180760b641384163815e00d407c804682bb058c03e815c85af0b5c17248a1806a02c4025489f80ba0b64158489d87ce087c26284c708c5226e0b9800c913313442614897878a0f5c1aa8895896a120e26384828f571e5418c87aa8b3f225410682150b3d22562d982110dbd224e10a82170ca916062d982130b0122461ee8219041a081a447c72d063a1c5a446c1e7073e06b216ec2dd0ee1) (q (ReplayFast.packedGroup 6 0xc8e191879692d70e5c38e4969819e07e24b3c10d02ae04a24b2c80b10ce061c42c4963825e04b40ab8112858701ac1614961818e07e24afc73f0e4a0c8438b495d8e02224435d490582b224124adc7050a1a17ca3f9c7f31189248e0e981ee82970c440a5830c85ab0d3c16a4385831e0a741c2492184661422485c8ad11b912761ea849c90230bac176878883470ea40d1468586721ada047c2db011d12061e7846a8487090c17f446b869e0e5449143f9924212021c1c3a3072a1a120d4c1e707f1068e1d183c7034611a4261890b093e122c1dd81a112b1068e0d1849f0906125c1c181a912b108ee235823a8277061c09d4553864a0c642a9426390221cba0d5c069025d068e1a783bb034606ac13189588cf319e41c98399072a19ea4acc34f04c9255e1ec88a310311a0e0f48682922f0d441e983a906cf05e41b347e982f21fa23bac9170ee925561e3890a8bf7079c0f285fa85b70b6c15a44a383ce128a4a9c1e707750d7e129835e8fb3040c3ec495186e2253e0ee88b88f1709b41b847658eca1e2a093c103024d25361ed83d90f691e2e3ae833b0f150c8e191855a92970c844a4c3250a890c8e191875a928f07940d6494586721eda3a8c1e3043d137635683210d41021e02b805d00f2021c26e4317928a1d4418b49458f0a1e5c18e874e8ea30c641908750862f1d6c18b87ac92870d441d4826485730ae418f83270ea10ae62a2831d0aa505860ac812f014e03ea095c1610255023e15c82b5011e0c52468c12911a204b2330c661072e0e641c986628eff1dfc1cc83930d0d25064a08397073219924a0c685074a1e023ecc14d02511dfe3f1839f0d091986330877f074a1a0a330c39d073e198233cc7d9073e0e6c33c47d98fb20e8c341493f81b60c5249ec7b706761dc249dc7b7067a174a49cc441123924de17c893584662252499c5d306861dc2498c71d068616aa497c3430ad524b63b483430b9524ae014802505fd24a60f1889c924f1e2c19e85be87f30fe41eb4895872a225440c4925874611a23d1c2e90f45171e1a083390b8d248e0b588968ecb0ce419f876492430ba41fb491f869a0f2c44b491d87960f5a48dc02100e5246618c87a4922f0e5448b47758eea0e8c1d086608eeb19e41d28774922f0e641cb865c922b24542df83430eb9245619f83410b7101be010806e9227077c0dc49118306087a487c397072a1de214cc05f037d0a5611782d90565007614a801d0531170e18c85c2921b0124281490b87b20d3c1ca890991460d52483c14f0aa9116e22d820a811f023c06d490582ae024a481c3210eb1240612584fe91ff10cc09148fd869a0e6c26d48fb822e20ea24cc26d11c911d623a8499070923e63d587d291ef092c1b0417184b205c41b0426384c60d5247ac3930fb923ce0e681ee91e307540ce48ef87260e543e3479987260e543cc48e78fc60e6c3ed4001838a00020a9c09902a5137e00a88e68243084409043f380620fca23ec0bb08f9072600984de832707240c9438781d60e1a40dc017103523b60ea819891d705ac1d182e291cf0bdc06148e5868e0c322d3c3470665165e2cb820d0422169a471c393072e0e543bb48378f3a08e43be44d1814e13420a3c147021d048619e812090670a941c548278022027c01f48118e4a0c6439f4801839e060218dc31b063e1e5a3ffc3a106a514261e5834d10220f5a213c42701b113560f382130445012626a804887e7014c0b283f289ab1354190851889ab02f417d850885130644448417b838e05ea024c51900920c8428440498a32012419380cb09a90126400803b006a1ffc0248289104d012613d804890030a0c01a827b00922002403c3f70965200613f8800900b0d3c1ca8354881f103c40244f7869a0d4a23dc2a70715111603582c680ef04dc03b4431874613da217c4ef0a2205e4271440f8306201a206c16f06c1042601d803906e90126045807b05c9001609b813908f5000e00b80a70091000610281a5000604240008005081d000e218842f088a10340c9800300c5103e0e1840e85430a841a2481b814e012a408c4b509060d4a173c33d07b6041c17342d58742204214bc29705aa0a6a00cc019009920661a78352902308dc1a9480f854e0b1212fc35d06b600a412f42418482094c006480d80ba016c1c7450d82f22162280c23305f913fe1bc835a89f70f4c1a8889889ef05ac1ab44f3869a0f1c44c44d780ae016c26b44f180ae0164067812c89d70f3c1eb411982320822270c34308b112de1e78459878a12da08cc45908820f5a078c05d00b20cd206ac3d501a903b627580ed11c613dc04180db01ba021410d811901e2138208cc4e100b20cdc2868107106d03c607a80f1023113ae07684f709e6086428044a3894612ba26dc4af09b3121c1a944d782de06f21c1c34f06a9081e1ee82068233015c02c8119101903b604180dd066e03b41c184d68233046440d811d1021135e27b88e309b6084427583cf01a602140418057043613ec10c88e503fe046410484cd88ae11421c1c08301da0bec47184f7010a086c27888e701a60e0c083805700b22064407811f11ca13fa1c1c3cf078a0f7402e805b09b2135c1758339041a08640ff845108ae12ac234889107061332406c80d106523a61fe84bc81db020c042821b01d920560b283f089bb) (ReplayFast.packedGroup 6 0xb0c0c3428383f205b407680c585060a1c43d803b10ed030e41180df0ffe0314404404d81d6030a01fc27b033e208c0268809007e037c062c0eb01c6030e06d813f108100fe0cf827b009a2024008803f018a030c08a80b7017220b40c3c409107100fe0cf827b009a2024008841d083e102c203803f1082061c40b809700c604540e1c11d021220e20c3c19f04f6013440481b510ca061c413403f883e101c20e840b033e09ec0268809002202740e4803f102e06d40c38864809b206c0268985102e037c42081c9023e004c1b2840a830f061c441885702fe0dbc141887a80a7014c0e1841485730ae43ad4383870619f41cc87da93170e74261424b84960dfa4c4c39b09e511560838454930f0f1c1cd82b0899b082426684e48d330f1c28a44558432115410440b583a602d234ac69907421a524c2c0af1175260e1bc835c92ff0864232497b84721c3a386c6eb07421c32374c39b073a1ba243ac3430ba1082610c820890c321cc43083b910e925e639283410b551816302839b0c0d25c622b820892a70d1c2d38409061d23c647884ef06e5229e1cf895285a70a8c0a34073873201ca000c1390001050e0d988a6801f025c00740ad85a602b2089c1430225256601a898283470f640d1422b84560bfa06cc13701b10ebe1498291088907860f083af0775255e1a388e5052a0cc206ac21901a9252e461820892930f4c0fe4845877221124a3c217073e12a24a2c21512fd250e10a84a8925724ac0ba4349873e251a086c3490219249e1d8838a8827014c209491383d2219a486c107041123fe0b3891e91ef0f7425544c9868e13222b8c34d07a20f0a0eec36d03b915be47b8571041a15ba47bc213041e1642463c217042a1932265c2170422191a01dc03b12e10ac61ee82b083b705240ed821a89270bdc062419382ca132c0c94433832223da1a9c4a907820d4a1b3c1fd09260d9a090c21108660482419c1990336076441947ff803601323f3c219029e11920c6c3d7118e06323c2c2390ffd095e12b82fe86bf0de41af437584da0dd218dc31b0fce0c943c245138a261e423f3c31b0f59038e416882301c620222a9c55b0aa6153a3f2c7e50fce23fa47bc39312850926124830091b70a9c1c748d18ba60d043cb4265928a1e5a0f5c39f07520d4413241cf839e07aa456c07f117109ce02588db04e5117e15d847087ff08341ff438987120dca16fc45f05bd0c8e19188a39292252c193854e90b30c943c7484b862619da139c00904e509860148260830b212c42c8185101514ae29585fd029e15aa2c9c215041a164a436c0c711c1081e1068219040d21ae107819103ce0ffa429c24f05f1111e06582fa8723017402d839084cb01cc0c88265088d106e1cf841a90a3230c448484f810e092c4bd484987b20e5c1a18468908f166c1a086f090531be419e859a900716ac19e87308f6b173c19e87b48a6308e440c449387fa124a28cc8ad06a5136e1a684da8a2b0e544ab4465879e119207ac0f5061d144e19285568a230dcc1bb826d07010d9e1e983668a1f0ec41c6450b841a0864448821f031e244a282c219035b0f74106889c80f7077c03d4147866a051c1984073841e06b200fc01f00e5140e0b7835c84ab095417c440f87620dca0fec17903f906260c4840f100506260c48187030a21220c4c8470312214200bc01712f113f61518230882f04d4051841689df07640ce44e587a605e404443ff912208641ff44e39096060e433818310b110fe1e4834108d1036605d80d8885f25441ba4365883a0312007c00f008107560ea88b885b322e400d807f116909e6468813f025108be16c822f04f10d8e153833486ab032c17e43138a620c9433342bd855e0cc2158c21108d101ee1a78487092a01ec1aa4229805225ca056c2bd0159062e1a38330827b0e843c04109827a043a019c2cd045200ca060c0110181022e45187fe8017002c2714089843207f203dc92702ce063c0dc400b8a3213bc28a807b0a1e0e6c00583a7079e0f5c25d83fb077607a427e407b80f602241bc890c8113042403dc5190a2a144400583a7079601241eb850309760fec27e81e907760e7c1ce839b09ca1414287803984961032005c03900760ddc21785190a22145403d808903de00e427e81e910a60ea4289803b109e0d8c01b882906ca022c005837b06fe0f5c185838b0976142c21f8313068e062c158816711ed0d9601d803910da21ac1b2885089ff093c27f42c580d60b12493c39512b1171e2e3892690330e5440c41c98132072227dc3d909f50016098800480ef014403b498380360032492c3c7124920fe1e3883e93030cec254497f83d22272232c46507ad25f64be87e3073a1e024bec393072e1e0a03cc38d11da0dda02cc05900ae01e24bdc05700ba0b124bcc0a700e1000604d800089bb1374362496f84b625ba4bbc13d022506b60c881ac8343068410f412b848e0bfa041c797067e1dc203cc079010604aa4b9c05d12e522a606388a883a707340e9838c92eb050c06d4145828a044a4b9c22d0019229637183210de10ade15b822d06c1204605b80d88ea3084c3a842c185460b023d1c2af07150ace19888a50565122e40887a30f190436086833284cb122c1324971845600324b7c247001911f6102847c83bb07740c0494992921d3a4b6c20303f1))) (q (q (ReplayFast.packedGroup 6 0x632020c269001900fe1a583ee80630a44018403b8632184201bc863061620aa019c6290bd2079c2ff4031929e05fc1468370805b0ee447c401581ee0b62009c165038e0652008c8750edd003e147836f04e601fc0c04003826e01dc02980df08de000c13d8226800f22b402540019046003c0198409107202e4028803703f203b40008865117e07440be881710ba215c009811d02ca00c400a8011005a20240038225001a00a443b84cf01b6037c0604007817201441fa8007085a107c26380bf10e6037c0a480da805b208c019800f081220e402880b903f203b40008865117e205c08e817d10ae074442e81650062005401b801b1142227c4ac817501be0894120804f10ed004604c8010802b004c01b819f02da003411283f50816018c0e48011812e0052000c1f9006603b40078409107200dc411800110e6052406d802d02da22ac0068857044a004401d809f0142005601f88088023003c41180130022005440b880910ee0254037823d009500ee018819f01be02e4028803b102e06cc42e816507e6001c201841f118202fc4048075007f03cc420403b81720474258402d80660004439814901b6037c0fc8823001e102441c80b9009a0b8440b885d0026047404d81a5096100060fc8823001e00cc2048839017201440e28139005a013440b8013023a026c000885d11da066442b808d03b200c406d888501be02fc20c841d08561044167840b02160b4444080650652117c43d402d83f2003c01984091072208c0b6803f005a037c06d807d027e22d44208387101100b60b68409107204e407680b9005a20240798841022e028410e859111620814009885d0366205a016c139038a02e4028802d0022027c1c38041108210042018411115e02fc08e881709be02a443b806f00760afc43d82cd110100ce0078823105a012401981f8809307e441188170026012441680b7001e01b40cf81091072047403888650136015a038c049001e01b40848839033e20b40d8817d00e2217442b8141032621ca036c823102e004c024882d016e003c03688650166073c42b8071028221cc06b8425115e070c05f407181be227c071406d9046205c0098049105a003c03688ed03320b8442b808d10e607ec04e8839023a01c405b84c5116d0276007810e80db205c4118049001e21740e1806c80e3037c0ad80e280db069404d8823002620b405b805780c6102c20e80bf01be12fc071404d801e008404a806c8093208c4168841001e07e40248033102d012609980e1016e004c08f8099017e107421d8154801f003c097804d0092003c07e88d4809b003c097800f03f201240768959103604a408988d904ce2392024c00f108204544118809002203ac04e804910e6015c416804d020225d202bc135016e02fc4588419043a108c43280d702fa215a024c00f025e07e44558857001e2104411880901d6004408a80570042025421c88651182100c45780bf016e02e44168839006e044c46c800d03160a8c0538070801f012400740a7915606cc035816f004205141f583ed071a0acc441838106f609a41bb4095904601fc03e80ab0152029c4328841101200440758095022a22e442b813b015d025605488411046029c40480eb002202ac4328095018620b420488390172045c09880bf1162107c10e840710e623040ed8856818702a44208823014e202407580110156219404a807d00fe04cc41180b7021e20e408b88b1043a02be10d887280eb00d40108057022a045c2688839001a206c088823d058100ce05b802100ae039401980351036134413d82bb001a089411e8877002a137c17b823b084100ce06988bf10ca02f440480ff013e004407280b701a6008402b80c500821004201846d115e137c43b803b10f60c44185803309a608a44404049815e208c08a81f901e612fc41680df016e012440b80c30026067c05f8419083a108c205806300ea2044185887b080a220a024c4bf01e620b405b802f01be02bc45d827b0036045401a8057024a003441c822500a201240d9885d009e21dc114803b110221ec185803308520362027c051002a137c20c842b07e2013c0b28856809300d400d8057001a08940ba801704822404419887702fe217400a84df10ae0594260400f90120124411801103f2045401b80ed009a25d446c812501be0c0c40b80c5001e1004201846d115e124c43b8229005200ec0a988808093208c4048011022a20b407180b7009202fc41c8419083e108c2158407009e215c46588c110e60504432404f9156075443984c710b901264118011022a02dc05f841f080e10742058419005a07e40928817009e025c007806300ca067c024818710ca21dc0e8817d046a217440a8856809b208c0da80df009906d60768037104620e405c8051002200b40fc8115017e10641418095012e027c40b8865004206d40e781d1001a215c42e822510290a0e4118011022a20e405c80bf083e101c07681f9018a01020c3c02902ea0d6444140c5850e0314014887682a700cc43d40c383f2030c4118817025e045425f80df009207b443240c3905a03cc0974049816e026c00980bf08321074211840b00c6069442e88ed05c2215c06b8872807f07e413d80c302da00fc177804902de067c41182831012206c4c288171082004c08f82f710ee054c4b9825d0262) (ReplayFast.packedGroup 6 0x47417bc3cf126e1552141c3cf126d047619280cd023a16fc39282830de1047619380cd079e0f1417b80e907ae12d41858255049e1d3408e85b6861701cc1e783d90606114c47184b7126e24b2181c2150b350bde19380cd079e0bdc38b424f849e103217bc45312621c741cb83d905e3095c22c42ef8a8e0c742a142c18a4a0c7429040cd85820f3c1eb84b5092e12b44518003019a06ec1ca834f112a225c119816704da152c11c854e85830b0407482ee819b135c0b780cd12d90bbe19284ad0de10b06177853e819b033416042ef895a0b66192872481d30f3c1eb84b3089e083410c81ff01d21192168c5e500ca17d2167c7510d06087a01ac0410069091e0a785d080df014403780a4839f0de40e74041808213c41238272859b083410985de8587111406b82c2806b25a401a804085930e641c986548583052c133800c857f059c119826c857b08541098574857308541068584856b172c483873685670834266402f879600ba128c25100810a4e1bc878a836713c40d94015878a0052146c3c706a504861ee8120850f0f4c1b34283841a1f9a13cc3c70ae109ce061807084db02941c282c4842f147c10b852c84bf231c2d542578b56084436d425189e2034a121c2430ca6085c2d84243842608542bf4241842a08342ce423f878a0d3c44a82f107ed08ee1218228846b12dc35e422981a2095c00642278d0a1ab2112c5cf06861db210ec8f70969086e2e582150e6d0826134823d09f904ee19f813a823f047c306420585d613ea0fec33d0d7107ee0b9835e83e310bc0edc269001907661db8372838f071c35641d18f9e0e5c3b741cf84da25441ba41c9879e0f2c36341c786321ac2098c1310426083432041c587ba0f642fa414182821e420e1c9190f1d06061e5818082bf14d419286ac826704cc0af85ac838307042be82130b5d070610a82170ca106ee42c8554836b083c36d41b38082094411f800c834b09b40a541a18d4a0cfc3564195821a24fa038c07103f1064e0c98213041a18aa0c9c689041e18b20c6c58b06861a920abc1570d59061e4978602822304443c74181879a0f3c359417b86761eca0bbc1770b760cec2e4417786860cf43b341658e420d0c2d9416386860cf4351415f842e193a0adc3410ad5055e1a0858a82ab0f741ec8642802f005c09741538cce0ce43364025848a0d6a010c021004a04ba0a4c0d9025d05161cf839d0cbd050618c87a6827f1c841d28654807700ec306413b86321d8209cc72d06321c9209bc5c30b7d03fe2e6814f0aad03f607f898501f904ce10982150af504c6328820f0db9045e2b781170422085c31c4129801205d208fc33f0c05047610a88488233084c31f40d181a2003208bc2150add044e19c86f882230d042e5410f842a10fa084c2391129040621e817a81ef0ccc4ba830e81c704a440d811301f50306060838a8143064405040b980c21f92054c19108e9028614f82ed020e116c19640738e2e01cc22380a080ef08cc1aa40738eb2038c05c82b90eaa16dc039833d12a61d4a039c39b078e01dc23484630a8a02a403940b98b2602e436a40f387620fba03ac075025903be08080ff02ae0372076c06b12c503ae0c883fe81cb25d413c40e3895a0282005c00b11790386005822881b3002c48240d7801625ca069c00b12dd031600582408187002c44d40938016024a006c00b001903061388376817f0a5447240b9841a08442d140b78206169a057c191069102ae1a683d1121502863ad80a10dc6257c18b84dd041a169c1e7821902060462054c1e90c01006e00d8804814f041c4a540a18e9e1d4c050875a814b01ac0de40a18142257a03dc3fb073601ec1dd40a192061b8c3aa820d067201dc1cd84b70d41027e0c8848e813b23ac0b581e30037006c244409b84720cfc1068514813311c449340978422116204ac20d0079022e1bf825e810b0ec428781f107dd01fe00582bd001901de1ee86e280eb25dc09740738446053c2db407180160334006406f816623ca036c3a9114d0196109821903422242031c3931131015e1ed898080a708cc17c405180d606fa027c3a1069a022a026c20d0411011e1d08458808b0d3426c4041819e0bfa01ec3c711f900de10782110b0500d6014817480630e2c1c781d9033100be10c81fd11d22472016c66b0632199a00dc44d00e5001e3e989030f29000600d800703ee00040bf4015878e0f243cd400f83d2079c2b1400183e60002001c31b0aa5000616c801b007a0de40ba836d001e0a4c00a80d3006200d402281d502fa22e44558085119e0d54006823103760704048808d01a603f406f8001005e0fbc1a5832f0006057c08a802d10b620d401b847c805f2084437886110e20c2c17b8786800700bc43f885f10d221e441d82c9014a0c2c001401582fe005401ec01b006a253c45c808500820dc200ac17f03ee00c416c835502fa00541b682d9052600f40b188cf105a20ac0168830807b07cc07e401580360de40ba836d05b2003c149803102ee00d402380ef002a07540be88b901da00341c6808d01220d5406e8231061a06ec01e83af056a01261978128807b059c01e810f09a20b040248001009a167c2e387cf12aa1f1a026c04d009e0ee441a81171039013e47d8824809b211441e404b8da61d2c10c87148093174c2b5858b079e)) (q (ReplayFast.packedGroup 6 0x11043e28793074208e419f87c5051a083438340778e7601260248077021e09540a983cf015e0f5c25a845707b2213c122811f036a0e4c07484b702260c2c0c5410f807202bc0a9812b088e19e41e783d7096a0f640e8810f043a12dc08885790902056a10ec1530256045a0e8c2bd046a0742095c03900ee02bc1e783d7096a054c064867908ae0f6408f80e9096e044c2d38103009a04ac381411f879e0f5c25a8457023d06d61e783d7096a115c38482890ce9054e0248171015e00e40a98447079e0f5c25e8467096a115c24183d9043a07440da88ef096d06d61f181b482a701241e780af07ae12d422b8039023201ac063812d02060134381411382a60a240894235879e0f5c25a845709660f64088884704320134144823f05de119210ec111108e0b0440241b5879e0f5c25a83d9021e12dc08ec20d0b3504661ca8118819b0bac10e40af815e047401c844712f20b241ec83cf036902be08e80390092033406388e1048a059c1e785fd07ae12d422482350c9a1b6c057873c846b047407441b584be1162066c0cd023a0f3c39b80e90255033608e8039088e033208ec049023a05c60b788cd09ae05c4006411d807201dc024811d088e25e40e88737023a0f3c1eb84b5072a111c4bc83c5046a12d41758953036907463cc83d9079e165c22c41b58b520ac436c411d818e238408e816f048904761e7873d07261cdc08cc3d7096a125c241834f112a0afc402410986860cec2d4404987b200e40848049022e111c3308915096d012608483cf00720324074804907ae12d422b811f023a046432d411f8cce0a24378411985121b9a024c1090072032407483cf009103a6074820d023104261ec80390212047c2238915096e0e4c0e8411f821201dc1e78039023e08541eb84b50976120c24881410b7e16e419085310b6e086c2b581cf0b3e245c2e6411f879e111c4af83d7096a12ec2418491023e1c7429885fd0e6e073c2cf89170e71047e223859682130f3c01c80c902120f5c25a84bd08ae119c0da811f02de015c28588a4823f0f3c1eb84bd08ce12cc22784b509060f6447184b7023e096c095811d0ed1096e3c786f1100a093e10c8911011106d60848039019208340da8057114906d6084820d079e0f5c25a848300ee06d437385310e0506d61eb84b5090600e4064878f0eba0b543a783d7096a120c01c80c9112a2014119816709ea00aa084c0390192257c02b8737079e06d4084871c836b0d3c1ca803900ee03241e784f9112a225c11981b480930f641eb8725096a25ac02441b582ce00aa08ec3d9072e0cfc25b4049878a11a419f871c8057031c4b0802b00920032015c067008600aa024c26706220c3411888d300920b6a03bc039036a047403b412b87b20e5444a82f508b104761e783d70976124425a84570256047412a802d051204ee37883190de904ae09d81c302560f3c09d81c3069e0e5444b8167112a08cc1eb84bd08ce12d424b845707b209b42858137021e1bc209dc3cf019609241808935049d01de03b83cf036a0f5c25a845707b20504016866104260a2425b813b0de105062238038825700b4240803a80ef00e403b83cf07ae12ec248811d823a05bc18b89830f5600ec48b8140823b032c0954077879e06d41eb84b50072047412d8077065d096e08e813b07ca0f3c0da83d7097a119c01c80c7064a2254119830100761eac12d86f080ef245403b8894823b0f3c0da83d7096a0f6401c8327065e0e5422c8215026e032c08e432f878a172c10a88490ed10c9e1e781b507ae12d424183d90072031c1928395069e225422c8233041a0c0437887850dcd0c9606481c286170a8c06142f7820e0132177c11b0ae90b060b3850a850707cc06e80fc848b0d8412282590019096e10c8460849b0934015424f8f4a0c740394235869e0f6425541b5836a223a095c4d7081a04ac12d41b5827206d401c80cb112506d61e7803902720f5c25a80cb0e6e047624185011031009601280c306b903a60da864c80af135c0b780c506c100e601c86c10072156401c83250f2603a402b8327007204742e78757042a114c3b689570686253425b86610742093c3e2411d80721cea074c325007212b43c94057863e1ea401cc0390a6a00e40af80e9064e00e402b8697023a09541ec858b0d4206343528215072e069422c821787961afa02bc327063e00e402b411d863e1ac2074c4ad0072057a02bc6bd0d621a841ca81a505f2248435f403981d2015c01c811d079e0f5c25a845710960a2429c411d8a7e03a608e8057064a03a4378411d864a015c39240cd879e192c393846b0bf1015e01c83cf07b20f140668235095a085c08e83d7096a11041418255058212dc4ab805685830e641cb852e85070f3c1eb84b5023a0f1442982c1109209541774217895a08d40668039079e0f64296851f042e0e6412a84e10a7908d606682f6823b0854109851c80af015c424833d0a91015e29380570a450336193811d019a03a442986e2823b12b4193803900e60f642298775050604cc4968234819b0c9c01c83cf078a0f5c25a871708a612b438e825f109216aa01cc0cd023a0c2c19783cf078a228c294853f042a0f5c25a88490072152a197c30b023a03341ec852903760e5429f8215096e0d042a7430b86160c6e26b80d30819096e12d800c8617) (ReplayFast.packedGroup 6 0xb3c025414f88ba09e205cc15d126600dc05c40d5878e0b3c492814f08a2163c2e280d50b4105de3f187830f621a1c2ee81770f82028438a42d18e860ad4168423f807a08fa16cc3dd07b21c4a0d1c74b0e86068c3a342d58fc61a643ee42d18f72175438784550d950b2629d85610a6614dc2a0886b0abd048e0cc83e7086a09b409182818502156a136c5a102a6163a090c5b50dc21cd4136812084bb1c2c10c86c48333085410685a0817302e432b40918592106c12e84a4811b084c33b403f83320b840468091076a00fa164c2cf05020b220d7c3e7089a11740d78647112218da167c3e7094a119c26a8647043218da05cc5b50e4609b405c42c98a76086429b425d84ba14ca160c3a5073e1e0a15fc1c702720ffc09d42ab85560ecc1c5405b871a016c3d1800c857b03c40cfc2fb01a3067c0684065866e019215dc3dd0e1107f60fe858c8573050448a8468854b23b4287427f84fe2242149c3dd02750a361e583cf0d7d02260448930842f086435e41a988b212dc10b409f88b212dc1e586908113027c0bb8089035200e2143c3db07ba1be2142c34d100d06a610c81a88503053c2e9427f831e236a13ec1f90ba504f6487813c837706ec189427b878e136a136c54103f216d2133c6f30a161aba0d1c7490346195a0e0c1070f75025e1cd809682a7083423483e708c61174285413387ae116425a849b0266054c0e042138426128a12fc79f0cd21bcc35782890e5509760a7858284871f7420d8742841f079c1ff412d825a1a1c1cd867c8263083c1214045895e0114098418d87460e6c33a412b8256063433a425b8e1e064433e424184821bb2107c20f04261b82122c7a106721f02121c647041a195a120c7230d5619941448780826304c411fc6990fbd04063cf81010de508d63a5820d0e2908860ee82210fb9089e436805882ab20cc0aa41bb8376144a112c225111209fc4434225850a09f4445422187360e843c1421d896e071a0ffc2dd0eb5035e1b080d7006106ee0dd83a3097107e60a7873e83bb0e741cd877883a30034419817a836b0f1c48441a7900a23743ef41a186ae0b8c11c877a833f0abc0a3419d87b60f74380419391ba1f220c6c39f073619c20bdc1550019058e1ed83dd0df5056e1ed83dd0dfd055e3f189550fb90556152838e82a7120c46e4151855a0d120a5c2390f41039e405884301ce20ba0a0c141073e0e741cd865c8283050433d83a50eed05061d083a30cc504b61cf83a30fb904ae1cf83a30f8d047e038816d001900de01b84cb0b4104661c0842e822711c40a54105820a189a088c4ad04b9043e0ea81dd071904260848072821709c41b5838a80530ea41dd4027804e00a40fc401980321ffc0fc41099016220c140887c820b182414f86168203064433440bb86a20ea414340af8316235c47240a582f61daa04fc09f06860cec2bb409f8ae60cf432c408981120d0c19d859881131b9419e859480f7042438d833d0b4901de2b483390acd014602880a5039a0672032c18b0546003202ac71d04721c92015c2d90a7d0016002802b0d8100e60b1858706761622015c06500aa00ac002803904aa055c063817111c209140b386c300f6112c220807707ad01ee34b8633013e1a3a032c05507c200ac002803900f6111c35e8227038e137404482f50a120192044c0050072111c34b86310d1617ac0b581e3003501ee22381570d7a089c0e384dd02320f2c032c4990d7d0156015800507b2015412a81710326137448086bf079611641cc863280ab001404480650282022401582bb000a0f641e286bd09ba0e541a789550d3209ec23484af02ce08cc231849504da01542f5869709da162c361807b03d225141d683ab044623140a882df082d01de26e83cb12021afa015c005005601dc0d08251031901de01583d9000a050403b86a5072e00141e284af07f613740e3845907961afc14985eb0d860e9c1dd81e90d2d01de0a0802b000a137402b81928057001401c802b034203240c640658d7a02bc4aa402b87b20014032802b08b20efc1e284af090e01dc35e86ad0f0a1a9203bc00500560f6403283c5095e121c01c80cb05fa08cc03b402b8056001404dc2b90d2d00ae0448039000a1a5c06481c709ba1af44aa869902ce08cc347809b005602be2f5816b0c65026e1e284e90136141a044c0050d2e0834347407790321af2032c395072e1a9a024c219059d004e0bc87ea800b001402480af0026089412a87930682173a009c013009202bc12183cf00ee0f5c25a84bd08ae119c04484b70e0e19cc10c8065112102261ee870680cb069c10f400580ee004c02480af0f8a090c1e783d7097a119c259844f096a115c08781050f6a0ca43838219009a2244044822103fe001408d80bb0afe042c0328751085a247c080410f874619ca082c243079e0f5c25e8467096a115c41f845902aa05ac16840af8026012403b8039018e0f3c1eb84bd08ce12d422b86730e0e086402687d91191004e057819f009200e406f80770482111c2e783cf07ae12cc22784b508ae1e4c3838219009a224404481ff000a041400984430632109a057c049079e00e403b83d7096a115c06380af00d604b4081804d0e0d02be05783cf00ee0f5c25e8467096a115c024816f0a161c1a057c0490eda00e4064804900ee0f3c1eb84b50906)))) (q (q (ReplayFast.packedGroup 6 0x6040448181078a02ac1ee80d502361ce42d5872d069a05e417683c305ce0ff418482008237083410c802f07ae173425a810712e10356398802f0f6502ae41486f90db61bd42cd83db063a0c7c10a845900e614e41d080cb04921b9a044c3c50c2a184430d891d07b60bb41424061801e017430c86bd0e6e1f0c017870280bb05bc1804045808a1ad41e886ce808b0f4c1ea87ae803f18dc34083d302ed003e00f800f008a001439f805d05a603c411480d1038901760028383022e0632022c00f022e007c0aa803100ba0a9c114803f071a00541d385c70236067409680ab029e084c17a400f801e001449982d9003e1dd408b87c9078e011426188c3048208e412f844701a9003e08b801f02fe07b41bd8089028e017400781d1033e0184271861e83a3003c0a0837b022e06040cf89150ff61162007c1f5001d022600f8141022e02244998298803f007c050816703e607dc0b981d1000a22cc15941d1901a0742050c35d04960d8200fc0a102ce07cc0fc8005003e0ace171803283f30284406803101860abc17782b303f10bbe050820f83ee0bea050c0d7003e0714002803781a2083a00fc03701e2034c17f81f5003d00de00280a1006e0bba06bc35d06c2035c129837e86032034069836084bb0ba43b14037858200da099c0150e8617fc370872b07ba04ca107c00504c5079e0d0874881a3234408080eb0792097205cc3a50e41024610785e7074a181a00fc1ed0196034400282d90efe1f4c33b8255017a007c05c89330122079c3f740d181e20342177c0050da21d2417785da85670604180426d8caa191433f84e50c69046e08b85c702360604149845882ef18dc340864711ee123448b407780ee0cf41a0860a806f24cc01b817704da068433b426d806e09b20d0c1e507520eec24f84a1092e121421989170d25028601b80a082670acc32b406186f600540bf81670282246c48a813304c61c2c1ee84af090e187c03087a103421f72099c915028206043fd813281130604143808885c71f4c18686570e8e1b841718748861b1dfc46881ed03d20c2c15cc7ef04b90186160891503d20c2c0f68060828b05141cf839d0c5e18ec0178648814302842f44033806618a2159c69f0e8e1cbc1e9834d07f223aa04ec677013a1f420f1c03b0c3d03ae2c181e301d5091e36287cd05661c2a0e2c005038a189c2ff85e911a20e64186400f85720dec0f68117001e187c17d88d1048e1d0c395869f0e8e1cbc370874b05d20f4c1ee8988848f005446883190486091c0b58676801f0c4c17d813703020f5c25e8467096a11041bd813908ae0f140f68117063223e40e3802d0276003c4a3431987ba1fdc0f481e30c890c4e17d803a8573045c0a083131266187c17d801504c61c2c1ee82b90952090c228847f0f9a1394475863686270dec0c083d7096a0c4c18c82fb026d0c661e2814103da045c17d891505720ac415d87f703d2079431c431383020f5c25a83c5028215ac17d8915056217ca188c0050d3e1d1c3a589170e91097600282d90efe1f4c12e894480c323e40f486770d8a1f340308770813b1f3404e87c88143185c2b6833d014103ae2d0858f01d6176a050c6170c4e15b430985f701421822177c7130f7e0bbc3ef42f585ea17a2186c6270c1e17bc2fb81910792088a0c6c93b053102ae0ce87350e8617fc32b87470e5e1d2c17683c702d602aa08dc18d0385003e10c804d08ca087c08d800e8113045c0a0808908b1058e1eb8459096a0f6c1e083dd02c6120c37787850dc907e63e9873f0b8e187c0f482f5073e07e4185c5c10b42163c1e4850483f30e7c0fc42f58c6e1a04323858305de19ba0f5c67505a21d42019c6270c4a17a42fb803303d507e617a83c903f10c0648a8117050e116447c82fd873e00b2030c17900c2204a17ac78d0d5e1e7430786f305df041c159401b83ca006a160c2c10cca0e7434342e383ca07aa14cc19d0f5a1edc17686c50f9a1f241e984f284370f6c1ee85f0841f0e7c1ce85e083471f7433e81a30e861c3c10786ca814f086c05342438cfa096412142458202091419c86bb0e020a6439a42df854a103a10bc2170e050b76473839511e9064e098812d03250a66337886b0f7d040637986af0e5619a43d08101041d069e0e8803100d20a9c03a4157834e055a12cc25b0e8507e60fc819983321cfa0fcc19d11a207e41f34247802a04b408b84af090e091c3a1874711ba1d2a123c015025a045c2578487048e0f9c22e825905320b8c3f0429991ba1f3212cc6cb04fe081a123c7110e1e237438a41f988ba1c2c2e9873f0f6e041c02686c4829f06743f087b10f421f740ef82e9029d077e2ee8715009624343e04123801a09641b041219276048449d819d03f2048c0ef82988123045c2ad82790122091a16dc8e1068e01fa0c9c4af090e064a168c7090e7a08643614045878e0112167c2390d5509b638885d90f5e1ef43be80a10d01052e0a58782814f06743bc87430e1e1f742ea87b904b6029c4c5425b8e1e086436542078e861f6c38786cb040e19f20d1c25b0fb504f61ed83dd0db103563e4813d12660b640d1855b0f9219dc08b80d50fa5088e0cc88510985065614a8194812b15342ae85510a7608e404a41f9833a066416883c708d209b42ad846303f2088a0c9c7cd03261f4a13cc131094a) (q (ReplayFast.packedGroup 6 0x1b22029c61d0073001403b800f0072014c264814f027a200c04d8697079e0bc204dc39b0e6d021e0a7837b088e114c101817f0032021c4b2818502da06c40bd40538072003c01d893112a604f412b80cb078a12a422084eb123a1a6a01cc053000a01dc00781e9007213240a7837b017203442e380a5013606a2052c3db07ba1fdc3468801014903462238453040605740bf80191086061415a88ff01fd02e60f483e3073607241eb84bd08ce085c10f409b841a0c0a01dc0c500ed00e60298077001e254c0bf80c500720dec01780b9013600ec1ee81a8807700ec34640b9878a13ac22080a5096e250c08e40a587b60f743f681790df900be1ce839b0dd21dcc01786a680a717f40028077001e029406884c9029e0dec07584470b8e18641cd805307ba02e2075c20302ba14ac42140d18c060e740c380a5078a003c4a9805307ba12dc25489390bd9032e1ce839b0e3d029610682150ac9027e1ce860480ef01dc00287d300ee00143bf861f013e1d1c0f38656813f003c03b80050c3e07b40f480d101d6111c4a9820312760ae203bc07700c3003c4a9806080ef045c00783c500ee187405284c902b6027c06584a903fa042c401409f801e029426480770c3a045c04f81210e8a1ca439985b30dbe247408384b508ae11dc1058581031e0a741c741218d86042e1e783d7097a119c0f5409f813e04aa052c077078a045c00880a501960aec25440cb888224743e540a580ee187405280bd8c6a0e9435440a5879e0b440144077801e254c03b81ed022e0a1c05280bd0352171c401844708a6027c101837d122502f603b839f0c66045c27584bd08ce19340f4821f043218fa052c077050e045c01c807b828a06a201cc0a5007220a4017807a80ef003c4a980bd00ee061c2238453013e080c0ae852b06fa210a05ec1170bc60e7c02983dd073e02e625b85ea813f2034069820f06c1014e41485f100770f6c04f402987ae12cc25e844f08ce09b43a880b8801f00ec0cc803b00a6234405e800f0052032c16e81470e161f4c16c801511a2070c090872b0e861a7c085872e82432344078c1e900ba0c2a065c01511a20ec41c6847b031e0884385826307ba088c362402980a600a4065800e80bb187c362873f0f2e0f2408d40538076066401d87d3007602f4078805302ee24ca029c00f005200ec02e831b05b20b743858121078e070c029869882430c6c3e440bd801e00a401d80bd0e16067449d87d3019600543e4839b0e7e187c0f4830b02361b12065c16b062d02f601d8199017903062f780c10ad902f601d800f005201740c6831b0f920f1c16e819d12760f9c22e81df0386255434c816704660bfc05e80cb0241070e3a4819f8bb6189c08d86d0831b00ec007802900ba0c6c16e819d12761a4c37b87130e021c3c1ea82ed078e0d3c44c40c18bfe0bdc30b403b800a003c1d8838d031e030401d87ab027207a415f4163879e058a0b5c3790a050306007800500bb0ec41c681d5081e030402e8376828f005416c86270bde184c307862302170d3c24e403783f60de40f8402d871a0e2c1bc81d5071100a6014800f005a042c01b81c4821700a4007802d07620a9416f837702160de4145803f08f6078c3e981ed0cee07940a383dd0fe21bcc4bd86ec828f0054096867711a2045c2578243090e1e5c21882390dda051c355402d822e00141d882a505be00b423d891502d60a4c10e416b82820de4060402d8f56078c17e85c7078a071c016813b027207942824137869e05ac0da4029805204dc22381ed040605743e986770592187c0f2827d1079060604081ff0fe504de0028029801e0ec4152837705be00a41c0805d85160be201fc03f0a1d00a61c5807909fe09c2007c05d000a011416c8199026e003c46880630302005416e80bb08d2123424f8311031a1b3c36886d303d200a20c6c00511a20b640cc81570e150606002819911a2018c0b781710d8a00144be88d105b20664385818107921e5a0c0c4690986118c24688c30a160c42031c04505b2189c31286130c1e18a41a882e90792018a09bc05d026e003c18d80450c3e1b1405d819905b21c2c0ab8933127603c40bbc2d30451055e1e382dd08d212a42288463091a11fc188824f02ad02ee3ed87dd0fae1b2c12c80ba826f017400241038d5e1b3c04bc04f0d550176007809700ba031400a8137008a05dc3e486c511f20e6c0f183dd11a2060446d83630332063c081888c830323e41cd83dd11a206340c082110ba5063647c839b07ba23443ce85c10f120d340bc8211130e226422883050401060625784870f9a0d344c4878504b905de385813780ba003c04b80c5002a070c0e3813b026e1eac1ee821109d60e6c25a82b1087e115c48a827f0e49025e02e800f018a025c00a819d0e161f240f185d30d8a011424585c7042205dc24681810f9a1eb41a6817905ce0c1c1b441818f7a26243e04177808a1f341a688f6812f003c02e80c50b8e06040bb83dd038604dc04b87aa82ef017409d414f82de0282062c4d702de0d841ae80c506fd051e39186090b7a046e10c8944809f08e402740d587420e6c354408987420e6c0558721005e1dea02ec2bd00ba0186385873f0f6e187c2e98107048d0176007805d01120182055c3a10c0902260c0808901361adc2c583db067a11641cd86c28113) (ReplayFast.packedGroup 6 0x4d40e580a30596146c28b84368023004c003800f0022013c39f807504ca007c00a87150da618a43e087e10f421f7427283d305d60d3447b8450803f01d4063819d01da00541bd81ed025a04c4121805500a209e425781e9069a00f40a6848707f6207c01c889d118a06d409788eb077607841798135014605a402f84e7003e0b2c20981ae80eb031c470823a809f001c00780c700222384009819d02e20954132804f0e961d1c2ff8657073e06840d38748809f09540b880c703da01d402a805103d2013c03d83c90fea1abc080810f0fd101ee0f4813104f2130c257814d089e0fec09783bb00be0e9c1d481af031e0e34020404f91c2069c3bf401180260674007800700f6088402787470e6a1a7c3918743069a0f4c1e380c90e560bac008404f80f6004c110819d001e001c49e80c90112013c11087830f421f7411c8086809f07a403e80150072227412d810304321bb40278710811300540538622810f08d43f0827b0fb901f6106870a80f7004c39f8007001e031c0628013008e24f40ce82c1026201d402a805100c21e5c1e484c3011a113c1d4804180821c4a028c7110d9e1e74028868080eb1b4c314804b0fc21a1c3a884791291018609882c1127a06743cb83c904f2130c046814d0656230c1d3838b071a0a740c781af12ba017c1758127065901562f785f70c1e17a4028c2190792106a023c4ad000d004e003800f000a004c017c0c711c203b40d34013800a004c014c3b1007602641bb4013801e001c00980c9005200bc39b873900aa1422014c029050e1d940d4820d0d1e0f3c1eb84b50906014437886e70472011a028c20d0e0500be043802f0d2a1b7c0448740808f1c1427b870280530f8c1ef83e1010e00bc052809a8027001c06282510eca004c09e802901d206a2014c091028a04fa009c007018a07b4128876502fe00a402380e903520f6c1ee815b0c7a17ec37e80130d19011e166821b035100a61f183df012201ec05e83cf0052086437583a50c89010636884e50fbd003e003800f00560c8c0d2800280731bcc28286ae8057080c01a80cf036613c4020811f04560462007c007005600144a6820302fe003c1bd82dd0ff200e42568265008e0184035807503ee0142030c20306f61fe40f681830325011e31285ef0bee17fc30786170c4e083410240398406003c003802b000a0dec3fc82dd129a016449e80190e7e1f2405387d303d21c2c10681ad047e086441b80970f2d006601a80cf0366047c115808100320422007c007005600144a682030082031412281010efe04c41e4800f044e09cc23488cd091a059c01987d30f9a1f4448b86c4801f00ac003820300820014062877f02fe003c026819b011e00e4023404d8406001c02080028057014c101800700560ec401d805d06ee0e4413782728057001c0298061040600ac0ce805904ca013400a807d013e05540c9816700e101f600a837b04ca0674101873f0f921f4c04a80a703d2219c0e981ef00fa02cc05880db01cd029e31285f70c12183c106804e8057080c003817f00a60184015804d06f6057c2868512805f00bc065402b8406001c0bf805300c201341bd802b044e027c0aa807102ce0a340dd409f80d6047c00482c300ea02d40fb81be80571d94043815f0056058c106895a810f02ac04f8620809b001c0298203101a03140268113006101861018035019e0be4278811f01ca08ac116831507d20e2a029c007095a000a026c14f02aa09ca023c6ed0e2217dc34987010e2605e414f885480731b143e687710f6e1f4433b8179053e0644426401184721462007c2d90c4a17bc2fb86270c1e185c08285e907a60d441e482eb0151001e0078011008e0134008803904aa24040238006809b01740264039808e00440078039009b00143e94039876200ec1c5803906ed011e029873f00c2014c023800f0022017416e82d903321c2c043801511a20f9c22e80f10bde030405b804c810f111c229820302ba0e04140884280c3003c008804700ba014c0cc80870b6a1d243a1872306861a641198239046e1cac0308718810f011c02981dd001e004402e82d9033224cc3858087002a12a40cf847f014e07a4185811b0d561b2c29886ae814f24cc0cc83e708ba254c0604087801e0044029804700ba254c04383c70f91021e0cc82d903ba1c2c30f81e9126611a4254819f014e127c23f83bd103207fc119806186aa069202ec3b100761442023c0530e7e014c02382d900c207a4043825511a21f441c9830b00ba1c2a043c06103d2014c02382d900220664007897d1266021c0e7816f06c2135c0ff80d3077a231424f84a70792115c2338266810f07a40f6893312fa0b640cc81cf030101de16c889d07920402030c0530c3d011e008800f076200ec1c5804706ed014e008800f000a0ec401d83770a220e2c023c03904de0ec41c8800d02e6048a01dc3b103aa0e3201cc471068e03cc46f85a68023018403b800f078a001401c8053002213240a7808700761d1436f87410e661ca41e5891d069a033201dc6c3079e0f5c25a84b308ae113c38484e5009a07042eb401180a600e42cf800f007600443a2869d0dbe1d040b283cb07ba022422c40118b3e004405c80a50d9a1aa436483cb008d02961e784b707ae23a405240b992a6056a052c70d09ca02243ea409b81aa))) (q (q (ReplayFast.packedGroup 5 0x740b6800d04d207cc0778291000208c41bb82a9076e024a00ec0070006003c0638967002e03740b080470032002c00a831711c200740f781cd003e0a54147833501f604940de401d837206fc00e806703b5007e0be892306ed00760ea84ef06ed005600281e301061c2c16c8015008a098c05d820d02ae040a005c007001e000c00b80c711c2002c49383b1055a0e3402d819700ce0522005c0070006005c00c800f06f6007c06388e112ce03740b08009071a0e2c02d8197045e002c00e402982da00c200fc019000e0dec088808100e6089413b82ab04e90066023801700ae0c5a00bc017008e00640028083002a081c09882d91282051c13183e708ce00bc3e94019802e011c0038003018e238400c8037062d006600280830262018c0028083128219dc002813105b204041e487d3098612bc227847307f60c44020806d00a1005e00780070006031c4b380dd11c2011c00c8141002a0584004801705be00ec1bb8381051e03ec0a6801f01061c2c1ee827904c5007e074813b027225fc0e3401783da0dec0f18317002e04a41308297008605d200bc0c712c205fc0c480f9002d0066023802d000e003c00180c711c2259c06e816100121e8c1c5805b0186022c129836080130ed41d980928007003c003801f001200a400c80070056000a00cc007009a0dec11382030032000a004c007001e0164101811f001200c603f83e900b500b61d88927005a09c403c402983160d1c0ca401f800e080c01a800f00060d1c08680db061d004e13982af006100463bf85f70c8e1c5438881a10e25003e003800f018e00440768011000e003c00f8013033a04b40988075002a00f4132820708d2130c23188c300521f4c0178657026e1d22017c13103d200bc01c81370c6e086403b403980921b42017c647026e1c4a014c5ef0bee17fc2f482890c4d0046008801f002600bc30f80290e7e24f401c82350fba052c16a4039844201f40f48015127a067401f893d0e16005401c81ad04b60864167403f83d200fc12c889c807f1a643e8403d803e004402e803e805f001c064800e803f004c39f8007001e004c00884ad003e24040638171005e1dfc132819d02020f2413c814d01c604ba017c007001e00bc00fc0130e7e004c0038011127a12b40ce801f02d605bc014897d056e00f43e9897d010207fc0f483bd07f6012c1e487fd0f1a1d7c14f879e809724f40ce807d095d00f62f785f70c1e0f240a9401f802604c41608007127a12b40ce801f0c52012c3d08687079224a200fc013000e003c49e84ad033a031c06f805503d204c4160893d033a04543cb8061079201dc04688c504f2) (ReplayFast.packedGroup 4 0x1f4c33b87d100361c2a008c007001e014c06389670012000448082828017001c000800f00a6031c470800904760c5c06388e1041200340348043049900260038001001e0024035822700a6031c45486d700de05b4161800d05460b14198823d05ad00260038053000600240b3800b095a00140088033013a04ca005c007018e2384000802502e6001c000800f06fe0d6406388e103e6003407782a3051e08c2004c003000a001c02980c711c2000411d80a10266004404e861e80070004003800f044e000c10180c7034d000e11388db02aa004c03881750286009c4074001801e00040c583470b4e000c04280be80070004007818b017e000400780070006002406380c506f6062c47082af00520052004c00f00020d1c0c58009017e143c17080f280130004007818b017e003c0038001068e000c0c580c711c2259c0a882af00160dec00a82db0042056406c800907de075c1c64015801e001c00083470006062c06388e112c20034057830f0086234c0978023015a0a6a005c0c301ad00060038003018e238400b80470032002c18b8015000200740b681f0803b00040038003002e011c00c800b002a0c5c06388e1085e23c4134826b001a019c0a481b702fa0762000c0070006003c00b80470032002c00a8317018e259c06e88e102c2)) (q (ReplayFast.packedGroup 2 0x140c582a3066e05fc006816712b2030c032837b03e605b40f68965006500360038009018e0004007800303160a8c19b83470017258400680f5035500260078003068e03da001c0070002003c0048053018e259c47080030dae0374037816d001a07cc10480fc8007000c0058167002224ac0f180050346) (ReplayFast.packedGroup 1 0xe0024063800f00060d1c000818b05460a8419b80050016019407081ab00d20564163849905c9002e063800a800b003c00080030992)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15250 : (runProg 6 (evenMask 217) (s15250,get4 s15250 0) p15250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h44 h48 h52 h64 h84 h89 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s15250 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6743,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1365 u25 25) u28 28),Z3351,(R (R (R Z5131 u48 48) u84 84) u112 112)⟩,⟨⟨(R u71 Z322 71),(R Z7754 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1825,Z3775,(R Z5305 u124 124)⟩,⟨(R Z598 u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z4464 u96 96) u124 124),(R (R Z5564 u93 93) u124 124)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z4934 u120 120),(R Z5748 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7128 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1629 u28 28) u64 64),Z3420,(R (R Z5180 u84 84) u120 120)⟩,⟨(R u7 Z342 7),Z1899,Z3828,(R (R (R Z5447 u48 48) u91 91) u112 112)⟩,⟨Z675,(R u44 Z2256 44),Z4739,(R (R Z5605 u96 96) u120 120)⟩,⟨Z1077,(R u62 Z2789 62),(R (R Z4977 u93 93) u124 124),(R (R Z5786 u120 120) u124 124)⟩⟩,⟨⟨⟨Z163,(R Z7448 u28 28),Z163,Z163⟩,Z1741,Z3519,(R Z5230 u93 93)⟩,⟨Z462,(R (R Z1971 u110 110) u118 118),Z3868,(R (R (R Z5490 u48 48) u91 91) u112 112)⟩,⟨(R u71 Z739 71),(R u62 Z2367 62),(R (R Z4836 u96 96) u124 124),(R (R Z5640 u96 96) u120 120)⟩,⟨Z1129,(R u57 Z2942 57),(R Z5019 u124 124),(R (R Z5835 u120 120) u124 124)⟩⟩,⟨⟨⟨Z267,(R Z7688 u28 28),Z267,Z267⟩,Z1763,Z3614,Z5264⟩,⟨Z547,(R (R Z2077 u112 112) u120 120),(R Z4116 u124 124),(R (R (R Z5519 u93 93) u96 96) u124 124)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R Z4901 u120 120) u124 124),(R (R Z5718 u48 48) u112 112)⟩,⟨Z1191,(R u62 Z3191 62),(R Z5062 u84 84),(R (R Z5866 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6843 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1470 u25 25),Z3373,(R (R Z5146 u84 84) u124 124)⟩,⟨⟨(R u71 Z328 71),(R Z7810 u52 52),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u44 Z1836 44),Z3783,(R (R (R Z5418 u91 91) u93 93) u96 96)⟩,⟨Z620,(R u44 Z2196 44),(R (R Z4562 u48 48) u112 112),(R (R (R (R Z5569 u48 48) u93 93) u112 112) u120 120)⟩,⟨Z982,Z2761,(R Z4958 u91 91),(R Z5759 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7216,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z1672 1),Z3427,(R (R (R Z5190 u84 84) u120 120) u124 124)⟩,⟨(R u71 Z362 71),Z1908,Z3833,(R (R Z5461 u91 91) u120 120)⟩,⟨(R (R Z701 u94 94) u110 110),Z2295,(R (R Z4744 u48 48) u112 112),(R (R Z5614 u96 96) u120 120)⟩,⟨Z1081,Z2826,(R Z4983 u96 96),(R (R Z5798 u48 48) u112 112)⟩⟩,⟨⟨⟨Z189,(R Z7520 u52 52),Z189,Z189⟩,Z1749,Z3528,(R Z5236 u96 96)⟩,⟨Z479,(R u7 Z1984 7),Z3876,(R (R Z5496 u91 91) u120 120)⟩,⟨(R u71 Z748 71),Z2440,Z4851,(R (R Z5648 u96 96) u124 124)⟩,⟨(R u7 Z1143 7),(R u62 (R u57 Z2971 57) 62),(R Z5033 u120 120),(R (R (R Z5841 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨Z291,(R Z7696 u28 28),Z291,Z291⟩,Z1794,Z3620,(R Z5275 u124 124)⟩,⟨(R u44 Z553 44),(R u57 Z2086 57),(R Z4332 u91 91),(R Z5536 u93 93)⟩,⟨Z868,(R Z2637 u52 52),(R Z4913 u84 84),(R (R Z5732 u48 48) u112 112)⟩,⟨Z1200,(R u128 (R u127 Z3245 127) 128),(R (R Z5071 u84 84) u124 124),Z6405⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6937,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u62 Z1510 62),Z3382,(R (R (R Z5158 u48 48) u84 84) u112 112)⟩,⟨(R u71 Z332 71),Z1860,Z3789,(R (R Z5426 u91 91) u93 93)⟩,⟨(R (R Z650 u73 73) u93 93),(R (R (R Z2239 u105 105) u108 108) u123 123),(R (R Z4654 u48 48) u112 112),(R (R Z5579 u93 93) u124 124)⟩,⟨Z1032,(R (R Z2771 u113 113) u125 125),(R (R Z4966 u93 93) u96 96),(R (R Z5769 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7256 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1706 u105 105) u113 113),Z3447,(R Z5212 u91 91)⟩,⟨(R u71 Z366 71),Z1919,Z3854,(R (R (R Z5474 u48 48) u91 91) u112 112)⟩,⟨(R u7 Z707 7),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R Z4777 u48 48) u112 112),(R (R (R Z5625 u48 48) u96 96) u112 112)⟩,⟨Z1103,(R u127 Z2862 127),(R Z4987 u96 96),(R (R Z5814 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7586 u52 52),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1753,Z3574,(R Z5242 u96 96)⟩,⟨(R u90 Z486 90),(R u7 Z1996 7),Z3881,(R (R Z5504 u91 91) u124 124)⟩,⟨Z772,(R u57 Z2518 57),(R Z4866 u124 124),(R (R Z5673 u48 48) u112 112)⟩,⟨(R u71 Z1163 71),(R u57 Z3032 57),(R (R (R Z5039 u48 48) u112 112) u120 120),(R (R (R Z5848 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨Z296,(R Z7734 u28 28),Z296,Z296⟩,Z1813,Z3647,(R (R Z5292 u48 48) u112 112)⟩,⟨Z575,Z2141,(R (R (R Z4344 u48 48) u91 91) u112 112),(R (R (R Z5544 u48 48) u93 93) u112 112)⟩,⟨Z909,(R (R Z2660 u113 113) u123 123),(R Z4924 u96 96),(R (R (R Z5736 u48 48) u112 112) u124 124)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z3317,(R (R Z5107 u84 84) u93 93),Z6503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z7059,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1554,Z3412,(R (R (R Z5172 u48 48) u84 84) u112 112)⟩,⟨(R u7 Z336 7),(R Z1869 u108 108),Z3805,(R (R Z5437 u91 91) u96 96)⟩,⟨Z654,(R u44 Z2245 44),(R (R (R Z4666 u48 48) u112 112) u124 124),(R (R Z5596 u96 96) u124 124)⟩,⟨(R (R Z1070 u81 81) u93 93),(R u62 Z2781 62),(R Z4971 u93 93),(R Z5776 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7357 u28 28),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1729,Z3470,(R (R Z5222 u93 93) u96 96)⟩,⟨(R u1 Z392 1),Z1923,Z3861,(R (R Z5485 u91 91) u120 120)⟩,⟨(R u7 Z719 7),(R u62 Z2354 62),(R (R (R Z4819 u48 48) u93 93) u112 112),(R (R (R Z5633 u48 48) u96 96) u112 112)⟩,⟨(R (R Z1124 u94 94) u118 118),Z2888,(R (R Z5005 u48 48) u112 112),(R Z5826 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z7595 u28 28) u52 52),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1757,Z3593,Z5260⟩,⟨Z515,(R u71 Z2016 71),Z4084,(R (R Z5513 u93 93) u96 96)⟩,⟨Z795,Z2602,(R (R Z4885 u48 48) u112 112),(R (R (R Z5690 u48 48) u112 112) u120 120)⟩,⟨(R u71 Z1171 71),(R u62 (R u57 Z3129 57) 62),(R Z5049 u124 124),(R Z5857 u120 120)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z7747 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1817,Z3737,Z5299⟩,⟨Z589,(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R Z4432 u96 96),(R (R (R Z5559 u48 48) u93 93) u112 112)⟩,⟨Z926,Z2695,(R (R Z4930 u48 48) u112 112),(R Z5741 u124 124)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z3333,(R (R Z5117 u84 84) u96 96),(R (R Z6561 u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6804 u52 52),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R (R Z1445 u84 84) u91 91) u96 96) u124 124),Z3352,(R (R (R Z5141 u48 48) u84 84) u112 112)⟩,⟨⟨(R u71 Z324 71),(R (R Z7761 u28 28) u52 52),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u44 Z1827 44),Z3776,(R Z5307 u120 120)⟩,⟨Z599,Z2189,(R (R Z4486 u48 48) u112 112),(R (R (R Z5566 u48 48) u93 93) u112 112)⟩,⟨Z971,Z2726,(R Z4935 u124 124),(R (R Z5750 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7132 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1632 u28 28) u64 64),Z3422,(R (R Z5181 u84 84) u124 124)⟩,⟨(R u7 Z343 7),Z1902,Z3829,(R Z5456 u91 91)⟩,⟨Z678,(R u44 Z2257 44),Z4740,(R (R Z5606 u96 96) u124 124)⟩,⟨Z1078,(R u62 Z2790 62),(R Z4979 u96 96),(R Z5794 u124 124)⟩⟩,⟨⟨⟨Z182,(R (R Z7451 u28 28) u52 52),Z182,Z182⟩,Z1743,Z3521,(R Z5231 u93 93)⟩,⟨(R Z464 u26 26),(R (R Z1974 u110 110) u118 118),Z3873,(R (R (R (R Z5491 u48 48) u91 91) u112 112) u120 120)⟩,⟨(R u71 Z742 71),(R u62 Z2368 62),Z4838,(R (R Z5641 u96 96) u124 124)⟩,⟨(R u7 Z1132 7),(R u57 (R Z2948 u25 25) 57),(R (R Z5022 u48 48) u112 112),(R (R Z5838 u48 48) u112 112)⟩⟩,⟨⟨⟨Z268,(R Z7690 u28 28),Z268,Z268⟩,Z1764,Z3615,(R Z5265 u120 120)⟩,⟨Z548,(R (R Z2080 u112 112) u120 120),(R (R (R Z4162 u48 48) u84 84) u112 112),(R (R (R Z5525 u48 48) u93 93) u112 112)⟩,⟨(R (R Z810 u96 96) u112 112),Z2630,(R Z4904 u84 84),(R Z5723 u124 124)⟩,⟨Z1193,(R u62 Z3192 62),(R (R (R Z5066 u48 48) u84 84) u112 112),(R (R Z5869 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6846 u28 28) u52 52),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1472 u25 25),Z3375,(R Z5149 u84 84)⟩,⟨⟨(R u71 Z329 71),(R Z7825 u52 52),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1847,Z3784,(R (R Z5421 u91 91) u93 93)⟩,⟨Z621,(R u44 Z2198 44),(R (R Z4594 u48 48) u112 112),(R (R (R (R Z5570 u48 48) u93 93) u112 112) u124 124)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z4959 u48 48) u91 91) u112 112),(R (R Z5761 u48 48) u112 112)⟩⟩,⟨⟨⟨Z87,(R Z7238 u28 28),Z87,Z87⟩,(R u65 Z1689 65),Z3441,(R (R Z5208 u91 91) u93 93)⟩,⟨(R u71 Z363 71),Z1909,Z3835,(R (R Z5462 u91 91) u124 124)⟩,⟨(R (R Z702 u94 94) u110 110),Z2318,(R (R (R Z4761 u48 48) u84 84) u112 112),(R (R Z5615 u96 96) u124 124)⟩,⟨Z1087,Z2828,(R (R (R Z4984 u48 48) u96 96) u112 112),(R (R (R Z5799 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z7529 u28 28) u52 52),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1750,Z3530,(R Z5237 u96 96)⟩,⟨(R u90 Z482 90),(R u7 Z1987 7),Z3877,(R (R Z5497 u91 91) u124 124)⟩,⟨(R u71 Z749 71),(R Z2449 u112 112),(R (R Z4852 u48 48) u112 112),(R (R (R Z5650 u96 96) u120 120) u124 124)⟩,⟨(R u7 Z1149 7),(R u57 Z3020 57),(R (R Z5036 u48 48) u112 112),(R (R (R Z5844 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨Z293,(R Z7716 u52 52),Z293,Z293⟩,Z1797,Z3641,(R (R Z5278 u48 48) u112 112)⟩,⟨Z557,(R u57 Z2089 57),(R Z4340 u91 91),(R (R Z5539 u93 93) u120 120)⟩,⟨Z877,Z2645,(R (R (R Z4914 u48 48) u84 84) u112 112),(R (R Z5733 u48 48) u112 112)⟩,⟨(R (R Z1229 u84 84) u96 96),(R u128 (R u127 Z3246 127) 128),(R (R (R (R Z5095 u48 48) u84 84) u91 91) u112 112),Z6407⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6960,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u62 Z1515 62),Z3384,(R (R Z5163 u84 84) u124 124)⟩,⟨(R u71 Z333 71),Z1863,Z3792,(R (R (R Z5429 u91 91) u93 93) u124 124)⟩,⟨(R (R Z651 u73 73) u93 93),(R (R Z2240 u108 108) u123 123),(R (R Z4658 u48 48) u112 112),(R (R Z5582 u93 93) u124 124)⟩,⟨Z1044,(R u62 Z2774 62),(R Z4967 u93 93),(R (R Z5770 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7298,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1712,Z3456,(R (R (R Z5215 u48 48) u91 91) u112 112)⟩,⟨(R u71 Z368 71),Z1920,Z3858,(R Z5476 u91 91)⟩,⟨(R u7 Z710 7),(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z4782 u124 124),(R (R Z5629 u96 96) u120 120)⟩,⟨Z1108,(R u127 Z2865 127),(R (R Z4988 u96 96) u120 120),(R (R Z5818 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7587,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1754,Z3579,(R Z5243 u96 96)⟩,⟨Z493,(R u71 Z2007 71),Z4014,(R (R (R Z5506 u91 91) u120 120) u124 124)⟩,⟨Z779,(R Z2581 u52 52),(R (R Z4869 u48 48) u112 112),(R (R Z5680 u48 48) u112 112)⟩,⟨(R u71 Z1165 71),(R u57 Z3033 57),(R (R (R Z5040 u48 48) u112 112) u124 124),(R (R (R (R Z5850 u48 48) u112 112) u120 120) u124 124)⟩⟩,⟨⟨⟨Z298,(R Z7736 u28 28),Z298,Z298⟩,Z1814,Z3696,(R (R Z5294 u48 48) u112 112)⟩,⟨Z577,Z2145,(R (R Z4364 u91 91) u124 124),(R (R Z5549 u93 93) u124 124)⟩,⟨(R u90 Z910 90),(R (R Z2661 u113 113) u123 123),Z4926,Z5738⟩,⟨(R u90 (R u89 Z1316 89) 90),Z3319,(R (R (R (R Z5108 u48 48) u84 84) u93 93) u112 112),Z6513⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7073,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1600 u91 91) u93 93) u96 96),Z3413,(R (R (R Z5173 u48 48) u84 84) u112 112)⟩,⟨(R u7 Z337 7),(R Z1870 u108 108),Z3806,(R (R Z5438 u91 91) u96 96)⟩,⟨Z656,(R u44 Z2246 44),(R (R (R Z4667 u48 48) u112 112) u124 124),(R Z5600 u96 96)⟩,⟨(R (R Z1074 u81 81) u93 93),(R u62 Z2783 62),(R (R (R Z4972 u48 48) u93 93) u112 112),(R Z5777 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7361 u28 28),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1734,Z3471,(R Z5224 u93 93)⟩,⟨(R u1 Z398 1),Z1924,Z3862,(R (R Z5486 u91 91) u124 124)⟩,⟨(R u7 Z722 7),(R u62 Z2356 62),(R (R Z4824 u93 93) u124 124),(R (R (R Z5634 u48 48) u96 96) u112 112)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z2900 u52 52) u64 64),(R Z5009 u120 120),(R Z5829 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7633 u28 28),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1758,Z3595,(R (R Z5261 u48 48) u112 112)⟩,⟨(R (R Z540 u73 73) u91 91),(R u71 Z2018 71),Z4092,(R (R (R (R Z5514 u48 48) u93 93) u96 96) u112 112)⟩,⟨(R Z805 u96 96),(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z4887 u48 48) u112 112) u124 124),(R (R (R Z5691 u48 48) u112 112) u124 124)⟩,⟨(R u71 Z1172 71),(R u62 (R u57 Z3130 57) 62),(R Z5052 u124 124),(R Z5858 u124 124)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z7749 u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1818,Z3739,(R Z5300 u120 120)⟩,⟨(R Z594 u108 108),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R Z4440 u96 96),(R Z5560 u93 93)⟩,⟨Z940,(R (R (R Z2714 u84 84) u120 120) u124 124),Z4931,(R Z5744 u120 120)⟩,⟨Z1358,Z3335,(R (R Z5119 u84 84) u96 96),(R (R Z6563 u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6816 u52 52),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1461,Z3353,(R Z5142 u84 84)⟩,⟨⟨(R u71 Z325 71),(R Z7762 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u44 Z1829 44),Z3778,(R Z5308 u124 124)⟩,⟨Z605,(R u44 Z2193 44),(R (R Z4526 u48 48) u112 112),(R (R (R Z5567 u48 48) u93 93) u112 112)⟩,⟨Z973,Z2741,(R (R Z4952 u91 91) u93 93),(R (R Z5754 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7136 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1659,Z3424,(R (R Z5185 u84 84) u124 124)⟩,⟨(R u7 Z344 7),Z1903,Z3830,(R (R (R Z5457 u48 48) u91 91) u112 112)⟩,⟨Z680,(R u44 Z2258 44),Z4742,(R (R (R Z5610 u48 48) u96 96) u112 112)⟩,⟨Z1079,(R u62 Z2792 62),(R Z4980 u96 96),(R (R Z5796 u48 48) u112 112)⟩⟩,⟨⟨⟨Z185,(R Z7452 u28 28),Z185,Z185⟩,Z1744,Z3524,(R (R Z5232 u93 93) u120 120)⟩,⟨(R Z466 u26 26),(R (R Z1975 u110 110) u118 118),Z3874,(R (R (R (R Z5492 u48 48) u91 91) u112 112) u124 124)⟩,⟨(R u71 Z745 71),Z2438,(R (R Z4842 u48 48) u112 112),(R (R Z5644 u96 96) u120 120)⟩,⟨(R u7 Z1137 7),(R u62 (R u57 Z2966 57) 62),(R Z5027 u124 124),(R (R Z5839 u48 48) u112 112)⟩⟩,⟨⟨⟨Z269,(R Z7692 u28 28),Z269,Z269⟩,Z1787,Z3616,(R Z5266 u124 124)⟩,⟨(R u44 Z550 44),(R (R Z2081 u112 112) u120 120),(R (R Z4226 u48 48) u112 112),(R Z5534 u93 93)⟩,⟨(R u1 Z823 1),Z2632,(R (R Z4907 u84 84) u93 93),(R (R Z5725 u48 48) u112 112)⟩,⟨Z1195,(R u62 Z3193 62),(R Z5069 u84 84),Z6041⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z6892,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,(R u62 Z1504 62),Z3376,(R (R (R Z5150 u48 48) u84 84) u112 112)⟩,⟨(R u71 Z330 71),Z1848,Z3786,(R (R Z5423 u91 91) u93 93)⟩,⟨Z629,(R (R (R Z2236 u105 105) u108 108) u123 123),(R Z4644 u124 124),(R (R Z5574 u93 93) u120 120)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R Z4963 u91 91) u120 120),(R Z5766 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7252 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z1692 65),Z3445,(R (R Z5209 u91 91) u96 96)⟩,⟨(R u71 Z364 71),Z1911,Z3837,(R (R (R Z5466 u48 48) u91 91) u112 112)⟩,⟨(R (R Z703 u94 94) u110 110),Z2320,(R Z4771 u96 96),(R (R (R Z5618 u48 48) u96 96) u112 112)⟩,⟨Z1098,Z2829,(R Z4985 u96 96),(R (R (R Z5800 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z7572,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1751,Z3534,(R (R (R Z5240 u48 48) u96 96) u112 112)⟩,⟨(R u90 Z483 90),(R u7 Z1990 7),Z3878,(R (R Z5500 u91 91) u120 120)⟩,⟨Z758,(R u57 Z2509 57),(R Z4857 u124 124),(R (R Z5656 u48 48) u112 112)⟩,⟨(R u71 Z1158 71),(R u57 Z3021 57),(R (R Z5037 u48 48) u112 112),(R (R (R Z5845 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨Z294,(R Z7732 u52 52),Z294,Z294⟩,Z1799,Z3642,(R (R Z5285 u48 48) u112 112)⟩,⟨Z573,(R u57 Z2095 57),(R (R (R Z4341 u48 48) u91 91) u112 112),(R (R Z5540 u93 93) u124 124)⟩,⟨(R u90 Z907 90),Z2646,(R (R Z4919 u84 84) u124 124),(R (R Z5734 u48 48) u112 112)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R u128 (R u127 Z3247 127) 128),(R (R Z5097 u84 84) u91 91),(R Z6443 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6992 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u62 Z1516 62),Z3385,(R (R (R Z5165 u48 48) u84 84) u112 112)⟩,⟨Z334,(R Z1865 u108 108),Z3801,(R (R Z5432 u91 91) u96 96)⟩,⟨Z652,(R (R Z2241 u105 105) u123 123),(R (R (R Z4662 u48 48) u112 112) u120 120),(R (R (R Z5584 u93 93) u120 120) u124 124)⟩,⟨Z1046,(R u62 Z2777 62),(R Z4968 u93 93),(R (R (R Z5771 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7343 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1713,Z3458,(R (R Z5219 u91 91) u120 120)⟩,⟨(R u71 Z370 71),Z1921,Z3859,(R (R Z5479 u91 91) u124 124)⟩,⟨(R u7 Z713 7),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z4806 u48 48) u91 91) u112 112),(R (R Z5630 u96 96) u124 124)⟩,⟨Z1114,(R u127 Z2866 127),(R (R Z4989 u96 96) u124 124),(R (R Z5819 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7591 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1755,Z3589,(R (R Z5244 u96 96) u120 120)⟩,⟨Z503,(R u71 Z2010 71),(R (R Z4022 u48 48) u112 112),(R (R Z5509 u93 93) u96 96)⟩,⟨(R Z780 u48 48),(R Z2582 u52 52),(R (R Z4883 u48 48) u112 112),(R (R Z5687 u48 48) u112 112)⟩,⟨(R u71 Z1167 71),(R u57 Z3034 57),(R Z5045 u124 124),(R Z5854 u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z7740 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1815,Z3733,(R (R (R Z5295 u48 48) u112 112) u120 120)⟩,⟨Z578,(R u44 Z2147 44),(R Z4384 u93 93),(R (R (R Z5552 u48 48) u93 93) u112 112)⟩,⟨(R (R Z913 u81 81) u84 84),(R (R Z2663 u113 113) u123 123),Z4927,Z5739⟩,⟨(R u90 (R u89 Z1317 89) 90),Z3321,(R (R Z5111 u84 84) u93 93),(R Z6525 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7118 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1614,Z3415,(R (R (R (R Z5175 u48 48) u84 84) u112 112) u120 120)⟩,⟨(R u7 Z339 7),Z1871,Z3823,(R (R (R Z5440 u91 91) u96 96) u120 120)⟩,⟨Z657,(R u44 Z2250 44),Z4734,(R (R (R Z5601 u48 48) u96 96) u112 112)⟩,⟨(R (R Z1075 u81 81) u93 93),(R u62 Z2786 62),(R Z4975 u93 93),(R Z5781 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z7434 u28 28),Z141,Z141⟩,Z1739,Z3501,(R Z5227 u93 93)⟩,⟨Z440,Z1954,Z3864,(R (R (R Z5488 u48 48) u91 91) u112 112)⟩,⟨(R u71 Z733 71),(R u62 Z2358 62),(R Z4827 u96 96),(R (R (R (R Z5635 u48 48) u96 96) u112 112) u120 120)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z2904 u52 52) u64 64),(R Z5010 u124 124),(R Z5830 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7647 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1759,Z3596,Z5262⟩,⟨(R (R Z545 u73 73) u91 91),Z2042,(R (R Z4096 u48 48) u112 112),(R (R Z5516 u93 93) u96 96)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R (R Z2608 u113 113) u118 118) u122 122),(R Z4896 u124 124),(R (R Z5710 u48 48) u112 112)⟩,⟨(R u71 Z1174 71),(R u62 (R u57 Z3131 57) 62),(R (R Z5054 u120 120) u124 124),(R (R Z5860 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z7752 u28 28) u52 52),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u44 Z1820 44),Z3756,(R Z5301 u124 124)⟩,⟨(R Z595 u108 108),(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z4442 u48 48) u96 96) u112 112),(R Z5561 u93 93)⟩,⟨(R (R (R Z964 u81 81) u84 84) u91 91),(R (R Z2716 u84 84) u124 124),Z4932,(R Z5745 u124 124)⟩,⟨(R (R Z1363 u25 25) u28 28),Z3339,(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),Z6653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6837 u52 52),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1469 u25 25),Z3355,(R (R Z5145 u84 84) u120 120)⟩,⟨⟨(R u71 Z326 71),(R Z7801 u52 52),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u44 Z1833 44),Z3780,(R (R Z5310 u120 120) u124 124)⟩,⟨Z609,(R u44 Z2194 44),(R (R Z4528 u48 48) u112 112),(R (R (R Z5568 u48 48) u93 93) u112 112)⟩,⟨Z976,Z2744,(R Z4955 u91 91),(R Z5758 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7153,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z1663 1),Z3425,(R (R Z5188 u84 84) u124 124)⟩,⟨(R u71 Z361 71),Z1905,Z3832,(R Z5458 u91 91)⟩,⟨(R Z699 u94 94),(R u44 Z2262 44),Z4743,(R Z5611 u96 96)⟩,⟨Z1080,Z2825,(R Z4981 u96 96),(R (R Z5797 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z7499 u52 52),(R Z188 u84 84),(R Z188 u84 84)⟩,Z1746,Z3527,(R (R Z5233 u93 93) u124 124)⟩,⟨(R u90 Z478 90),(R (R Z1976 u110 110) u118 118),Z3875,(R Z5494 u91 91)⟩,⟨(R u71 Z746 71),(R u127 Z2439 127),Z4850,(R (R Z5645 u96 96) u124 124)⟩,⟨(R u7 Z1141 7),(R u62 (R u57 Z2970 57) 62),(R (R Z5029 u48 48) u112 112),(R (R (R Z5840 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨Z290,(R (R Z7695 u28 28) u52 52),Z290,Z290⟩,Z1793,Z3619,(R (R Z5270 u48 48) u112 112)⟩,⟨Z551,(R (R Z2082 u112 112) u120 120),(R Z4245 u124 124),(R (R (R Z5535 u48 48) u93 93) u112 112)⟩,⟨Z864,(R Z2635 u52 52),(R Z4911 u84 84),(R Z5729 u120 120)⟩,⟨Z1197,(R (R u62 Z3194 62) u64 64),(R (R Z5070 u84 84) u120 120),Z6043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6923,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u62 Z1509 62),Z3378,(R (R Z5155 u84 84) u124 124)⟩,⟨(R u71 Z331 71),Z1854,Z3787,(R (R (R (R Z5424 u48 48) u91 91) u93 93) u112 112)⟩,⟨(R (R Z646 u73 73) u93 93),(R (R (R Z2238 u105 105) u108 108) u123 123),(R (R Z4650 u48 48) u112 112),(R (R Z5575 u93 93) u124 124)⟩,⟨Z1023,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R Z4964 u91 91) u124 124),(R (R Z5768 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7255 u28 28) u52 52),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z1698 65),Z3446,(R Z5211 u91 91)⟩,⟨(R u71 Z365 71),Z1914,Z3841,(R (R Z5471 u91 91) u124 124)⟩,⟨(R (R Z704 u94 94) u110 110),Z2336,Z4773,(R (R Z5623 u96 96) u124 124)⟩,⟨Z1100,Z2832,(R Z4986 u96 96),(R Z5809 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7581,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1752,Z3572,(R Z5241 u96 96)⟩,⟨(R u90 Z485 90),(R u7 Z1993 7),Z3879,(R (R Z5501 u91 91) u124 124)⟩,⟨Z770,(R u57 Z2512 57),(R (R Z4861 u48 48) u112 112),(R (R Z5665 u48 48) u112 112)⟩,⟨(R u71 Z1161 71),(R u57 Z3022 57),(R (R Z5038 u48 48) u112 112),(R (R (R Z5847 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨Z295,(R Z7733 u28 28),Z295,Z295⟩,Z1805,Z3645,(R Z5290 u124 124)⟩,⟨Z574,Z2136,(R (R (R Z4342 u48 48) u91 91) u112 112),(R Z5543 u93 93)⟩,⟨(R u90 Z908 90),Z2649,(R Z4923 u93 93),(R (R (R Z5735 u48 48) u112 112) u120 120)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R (R Z5100 u84 84) u91 91) u124 124),(R Z6493 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6996 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u62 Z1520 62),Z3390,(R (R Z5170 u84 84) u124 124)⟩,⟨(R u7 Z335 7),(R Z1868 u108 108),Z3803,(R (R (R (R Z5436 u48 48) u91 91) u96 96) u112 112)⟩,⟨Z653,(R u44 Z2244 44),(R (R (R Z4665 u48 48) u112 112) u124 124),(R (R (R Z5591 u48 48) u96 96) u112 112)⟩,⟨Z1053,(R u62 Z2780 62),(R Z4969 u93 93),(R (R (R Z5772 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7353 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1724,Z3469,(R (R Z5220 u91 91) u124 124)⟩,⟨(R u1 Z389 1),Z1922,Z3860,(R (R (R Z5481 u48 48) u91 91) u112 112)⟩,⟨(R u7 Z716 7),(R (R Z2347 u105 105) u125 125),(R (R Z4811 u91 91) u124 124),(R (R (R Z5632 u48 48) u96 96) u112 112)⟩,⟨(R Z1123 u94 94),(R u127 Z2869 127),(R (R Z4995 u48 48) u112 112),(R (R (R Z5821 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7592 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1756,Z3591,(R (R Z5245 u96 96) u124 124)⟩,⟨Z514,(R u71 Z2012 71),(R Z4072 u96 96),(R (R Z5511 u93 93) u96 96)⟩,⟨Z785,(R Z2586 u52 52),(R (R Z4884 u48 48) u112 112),(R (R Z5689 u48 48) u112 112)⟩,⟨(R u71 Z1169 71),(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z5048 u120 120),(R Z5855 u124 124)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z7743 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1816,Z3735,(R (R (R Z5296 u48 48) u112 112) u124 124)⟩,⟨Z580,(R u44 Z2151 44),(R (R (R Z4396 u48 48) u93 93) u112 112),(R (R Z5557 u93 93) u124 124)⟩,⟨Z917,(R (R Z2665 u113 113) u123 123),Z4929,(R Z5740 u120 120)⟩,⟨(R u90 (R u89 Z1322 89) 90),Z3323,(R (R (R Z5113 u84 84) u93 93) u124 124),(R Z6527 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z7126 u52 52),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1628 u28 28) u64 64),Z3417,(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124)⟩,⟨(R u7 Z340 7),Z1879,Z3827,(R (R (R Z5441 u91 91) u96 96) u124 124)⟩,⟨Z663,(R u44 Z2252 44),(R Z4738 u96 96),(R Z5602 u96 96)⟩,⟨Z1076,(R u62 Z2787 62),(R (R Z4976 u93 93) u120 120),(R Z5784 u124 124)⟩⟩,⟨⟨⟨Z162,(R Z7444 u28 28),Z162,Z162⟩,Z1740,Z3512,(R (R (R Z5228 u48 48) u93 93) u112 112)⟩,⟨(R Z461 u26 26),Z1957,Z3866,(R (R (R Z5489 u48 48) u91 91) u112 112)⟩,⟨(R u71 Z736 71),(R u62 Z2365 62),(R (R (R Z4831 u48 48) u96 96) u112 112),(R (R (R (R Z5636 u48 48) u96 96) u112 112) u124 124)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u57 Z2939 57),(R (R Z5014 u48 48) u112 112),(R Z5833 u124 124)⟩⟩,⟨⟨⟨Z247,(R Z7651 u28 28),Z247,Z247⟩,Z1760,Z3613,Z5263⟩,⟨Z546,(R Z2052 u48 48),Z4108,(R (R (R Z5518 u93 93) u96 96) u120 120)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z2610 u113 113) u122 122),(R Z4899 u124 124),(R Z5715 u124 124)⟩,⟨Z1182,(R u62 Z3181 62),(R (R Z5059 u84 84) u93 93),(R Z5864 u124 124)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7753 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u44 Z1823 44),Z3763,(R Z5304 u120 120)⟩,⟨(R Z596 u108 108),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z4444 u48 48) u96 96) u112 112),(R (R Z5563 u93 93) u120 120)⟩,⟨(R (R (R Z967 u81 81) u84 84) u91 91),(R (R (R Z2717 u84 84) u120 120) u124 124),Z4933,(R Z5747 u120 120)⟩,⟨(R (R Z1364 u25 25) u28 28),Z3341,(R (R (R Z5125 u84 84) u96 96) u124 124),Z6741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15250 ok15250)
