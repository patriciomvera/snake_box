import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s32365 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 90117) (lf 90117)) (node (lf 125906229436549) (lf 8265096202707324796972) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385855918090) (lf 8634103170363527299168) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136905372803303) (lf 7231799293808627335180) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 647185) (lf 3506557) (lf 647185) (lf 647185)) (node (lf 1062946280693907620) (lf 1008923976355545174) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134467) (lf 1130514566540247052) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074449) (lf 8781695096670051434518) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118207768879251) (lf 116558433779736) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120623129) (lf 9150620988537844842550) (lf 8120623129) (lf 8120623129)) (node (lf 16711885015) (lf 1130534359092019232) (lf 16711885015) (lf 16711885015)) (node (lf 1007675) (lf 8781623061066245931070) (lf 1007675) (lf 1007675))) (node (node (lf 121506572230805) (lf 8855274910680699322396) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953868503918561476612) (lf 8265105231896812109908) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7181492323) (lf 1130534363923857512) (lf 7181492323) (lf 7181492323)) (lf 3440925))) (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (node (lf 15637733541) (lf 8486529189186280128556) (lf 15637733541) (lf 15637733541)) (node (lf 1495239061920104516) (lf 8855491123045232099428) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61030076801099) (lf 8560081960708442816524) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1812111379) (lf 8855139800492854706200) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672337) (lf 1117018063994028132) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002017000365523092) (lf 1130512368053829652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811059) (lf 8781623044573571514400) (lf 811059) (lf 811059))) (node (node (lf 5972893719) (lf 8486529178191163850776) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 117660227125306) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388194831515674) (lf 1130517866820010022) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2105593) (lf 8560289160376162697290) (lf 2105593) (lf 2105593))) (node (node (lf 1826971) (lf 123155772080156) (lf 1826971) (lf 1826971)) (node (lf 125908377182341) (lf 8855464092651374805076) (lf 125908377182341) (lf 125908377182341)) (node (lf 55531981545509) (lf 8191029983444245594120) (lf 55531981545509) (lf 55531981545509)) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 3342697) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 918834391621926966) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707800064226900869260) (lf 138004682154094) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726061) (lf 7674755343157132083220) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190509573) (lf 1008905282778824728) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550840499) (lf 8855274924974350483510) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 1130514567211335702) (lf 122610110881991) (lf 122610110881991)) (node (lf 991349) (lf 8560226090190170095654) (lf 991349) (lf 991349))) (node (node (lf 972865490711134344) (lf 8043555121041219354652) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564859) (lf 8855473085556978401338) (lf 1564859) (lf 1564859)) (node (lf 14832738461) (lf 1130514568956166192) (lf 14832738461) (lf 14832738461)) (lf 3514795)) (node (node (lf 15100813469) (lf 918833291573428268) (lf 15100813469) (lf 15100813469)) (node (lf 15637995717) (lf 8412724221582542372950) (lf 15637995717) (lf 15637995717)) (node (lf 61029942616135) (lf 7969759126551875895304) (lf 61029942616135) (lf 61029942616135)) (lf 3440955))) (node (node (node (lf 614411) (lf 3391859) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 1116994974249844794) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 1130534357481406472) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192090855) (lf 8191102048734865047574) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117110136348821) (lf 8412553050711841521688) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309015) (lf 9150548930943806783542) (lf 4228309015) (lf 4228309015)) (node (lf 66526426882133) (lf 1130522264061280282) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130743) (lf 8781695107665167712298) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073885339) (lf 1116991674104348700) (lf 120409073885339) (lf 120409073885339)) (node (lf 13356277955) (lf 8855446073854818779212) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 1130517868967493702) (lf 53332287299617) (lf 53332287299617)) (lf 3293455)) (node (node (lf 1351717) (lf 9150404810258172526636) (lf 1351717) (lf 1351717)) (node (lf 15638077577) (lf 136353804124246) (lf 15638077577) (lf 15638077577)) (node (lf 9076870068535266394278) (lf 5534689831825006821388) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 8043744281021662281772) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314784459) (lf 8634112177562782056544) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712016103) (lf 8559964867118130970636) (lf 16712016103) (lf 16712016103))) (node (node (lf 1140957193) (lf 1474567) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 1117010367412633686) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 1130525561656688652) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 8560262112390119358490) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12282159251) (lf 8634040080386325397528) (lf 12282159251) (lf 12282159251)) (node (lf 20938948632) (lf 128655075131446) (lf 20938948632) (lf 20938948632)) (node (lf 16711885013) (lf 1130507971080994852) (lf 16711885013) (lf 16711885013)) (node (lf 1007677) (lf 8191291225207982391364) (lf 1007677) (lf 1007677))) (node (node (lf 121506572181645) (lf 9150503880653881835548) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295802051) (lf 8855401042256591503444) (lf 14295802051) (lf 14295802051)) (node (lf 15504023779) (lf 7453115184498247565320) (lf 15504023779) (lf 15504023779)) (lf 3211553))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 125355869110316) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082885) (lf 131956697071716) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355992207350703931434) (lf 8191327223218675843084) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 10403094675) (lf 6862963498122637312024) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 15436513382) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 1130525562193559572) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 8560054952304818077732) (lf 2007219) (lf 2007219))) (node (node (lf 2214797321) (lf 8634112137980363456536) (lf 2214797321) (lf 2214797321)) (node (lf 1126002723126591642) (lf 9150566947541339553850) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029609626) (lf 1130500274902138922) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 8781623070961850581072) (lf 3162371) (lf 3162371))) (node (node (lf 999903581619568790) (lf 125354795368476) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 12027664488512300269574) (lf 8855473099850629562452) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13134604253569890156580) (lf 8781343808202534502408) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3178801))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 90068884532267570048622602) (lf 1026920782679015478) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 1130491476527284232) (lf 5436465227) (lf 5436465227)) (node (lf 15906676941) (lf 8191327227616722354196) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108257235091) (lf 1080962876816883736) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388643) (lf 9150503894947532996662) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 1130531059885998102) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007269) (lf 8560289140584953397286) (lf 2007269) (lf 2007269))) (node (node (lf 50029725442067) (lf 8855211860285916020764) (lf 50029725442067) (lf 50029725442067)) (node (lf 17248542881) (lf 9150666026733141884986) (lf 17248542881) (lf 17248542881)) (node (lf 1576312652513886286) (lf 1130534360165761072) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3260681)) (node (node (lf 2885984291) (lf 1026919682630516780) (lf 2885984291) (lf 2885984291)) (node (lf 14027382921) (lf 8634103164865969160278) (lf 14027382921) (lf 14027382921)) (node (lf 108203214782563847118798918) (lf 7674728314962298044424) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211583))) (node (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 1053954475071193164) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948557) (lf 1130488178260787212) (lf 16174948557) (lf 16174948557)) (node (lf 16108085478) (lf 8191210135125922136086) (lf 16108085478) (lf 16108085478))) (node (node (lf 7822230220957885309074) (lf 9150422813661565763608) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015642841239) (lf 9150566945342316298294) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882073) (lf 1130493677161185312) (lf 66526426882073) (lf 66526426882073)) (node (lf 1117028512710705334) (lf 8191291214212866113584) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 981886983818403986) (lf 7896026204447548293148) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 13624729795) (lf 8855464088253328293964) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 1130517869235929162) (lf 123710025179297) (lf 123710025179297)) (lf 3227927)) (node (node (lf 1315106069256880132) (lf 8043618180232095678508) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1044949476048404616) (lf 8855464095949909688410) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076870067985174806694) (lf 6124985642184786214924) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3359067) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 8486484153190006341676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128657491853515) (lf 8855491120846208843872) (lf 128657491853515) (lf 128657491853515)) (node (lf 16712016101) (lf 7969732107153134878732) (lf 16712016101) (lf 16712016101))) (node (node (lf 2214731785) (lf 1080992560946429963) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 1080983769416859738) (lf 3154468903) (lf 3154468903)) (node (lf 102762974708232082422267924) (lf 1130488178797658132) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445818463007429755056) (lf 8560036935707285307424) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1253401) (lf 8634058094784834912280) (lf 1253401) (lf 1253401)) (node (lf 33539064422427) (lf 8043699252721969889338) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272217) (lf 1130531060825522212) (lf 15101272217) (lf 15101272217)) (node (lf 2056429) (lf 8560226107782356140102) (lf 2056429) (lf 2056429))) (node (node (lf 990878240020267148) (lf 8855392004271011168284) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295867589) (lf 119860995244116) (lf 14295867589) (lf 14295867589)) (node (lf 15772475619) (lf 5903624711100845686792) (lf 15772475619) (lf 15772475619)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 96768164659336) (lf 126455380754476) (lf 96768164659336) (lf 96768164659336)) (node (lf 112713566560397) (lf 131956831289446) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234498250) (lf 8781650055176219508748) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 12013723795) (lf 8412490000317058220056) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 16107602032) (lf 16174686381) (lf 16174686381)) (node (lf 65427317907527) (lf 1130491477466808342) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023603) (lf 8560262117887677497380) (lf 2023603) (lf 2023603))) (node (node (lf 84628054144109948558278664) (lf 9150638986443679940632) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1423171021246398492) (lf 8855446063959214129210) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 14832853205) (lf 1130514568553513002) (lf 14832853205) (lf 14832853205)) (node (lf 3227907) (lf 8781650096957661364312) (lf 3227907) (lf 3227907))) (node (node (lf 10625756950164750401552) (lf 8855491083462813499420) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98531217821735768159698950) (lf 9150639019429028773972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108474179749) (lf 6272640657369000624136) (lf 128108474179749) (lf 128108474179749)) (lf 3309873))) (node (node (node (lf 1188959098322862084) (lf 3342703) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129205167038635) (lf 12215287862) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 1130500272620437512) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 6272586621870053474326) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 7822239225953552613400) (lf 86321931657349) (lf 86321931657349)) (node (lf 99517816152213) (lf 8412670160794827784246) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 1130494776270176282) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 8560081977201117233194) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404368996933625331722) (lf 837768497206870044) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 17181425824) (lf 8855392030659290234956) (lf 17181425824) (lf 17181425824)) (node (lf 15101321435) (lf 1130517868430622782) (lf 15101321435) (lf 15101321435)) (lf 3195149)) (node (node (lf 12013838499) (lf 12081004588) (lf 12013838499) (lf 12013838499)) (node (lf 14564335813) (lf 8855473100950141190230) (lf 14564335813) (lf 14564335813)) (node (lf 131407277777063) (lf 8560199052099731406856) (lf 131407277777063) (lf 131407277777063)) (lf 3350935))) (node (node (node (lf 112711552835717) (lf 3506553) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068316686594672508964) (lf 963886880570130516) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5839167571) (lf 1130493675819008012) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 7969885235038023893014) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 112160387203096) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 8855446061760190873654) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769369) (lf 1130507970812559392) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496543863466164312) (lf 8781623053369664536624) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 33537319477275) (lf 8633895967397272535068) (lf 33537319477275) (lf 33537319477275)) (node (lf 15235375299) (lf 8855473095452583051340) (lf 15235375299) (lf 15235375299)) (node (lf 8302034753247350751392) (lf 1130534361910591562) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3490073)) (node (node (lf 125905692565667) (lf 8855274919476792344620) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 9150621008329054142554) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 7231790286609372577804) (lf 66528037642343) (lf 66528037642343)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 119858310889516) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 136354475212896) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081641) (lf 7969759128750899150860) (lf 16712081641) (lf 16712081641))) (node (node (lf 5436088337) (lf 6862891440528599253016) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 1117015864970772576) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 1130496974890811412) (lf 119311307415701) (lf 119311307415701)) (node (lf 974931) (lf 8560172043696106668064) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 8486511163792654336024) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665770) (lf 7896161328929044070458) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909905947) (lf 1130507971215212582) (lf 52232909905947) (lf 52232909905947)) (node (lf 1941725) (lf 8781695123058330501190) (lf 1941725) (lf 1941725))) (node (node (lf 1564833) (lf 8486484144393913319452) (lf 1564833) (lf 1564833)) (node (lf 14295801989) (lf 9150593983432754987092) (lf 14295801989) (lf 14295801989)) (node (lf 15772442787) (lf 6272568599774962565128) (lf 15772442787) (lf 15772442787)) (lf 3260711))) (node (node (node (lf 13221601413) (lf 3457383) (lf 13221601413) (lf 13221601413)) (node (lf 127555161325704) (lf 9150666019036560490540) (lf 127555161325704) (lf 127555161325704)) (node (lf 114912724033677) (lf 136355548954736) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444022773874507946) (lf 8559964871516177481748) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 7748434236364146507923) (lf 94568200896536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 8043618185729653817398) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1130500273559961622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859795) (lf 7969786164642314584102) (lf 1859795) (lf 1859795))) (node (node (lf 119307817394325) (lf 136349643374616) (lf 119307817394325) (lf 119307817394325)) (node (lf 174826577149998) (lf 8855464078357723643962) (lf 174826577149998) (lf 174826577149998)) (node (lf 15101305037) (lf 1130531061228175402) (lf 15101305037) (lf 15101305037)) (lf 3293443)) (node (node (lf 1319065) (lf 131951865233436) (lf 1319065) (lf 1319065)) (node (lf 127008023044291) (lf 136353669906516) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003056068993060733092) (lf 8191102041038283653128) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227961))) (node (node (node (lf 1253513) (lf 3457393) (lf 1253513) (lf 1253513)) (node (lf 128655344107691) (lf 1008908583192756282) (lf 128655344107691) (lf 128655344107691)) (node (lf 7449731143) (lf 1130517864806744072) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897071) (lf 8191075027137100775446) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108257235077) (lf 9150404799263056248856) (lf 117108257235077) (lf 117108257235077)) (node (lf 134152566636692) (lf 116560447045686) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798002144061472918) (lf 1130511268944838682) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 8560262121186212380714) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550643867) (lf 1008905283047260188) (lf 12550643867) (lf 12550643867)) (node (lf 4765294659) (lf 9150548943038434689100) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1130534361105285182) (lf 1843297) (lf 1843297)) (lf 3162383)) (node (node (lf 15235080355) (lf 8043600165833586163756) (lf 15235080355) (lf 15235080355)) (node (lf 14564237449) (lf 9150639020528540401750) (lf 14564237449) (lf 14564237449)) (node (lf 135805726941383) (lf 8781623031379431981064) (lf 135805726941383) (lf 135805726941383)) (lf 3227973))) (node (node (node (lf 112161729912964) (lf 3391869) (lf 112161729912964) (lf 112161729912964)) (node (lf 95119232770189) (lf 1053958873117704276) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 1130507969470382092) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792662138928) (lf 8560262110191096102934) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 84023517546404981246148614) (lf 8486457120597125791768) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107989974220161174) (lf 9150611981338590085174) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136903762043093) (lf 1130517866417356832) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058410180968664) (lf 7969885257028256448574) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10478020867438799962132) (lf 7822257242551085383708) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 55531042021443) (lf 9150639015030982262860) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746396616225063072) (lf 999917872787210328) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3244315)) (node (node (lf 15369347237) (lf 8855355984270085161004) (lf 15369347237) (lf 15369347237)) (node (lf 58829979639883) (lf 9150666044325327929434) (lf 58829979639883) (lf 58829979639883)) (node (lf 1621361844068098150) (lf 7969660049559096819724) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 8412670155297269645356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 8855464099248444571744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145191) (lf 7453160222693544607756) (lf 16175145191) (lf 16175145191))) (node (node (lf 385035) (lf 3539325) (lf 385035) (lf 385035)) (node (lf 1062946280693907596) (lf 1026938374865059926) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134419) (lf 936825696562053132) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 8191120065332397817882) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282175639) (lf 8265105198911463276568) (lf 12282175639) (lf 12282175639)) (node (lf 20938407960) (lf 126456051843126) (lf 20938407960) (lf 20938407960)) (node (lf 14564384921) (lf 1130494776941264932) (lf 14564384921) (lf 14564384921)) (node (lf 2056427) (lf 8560289153779092930622) (lf 2056427) (lf 2056427))) (node (node (lf 88521223348365) (lf 9150422815860589019164) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940561512599404548) (lf 8412679184486756958292) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913024035) (lf 5460866824533992112136) (lf 6913024035) (lf 6913024035)) (lf 3490077))) (node (node (node (lf 106663500726404) (lf 3408225) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879637129) (lf 8634103141776224976940) (lf 11879637129) (lf 11879637129)) (node (lf 1495239061920104460) (lf 9150639028225121796196) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 61030076604459) (lf 7969849200743446724620) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812127763) (lf 9150287705672744402968) (lf 1812127763) (lf 1812127763)) (node (lf 1369121227842879504) (lf 15302295652) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002018649834291348) (lf 1130514567077117972) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 679987) (lf 8560289137286418513952) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 8855464059666025971736) (lf 2214797333) (lf 2214797333)) (node (lf 1126004372998078634) (lf 8265123232001670463546) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245066955) (lf 1130525563401519142) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248952545) (lf 8781695125257353756746) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564823) (lf 8486529180390187106332) (lf 1564823) (lf 1564823)) (node (lf 8412670172895966150788) (lf 9150611997831264501844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 8559964864919107715080) (lf 57731139018789) (lf 57731139018789)) (lf 3244331))) (node (node (node (lf 73735) (lf 3359083) (lf 73735) (lf 73735)) (node (lf 58827831894059) (lf 954863188640956470) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854109071898132620) (lf 1130480481410842632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177957) (lf 8191264177221939052564) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182728842672787832836) (lf 1026919681288339480) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12148170915) (lf 102266795671606) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 1130517865746268182) (lf 135804653084887) (lf 135804653084887)) (node (lf 958565) (lf 8191327237512327004198) (lf 958565) (lf 958565))) (node (node (lf 972865490711117960) (lf 8412490002516081475612) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1564855) (lf 126456320278586) (lf 1564855) (lf 1564855)) (node (lf 1826911) (lf 1130517867491098672) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 15100813465) (lf 954862088592457772) (lf 15100813465) (lf 15100813465)) (node (lf 13356277897) (lf 8855446079352376918102) (lf 13356277897) (lf 13356277897)) (node (lf 61029942616103) (lf 8560054936911655288840) (lf 61029942616103) (lf 61029942616103)) (lf 3506491))) (node (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 33538393350187) (lf 12483723322) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396716465226540220432) (lf 1103463281961631756) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 131957436268774) (lf 8560036930209727168534) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117110136283269) (lf 8486340027006813945880) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691307031) (lf 117659958689846) (lf 3691307031) (lf 3691307031)) (node (lf 48934106603545) (lf 1130525562596212762) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781975) (lf 7969849220534656024624) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 12080873500) (lf 14698111123) (lf 14698111123)) (node (lf 13624713411) (lf 9150593979034708475980) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 1130525565549002822) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326223)) (node (node (lf 55528357404707) (lf 100067101294636) (lf 55528357404707) (lf 55528357404707)) (node (lf 15638143113) (lf 8634085152666482901082) (lf 15638143113) (lf 15638143113)) (node (lf 8781695141208057757862) (lf 5682263784414951669772) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3293511)))) (node (node (node (node (lf 286731) (lf 3408215) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 8265105209906579554348) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314768067) (lf 8855473106447699329120) (lf 129207314768067) (lf 129207314768067)) (node (lf 1908967) (lf 6272586616372495335436) (lf 1908967) (lf 1908967))) (node (node (lf 2214731789) (lf 1474571) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 14362771542) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 1044912087619141644) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818464107210014896) (lf 8560289133987883630618) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 118209782145171) (lf 8855401009271242670104) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 9150666024534118629430) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 1130512369127571492) (lf 14564368537) (lf 14564368537)) (node (lf 958525) (lf 8191327254005001420868) (lf 958525) (lf 958525))) (node (node (lf 720662262378037388) (lf 112160655638556) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369543875) (lf 9150548947436481200212) (lf 15369543875) (lf 15369543875)) (node (lf 15772459235) (lf 7674476113383164837896) (lf 15772459235) (lf 15772459235)) (lf 3244321))) (node (node (node (lf 4630585349) (lf 3375461) (lf 4630585349) (lf 4630585349)) (node (lf 15637815461) (lf 8634112148975479734316) (lf 15637815461) (lf 15637815461)) (node (lf 121510062301387) (lf 136354743648356) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407546245323) (lf 8560262104693537964044) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 12013707411) (lf 7822194189957278826520) (lf 12013707411) (lf 12013707411)) (node (lf 1369155862660497424) (lf 1080992565509881962) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 48934106488855) (lf 1044916485665652756) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 7969786163542802956324) (lf 2056439) (lf 2056439))) (node (node (lf 48930482233353) (lf 8855473066865280729112) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094124077) (lf 119859250413626) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 1130507971483648042) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3187075) (lf 8560289163674697580624) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 8855473069064303984668) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 9150621005030519259220) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134604255219358924836) (lf 7969714090555602108424) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 1035927981933772854) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 1130493675550572552) (lf 5436465223) (lf 5436465223)) (node (lf 15906676909) (lf 8560262109091584475156) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339626131) (lf 1116991673835913240) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 112162400469046) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 1130534358420930582) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007253) (lf 8781650069469870669862) (lf 2007253) (lf 2007253))) (node (node (lf 50031738724379) (lf 9150359765465805717532) (lf 50031738724379) (lf 50031738724379)) (node (lf 17248428193) (lf 131953878499386) (lf 17248428193) (lf 17248428193)) (node (lf 1576312652513853518) (lf 1130511271360757822) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3293449)) (node (node (lf 2886000675) (lf 1035926881885274156) (lf 2886000675) (lf 2886000675)) (node (lf 15638143175) (lf 8855464093750886432854) (lf 15638143175) (lf 15638143175)) (node (lf 108203214782563847118798886) (lf 8560172030501967134728) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244351))) (node (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350181) (lf 1080976072835465292) (lf 33538393350181) (lf 33538393350181)) (node (lf 16175079633) (lf 720652914045222924) (lf 16175079633) (lf 16175079633)) (node (lf 16040935654) (lf 8781505945485701529622) (lf 16040935654) (lf 16040935654))) (node (node (lf 7822230218758660702340) (lf 102264782405656) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 119858981978166) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 1130494776672829472) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 8560226095687728234544) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 8043600157037493141532) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 9150611993433217990732) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961617) (lf 1130522267282505802) (lf 123709890961617) (lf 123709890961617)) (lf 3277079)) (node (node (lf 11611185315) (lf 8412553061706957799468) (lf 11611185315) (lf 11611185315)) (node (lf 1044953874094915720) (lf 9150612001129799385178) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1908841) (lf 6272559594774731063308) (lf 1908841) (lf 1908841)) (lf 3244363)))) (node (node (node (node (lf 548899) (lf 3391835) (lf 548899) (lf 548899)) (node (lf 12282290339) (lf 8634058105779951190060) (lf 12282290339) (lf 12282290339)) (node (lf 1053962173263995074) (lf 128657893703776) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16712016101) (lf 8560027917512914272268) (lf 16712016101) (lf 16712016101))) (node (node (lf 3288473609) (lf 6346382606463792283672) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 14631207002) (lf 4228243499) (lf 4228243499)) (node (lf 12544308434414017740820) (lf 1130491477332590612) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974965) (lf 7674728328156437577760) (lf 974965) (lf 974965))) (node (node (lf 13745439023113) (lf 9150566928849641881624) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576115739) (lf 8633995063081749282874) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711884953) (lf 1130534359360454692) (lf 16711884953) (lf 16711884953)) (node (lf 2056413) (lf 8191327255104513048646) (lf 2056413) (lf 2056413))) (node (node (lf 990879889489035404) (lf 8265105201110486532124) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369609413) (lf 8412724220483030745172) (lf 15369609413) (lf 15369609413)) (node (lf 15504007363) (lf 7969660047360073564168) (lf 15504007363) (lf 15504007363)) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3506533) (lf 10000343173) (lf 10000343173)) (node (lf 127555161342116) (lf 8855491092258906521644) (lf 127555161342116) (lf 127555161342116)) (node (lf 130305886871693) (lf 136354877866086) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234498218) (lf 8781695091172493295628) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 14161207443) (lf 8633850929201975492632) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 16644472952) (lf 16174686381) (lf 16174686381)) (node (lf 52232641372183) (lf 1130493676490096662) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056419) (lf 8781623046772594769956) (lf 2056419) (lf 2056419))) (node (node (lf 88520954929301) (lf 128653061865496) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564735) (lf 123157785346106) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 1130517867088445482) (lf 14832853197) (lf 14832853197)) (node (lf 3252619) (lf 8781695132953935151192) (lf 3252619) (lf 3252619))) (node (node (lf 1297089471455625232) (lf 9150638988642703196188) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14430036163) (lf 128657088397396) (lf 14430036163) (lf 14430036163)) (node (lf 130307497435301) (lf 7305658325498614562824) (lf 130307497435301) (lf 130307497435301)) (lf 3326257))) (node (node (node (lf 1188963496369373188) (lf 3375473) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 129205167022243) (lf 918836590645182522) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 1130507969201946632) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 6125039690877872898070) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516339658901) (lf 8264961083723387158552) (lf 99516339658901) (lf 99516339658901)) (node (lf 134152566751396) (lf 8486457137089800208438) (lf 134152566751396) (lf 134152566751396)) (node (lf 8191327264458147414166) (lf 1130496975293464602) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 7969849217236121141290) (lf 8121147479) (lf 8121147479))) (node (node (lf 10404369013426366930954) (lf 918833290499686428) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 140750240481440) (lf 116561923440716) (lf 140750240481440) (lf 140750240481440)) (node (lf 15101321431) (lf 1130522266477199422) (lf 15101321431) (lf 15101321431)) (lf 3244301)) (node (node (lf 15235063971) (lf 6863008545114027376684) (lf 15235063971) (lf 15235063971)) (node (lf 15638077637) (lf 9150621006130030886998) (lf 15638077637) (lf 15638077637)) (node (lf 128108608413863) (lf 8781587002582412951560) (lf 128108608413863) (lf 128108608413863)) (lf 3547567))) (node (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068316686594672459788) (lf 981901279079645268) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107603027) (lf 1130494775330652172) (lf 6107603027) (lf 6107603027)) (node (lf 62129856716849) (lf 7674755344256643710998) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832447000599) (lf 7896161310237346398232) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 123157516910646) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691900407449987498008) (lf 1130511269347491872) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 9445854497302812360920) (lf 8560289146082511536176) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15944730714125) (lf 8855256896282189807644) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 9150621000632472748108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005191840) (lf 1130525566220091472) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3522841)) (node (node (lf 125906229436579) (lf 9150422824656682041388) (lf 125906229436579) (lf 125906229436579)) (node (lf 50033081294923) (lf 126458467762266) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642341) (lf 7305577262904345001996) (lf 66528037642341) (lf 66528037642341)) (lf 3490125)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (node (lf 126456052375714) (lf 8412724198492798189612) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535388921869) (lf 8855473108646722584676) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974505) (lf 8560054939110678544396) (lf 1974505) (lf 1974505))) (node (node (lf 5436219409) (lf 7822122132363240767512) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 15033860192) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406084) (lf 1130500273425743892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007715) (lf 8560226086891635212320) (lf 1007715) (lf 1007715))) (node (node (lf 48930482233367) (lf 8855446045267516456984) (lf 48930482233367) (lf 48930482233367)) (node (lf 94905178124558541550665754) (lf 8412670162993851039802) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909840411) (lf 1130511269750145062) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153058959936815324) (lf 8560226109981379395658) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1826977) (lf 119857237147676) (lf 1826977) (lf 1826977)) (node (lf 15369543813) (lf 123159530176596) (lf 15369543813) (lf 15369543813)) (node (lf 8634112179769926238370) (lf 7231799291609604079624) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3178857) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 131952938975276) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 137999045009434) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177963) (lf 7674566191972782178324) (lf 16175177963) (lf 16175177963))) (node (node (lf 1220629) (lf 837768496938434584) (lf 1220629) (lf 1220629)) (node (lf 3691405347) (lf 8412553067204515938358) (lf 3691405347) (lf 3691405347)) (node (lf 103367511405016791359471638) (lf 1130507970141470742) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859763) (lf 7969849215037097885734) (lf 1859763) (lf 1859763))) (node (node (lf 720660063086346376) (lf 810742501396021276) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 174826577117230) (lf 9150611983537613340730) (lf 174826577117230) (lf 174826577117230)) (node (lf 15101304989) (lf 1130534359763107882) (lf 15101304989) (lf 15101304989)) (lf 3318163)) (node (node (lf 1843361) (lf 136349911810076) (lf 1843361) (lf 1843361)) (node (lf 126458200121538) (lf 8634058128869695373398) (lf 126458200121538) (lf 126458200121538)) (node (lf 9003074083391570215076) (lf 8560036922513145774088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277113))) (node (node (node (lf 106507) (lf 3482023) (lf 106507) (lf 106507)) (node (lf 1053944578930204834) (lf 1035930180957028410) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449862223) (lf 1130522262853320712) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 8560009908611962896406) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136316053) (lf 100065759117336) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 8265105215404137693238) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1130512368456482842) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 8781623050071129653290) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698127515) (lf 1026919681556774940) (lf 14698127515) (lf 14698127515)) (node (lf 5033730115) (lf 117661435084876) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 1130525565414785092) (lf 53332690018385) (lf 53332690018385)) (lf 3211535)) (node (node (lf 12013887651) (lf 8412535047308448284716) (lf 12013887651) (lf 12013887651)) (node (lf 15637979273) (lf 128657222615126) (lf 15637979273) (lf 15637979273)) (node (lf 135805726941351) (lf 8560289124092278980616) (lf 135805726941351) (lf 135805726941351)) (lf 3162439))) (node (node (node (lf 112161730035853) (lf 3416479) (lf 112161730035853) (lf 112161730035853)) (node (lf 97318390243469) (lf 1080980470881976404) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 882782501033508876) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792661942320) (lf 8781623039076013375510) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10256777044238889312262) (lf 8634031073187070640152) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1107986125593821334) (lf 125356540198966) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441764505) (lf 1130522264463933472) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056315) (lf 8191246185913173721150) (lf 2056315) (lf 2056315))) (node (node (lf 10478020867438799912972) (lf 8412553052910864777244) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 55531042086981) (lf 128656551526476) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 1130525566756962392) (lf 1859683) (lf 1859683)) (lf 3277083)) (node (node (lf 12148056197) (lf 9150503889449974857772) (lf 12148056197) (lf 12148056197)) (node (lf 58829979607107) (lf 131956025983066) (lf 58829979607107) (lf 58829979607107)) (node (lf 132506789404901) (lf 8191020978444014092300) (lf 132506789404901) (lf 132506789404901)) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 9150539918246993887276) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 9150612004428334268512) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175145191) (lf 7674521151578461880332) (lf 16175145191) (lf 16175145191))) (node (node (lf 647215) (lf 3383707) (lf 647215) (lf 647215)) (node (lf 1062944631225090188) (lf 1053959972629332054) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569923) (lf 1130517865075179532) (lf 14698569923) (lf 14698569923)) (node (lf 132507191877809) (lf 8560172040397571784730) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429659287) (lf 8412679151501408124952) (lf 14429659287) (lf 14429659287)) (node (lf 20938948662) (lf 8855491097756464660534) (lf 20938948662) (lf 20938948662)) (node (lf 15101272277) (lf 1130496975964553252) (lf 15101272277) (lf 15101272277)) (node (lf 2056411) (lf 8781650082664010203198) (lf 2056411) (lf 2056411))) (node (node (lf 121506840682645) (lf 102265050841116) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940565911115702276) (lf 8486466160781729382484) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7181459523) (lf 5534653800828964536328) (lf 7181459523) (lf 7181459523)) (lf 3522845))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 15637815463) (lf 8855464070661142249516) (lf 15637815463) (lf 15637815463)) (node (lf 1495237412451287052) (lf 128658162139236) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13355992209000575549514) (lf 8560172032700990390284) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 5570256915) (lf 810742501127585816) (lf 5570256915) (lf 5570256915)) (node (lf 1369155862660497452) (lf 1080990366486626406) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1761367) (lf 1130517865612050452) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 8781695102167609573408) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677893641) (lf 9150611964845915668504) (lf 1677893641) (lf 1677893641)) (node (lf 1126004372998078618) (lf 8634058113476532584506) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029675210) (lf 1130531060959739942) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 8191327260602071187536) (lf 2105585) (lf 2105585))) (node (node (lf 1826967) (lf 8855464061865049227292) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 125358553464916) (lf 1630279) (lf 1630279)) (node (lf 13134604255219359170628) (lf 8781325793804024987656) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3309867))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 963870387895713846) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854107422429315212) (lf 1130485978969063432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 7969930269934786052116) (lf 16175177933) (lf 16175177933))) (node (node (lf 86321931657363) (lf 1035926880543096856) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 8043699250522946633782) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 1130522263792844822) (lf 122610110881943) (lf 122610110881943)) (node (lf 958549) (lf 8560262118987189125158) (lf 958549) (lf 958549))) (node (node (lf 1269787) (lf 8486276978811053899804) (lf 1269787) (lf 1269787)) (node (lf 12819243169) (lf 8855491099955487916090) (lf 12819243169) (lf 12819243169)) (node (lf 53332690034775) (lf 1130525564072607792) (lf 53332690034775) (lf 53332690034775)) (lf 3211529)) (node (node (lf 1335331) (lf 963869287847215148) (lf 1335331) (lf 1335331)) (node (lf 14564335815) (lf 9150593984532266614870) (lf 14564335815) (lf 14564335815)) (node (lf 57731273252903) (lf 7969849198544423469064) (lf 57731273252903) (lf 57731273252903)) (lf 3277117))) (node (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 963882482523619404) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473473078771728) (lf 1130484879725854732) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 131957436268774) (lf 8781397859094644441110) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 6641530511650192507012) (lf 8633913979596758794264) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7986405399) (lf 8486484158687564480566) (lf 7986405399) (lf 7986405399)) (node (lf 66526963769431) (lf 1130531060154433562) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781943) (lf 7969885249331675054128) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 6863008536317934354460) (lf 14698373275) (lf 14698373275)) (node (lf 14161584323) (lf 123158993305676) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 1130531063107223622) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277077)) (node (node (lf 55528357404677) (lf 7822257251347178405932) (lf 55528357404677) (lf 55528357404677)) (node (lf 1044953874766020804) (lf 9150593986731289870426) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 9076843046387410583718) (lf 5903624713299868942348) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342663)))) (node (node (node (node (lf 548875) (lf 3424599) (lf 548875) (lf 548875)) (node (lf 10847144912192639614982) (lf 9150548925446248644652) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119860459299010) (lf 9150621011627589025888) (lf 119860459299010) (lf 119860459299010)) (node (lf 16175145189) (lf 8191075021639542636556) (lf 16175145189) (lf 16175145189))) (node (node (lf 3288473613) (lf 1080989262411497479) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 1008926175378800730) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623812) (lf 1130534357749841932) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8892402629997261095088) (lf 8781650062872800903194) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429905047) (lf 9150548914451132366872) (lf 14429905047) (lf 14429905047)) (node (lf 34638710399003) (lf 131953610063926) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762026649) (lf 1130514568150859812) (lf 136903762026649) (lf 136903762026649)) (node (lf 208915397509180) (lf 8781695121958818873412) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 990879889489084564) (lf 7896161312436369653788) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289283) (lf 117661971955796) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 8781280757807751200776) (lf 15369789635) (lf 15369789635)) (lf 3277089))) (node (node (node (lf 2483134469) (lf 3391845) (lf 2483134469) (lf 2483134469)) (node (lf 15637717129) (lf 8855473077860397006892) (lf 15637717129) (lf 15637717129)) (node (lf 130306155323595) (lf 128658296356966) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407411765419) (lf 8781623033578455236620) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161191059) (lf 7895981166252251250712) (lf 14161191059) (lf 14161191059)) (node (lf 1369155862660481040) (lf 15704948842) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 52232641470535) (lf 1130534358286712852) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023651) (lf 8560081973902582349860) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 9150620972045170425880) (lf 5972959257) (lf 5972959257)) (node (lf 4094124061) (lf 8412724206189379584058) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 1130511270018580522) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 8781695128555888640080) (lf 3195139) (lf 3195139))) (node (node (lf 53328528777241) (lf 9150620974244193681436) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504384708614) (lf 126458065109076) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307497681061) (lf 8191075019440519381000) (lf 130307497681061) (lf 130307497681061)) (lf 3244337))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 1053942380443287606) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 1130494775062216712) (lf 6376005711) (lf 6376005711)) (node (lf 15906480301) (lf 8781623037976501747732) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525670547) (lf 12080840728) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 7896161326730020814902) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 1130491477735243802) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007221) (lf 8781695105466144456742) (lf 2007221) (lf 2007221))) (node (node (lf 50031738707987) (lf 94568469331996) (lf 50031738707987) (lf 50031738707987)) (node (lf 12752126112) (lf 136351925076026) (lf 12752126112) (lf 12752126112)) (node (lf 1576312102422495310) (lf 1130512370872401982) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3326217)) (node (node (lf 11208532131) (lf 1080962878159061036) (lf 11208532131) (lf 11208532131)) (node (lf 14564253833) (lf 125358687682646) (lf 14564253833) (lf 14564253833)) (node (lf 108203214755541699262988326) (lf 8781541966586139164680) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3277119))) (node (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 1117004869854494796) (lf 26941055082509) (lf 26941055082509)) (node (lf 131956429430988) (lf 720652914447876108) (lf 131956429430988) (lf 131956429430988)) (node (lf 1974385) (lf 7453367393773962166294) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957683957892) (lf 8855355973274968883224) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 8412724203990356328502) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 1130496975696117792) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147481) (lf 8191327243009885143088) (lf 8121147481) (lf 8121147481))) (node (node (lf 18143888236565) (lf 8412535038512355262492) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 125358016593996) (lf 15235342531) (lf 15235342531)) (node (lf 123709890961569) (lf 1130525565817438282) (lf 123709890961569) (lf 123709890961569)) (lf 3293463)) (node (node (lf 12148056227) (lf 8486340038001930223660) (lf 12148056227) (lf 12148056227)) (node (lf 1044953874766020744) (lf 125358956118106) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 62129454243941) (lf 6493920523659648335884) (lf 62129454243941) (lf 62129454243941)) (lf 3260747)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 8855419034664868462636) (lf 15503515811) (lf 15503515811)) (node (lf 128657491845314) (lf 9150666047623862812768) (lf 128657491845314) (lf 128657491845314)) (node (lf 1908965) (lf 7231871351402665394188) (lf 1908965) (lf 1908965))) (node (node (lf 5435957257) (lf 810733705034432536) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 1053965470187470944) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486509076) (lf 1130493676355878932) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1007735) (lf 7969876233336327274528) (lf 1007735) (lf 1007735))) (node (node (lf 1677910037) (lf 119856968712216) (lf 1677910037) (lf 1677910037)) (node (lf 34638576050203) (lf 9150503897146556252218) (lf 34638576050203) (lf 34638576050203)) (node (lf 9150593986187843240088) (lf 1130496976098770982) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2105581) (lf 8560262136579375169606) (lf 2105581) (lf 2105581))) (node (node (lf 1319067) (lf 8855401011470265925660) (lf 1319067) (lf 1319067)) (node (lf 13758931077) (lf 8486511196778003169364) (lf 13758931077) (lf 13758931077)) (node (lf 15504007331) (lf 5903633718300100444168) (lf 15504007331) (lf 15504007331)) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (node (lf 127554490237064) (lf 9150638997438796218412) (lf 127554490237064) (lf 127554490237064)) (node (lf 121510062301381) (lf 131957099724906) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 5903633724897170210836) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013756563) (lf 8855211858086892765208) (lf 12013756563) (lf 12013756563)) (node (lf 1974449) (lf 7527109351664846848054) (lf 1974449) (lf 1974449)) (node (lf 65427317907479) (lf 1130494776001740822) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056403) (lf 8781650068370359042084) (lf 2056403) (lf 2056403))) (node (node (lf 119307280507029) (lf 9150666008041444212760) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638576148527) (lf 8486529196882861523002) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853149) (lf 1130522265135022122) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 8781695136252470034526) (lf 3260675) (lf 3260675))) (node (node (lf 10805813401) (lf 128653330300956) (lf 10805813401) (lf 10805813401)) (node (lf 15503777987) (lf 9150666041026793046100) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041039229124) (lf 7453232278088559411208) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178809))) (node (node (node (lf 1188963496839159814) (lf 3408241) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 102266125508770) (lf 954865387664212026) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449731147) (lf 1130512367248523272) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929871) (lf 7305631311597431685142) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117108525703317) (lf 8412535036313332006936) (lf 117108525703317) (lf 117108525703317)) (node (lf 134152566751380) (lf 8855392018564662329398) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571222) (lf 1130500273828397082) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 8560226092389193351210) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404369013426299748362) (lf 954862087518715932) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 17181311136) (lf 8265105227498765598796) (lf 17181311136) (lf 17181311136)) (node (lf 14967070935) (lf 1130525565012131902) (lf 14967070935) (lf 14967070935)) (lf 3260685)) (node (node (lf 11476983971) (lf 7822239236948668891180) (lf 11476983971) (lf 11476983971)) (node (lf 14027366537) (lf 126458199326806) (lf 14027366537) (lf 14027366537)) (node (lf 131407143526599) (lf 8191327221019652587528) (lf 131407143526599) (lf 131407143526599)) (lf 3178821))) (node (node (node (lf 94568470126724) (lf 3219847) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318390292645) (lf 1008922876843917396) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 1130496974353940492) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 8560226081394077073430) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256632912558071889926) (lf 8265096191712208519192) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 855784546461073558) (lf 8486529194683838267446) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509781) (lf 1130512368859136032) (lf 123709622509781) (lf 123709622509781)) (node (lf 1153058410315284712) (lf 8781650074967428808752) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18143888187405) (lf 100066027552796) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 126457528238156) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 1130531063778312272) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3162395)) (node (node (lf 12148121765) (lf 102266124582956) (lf 12148121765) (lf 12148121765)) (node (lf 50032947060803) (lf 9150639022727563657306) (lf 50032947060803) (lf 50032947060803)) (node (lf 1621357445551800420) (lf 7453151215494289850380) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3178833)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 9150593961442522431532) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 9150621013826612281444) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040041) (lf 7674638245168773726220) (lf 2040041) (lf 2040041))) (node (node (lf 1204243) (lf 8264843990133075312664) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1035953270701211748) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 1130507970007253012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007699) (lf 8191327234213792120864) (lf 1007699) (lf 1007699))) (node (node (lf 1677910025) (lf 9150593950447406153752) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124558541550600218) (lf 8043744288718243676218) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696389844703002698) (lf 1130512369261789222) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249018097) (lf 8191327257303536304202) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269911) (lf 8412724189696705167388) (lf 1269911) (lf 1269911)) (node (lf 125908377247941) (lf 8486529211176512684116) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 7674521149379438624776) (lf 1876069) (lf 1876069)) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3228009) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 136350985551916) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898132676) (lf 137999850315814) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726117) (lf 7969714097152671875092) (lf 15906726117) (lf 15906726117))) (node (node (lf 46731190509587) (lf 954862087250280472) (lf 46731190509587) (lf 46731190509587)) (node (lf 3691405331) (lf 8486340043499488362550) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748167) (lf 1130511268676403222) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 8191210143922015158310) (lf 1728691) (lf 1728691))) (node (node (lf 972865490711134356) (lf 6715389547731715719196) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1432179320012849198) (lf 125356808634426) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 14832804045) (lf 1130507971886301232) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 10805813401) (lf 819754099771097132) (lf 10805813401) (lf 10805813401)) (node (lf 14027382981) (lf 8855419057754612645974) (lf 14027382981) (lf 14027382981)) (node (lf 9003074085041038983332) (lf 8781397851398063046664) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309881))) (node (node (node (lf 221195) (lf 3506545) (lf 221195) (lf 221195)) (node (lf 128655344099490) (lf 1053944579466543162) (lf 128655344099490) (lf 128655344099490)) (node (lf 1712209) (lf 1130525561388253192) (lf 1712209) (lf 1712209)) (node (lf 13503521126143398363182) (lf 8191093041535610290198) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 99516339626117) (lf 7822257240352062128152) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691405335) (lf 8486466144289054965814) (lf 3691405335) (lf 3691405335)) (node (lf 1777753) (lf 1130514567479771162) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 8560289142783976652842) (lf 16712130791) (lf 16712130791))) (node (node (lf 102814874558611) (lf 1035926880811532316) (lf 102814874558611) (lf 102814874558611)) (node (lf 6644342851) (lf 9150566957436944203852) (lf 6644342851) (lf 6644342851)) (node (lf 53332690018337) (lf 1130534361507938372) (lf 53332690018337) (lf 53332690018337)) (lf 3244303)) (node (node (lf 15235113123) (lf 8633895976193365557292) (lf 15235113123) (lf 15235113123)) (node (lf 15638143185) (lf 9150666042126304673878) (lf 15638143185) (lf 15638143185)) (node (lf 131407143297191) (lf 8781650052977196253192) (lf 131407143297191) (lf 131407143297191)) (lf 3211591))) (node (node (node (lf 918828892453707908) (lf 3441021) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577741) (lf 1117009267901005908) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 1130511268005314572) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488242360368) (lf 8560289131788860375062) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10256777044238822162438) (lf 8855392002071987912728) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107989974220062870) (lf 8634112154473037873206) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272279) (lf 1130525562998865952) (lf 15101272279) (lf 15101272279)) (node (lf 1007723) (lf 8191327250706466537534) (lf 1007723) (lf 1007723))) (node (node (lf 88521223397525) (lf 8486340029205837201436) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412128261) (lf 9150666036628746534988) (lf 46734412128261) (lf 46734412128261)) (node (lf 6913040483) (lf 1130534362850115672) (lf 6913040483) (lf 6913040483)) (lf 3293467)) (node (node (lf 15369412773) (lf 112161729380396) (lf 15369412773) (lf 15369412773)) (node (lf 99739700883462732043010058) (lf 136354072559706) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257893) (lf 8559955859918876213260) (lf 15638257893) (lf 15638257893)) (lf 3375445))))) (node (node (node (node (node (lf 548869) (lf 3539285) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 116559775957036) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206375243971) (lf 125359358771296) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712016103) (lf 7969669056758351577100) (lf 16712016103) (lf 16712016103))) (node (node (lf 9961593105863934033926) (lf 981879282806915079) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1062946280693858444) (lf 1080981570393604182) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569875) (lf 972854493581082636) (lf 14698569875) (lf 14698569875)) (node (lf 132506789224625) (lf 8191327230915257237530) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118209782161559) (lf 8486466127796380549144) (lf 118209782161559) (lf 118209782161559)) (node (lf 171531867439128) (lf 9150639002936354357302) (lf 171531867439128) (lf 171531867439128)) (node (lf 123709622493337) (lf 1130500274499485732) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056379) (lf 8781695118660283990078) (lf 2056379) (lf 2056379))) (node (node (lf 121506840682637) (lf 8855355975473992138780) (lf 121506840682637) (lf 121506840682637)) (node (lf 13758931139) (lf 8634040113371674230868) (lf 13758931139) (lf 13758931139)) (node (lf 7181459491) (lf 7231754255613330292744) (lf 7181459491) (lf 7181459491)) (lf 3178785))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 15637733513) (lf 9150611975841031946284) (lf 15637733513) (lf 15637733513)) (node (lf 1495239061920055308) (lf 9150666049822886068324) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13355992209000575549482) (lf 8560226075896518934540) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 10134659219) (lf 6715389545532692463640) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 1117019163505655910) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775721031) (lf 972858891627593748) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056437) (lf 7969759141945038684196) (lf 2056437) (lf 2056437))) (node (node (lf 5972893717) (lf 125354526933016) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998013082) (lf 8855419042361449857082) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029675162) (lf 1130534359494672422) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105569) (lf 8560262142076933308496) (lf 2105569) (lf 2105569))) (node (node (lf 1827007) (lf 9150611967044938924060) (lf 1827007) (lf 1827007)) (node (lf 56630687883331) (lf 8634112170965712289876) (lf 56630687883331) (lf 56630687883331)) (node (lf 13134604255219359170596) (lf 6272586614173472079880) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3457325))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1008906384169500726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898083468) (lf 1130488177992351752) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177901) (lf 8191291198819703324692) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516071190675) (lf 1053941279052611608) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550856883) (lf 8486421108292781178934) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 1130525562327777302) (lf 135804250415303) (lf 135804250415303)) (node (lf 2040053) (lf 8781623047872106397734) (lf 2040053) (lf 2040053))) (node (node (lf 32437539397651) (lf 8633850931400998748188) (lf 32437539397651) (lf 32437539397651)) (node (lf 17248542897) (lf 128655343566906) (lf 17248542897) (lf 17248542897)) (node (lf 12913153249393756520526) (lf 1130531061630828592) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3227913)) (node (node (lf 2617548835) (lf 1008905284121002028) (lf 2617548835) (lf 2617548835)) (node (lf 15638077639) (lf 123159664394326) (lf 15638077639) (lf 15638077639)) (node (lf 61029808136231) (lf 7453367386077380771848) (lf 61029808136231) (lf 61029808136231)) (lf 3162431))) (node (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124898341) (lf 1008918478797406284) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101206733) (lf 1130485979237498892) (lf 15101206733) (lf 15101206733)) (node (lf 16108085482) (lf 7969849206241004863510) (lf 16108085482) (lf 16108085482))) (node (node (lf 7822122132367603810436) (lf 8855274908481676066840) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638307581975) (lf 8855419040162426601526) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 1130534358689366042) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577650871) (lf 7969930285327948841008) (lf 16577650871) (lf 16577650871))) (node (node (lf 120409073868947) (lf 7527091322972686172188) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 8486529206778466173004) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401054597152) (lf 1130534361642156102) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162391)) (node (node (lf 1315106069726666786) (lf 7896044227642150830124) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 972891882010476680) (lf 123159932829786) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 9076870068535266164902) (lf 6051198665889813790732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3342681) (lf 286739) (lf 286739)) (node (lf 10847144912193109417990) (lf 117659287601196) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128656552321218) (lf 126458870415456) (lf 128656552321218) (lf 128656552321218)) (node (lf 16175145189) (lf 8560009903114404757516) (lf 16175145189) (lf 16175145189))) (node (node (lf 5435957261) (lf 1080989262411497483) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 1053962171652587610) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486623764) (lf 1130485979774369812) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445818464106941382832) (lf 8781695098869074690074) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 963870386017198226) (lf 117657945423896) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 33539064487979) (lf 136351656640566) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711950553) (lf 1130525563267301412) (lf 16711950553) (lf 16711950553)) (node (lf 2105595) (lf 7969930297422576746566) (lf 2105595) (lf 2105595))) (node (node (lf 990879889489084556) (lf 8265096193911231774748) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377182403) (lf 8634058127770183745620) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 5534689829625983565832) (lf 15369789603) (lf 15369789603)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3424613) (lf 4630814725) (lf 4630814725)) (node (lf 15637815433) (lf 9150620983040286703660) (lf 15637815433) (lf 15637815433)) (node (lf 114912724082829) (lf 9150666050922397696102) (lf 114912724082829) (lf 114912724082829)) (node (lf 129207851638955) (lf 8560289126291302236172) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10403111059) (lf 8264916047727113371672) (lf 10403111059) (lf 10403111059)) (node (lf 1450157) (lf 1117024661063794800) (lf 1450157) (lf 1450157)) (node (lf 52232641470487) (lf 1130488178931875862) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023635) (lf 8191327236412815376420) (lf 2023635) (lf 2023635))) (node (node (lf 5972893705) (lf 126454038577176) (lf 5972893705) (lf 5972893705)) (node (lf 4094009373) (lf 8486511182484352008250) (lf 4094009373) (lf 4094009373)) (node (lf 15101305051) (lf 1130512369530224682) (lf 15101305051) (lf 15101305051)) (node (lf 3219847) (lf 8560289168072744091736) (lf 3219847) (lf 3219847))) (node (node (lf 1297054836503805968) (lf 126454307012636) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12027736550504854511622) (lf 8855491114249139077204) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 130307766132901) (lf 8560009900915381501960) (lf 130307766132901) (lf 130307766132901)) (lf 3260721))) (node (node (node (lf 9739988966106397196292) (lf 3309935) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204227498147) (lf 1080963978207559734) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 1130496974085505032) (lf 7449747535) (lf 7449747535)) (node (lf 8855504637150434525356) (lf 8781695095570539806740) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136283283) (lf 7527091320773662916632) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 8265096208204882935862) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 1130493676758532122) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 7969786166841337839658) (lf 2023543) (lf 2023543))) (node (node (lf 10404224881745549475850) (lf 819754098697355292) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 17181425840) (lf 8265096220299510841420) (lf 17181425840) (lf 17181425840)) (node (lf 123710025195735) (lf 1130514569895690302) (lf 123710025195735) (lf 123710025195735)) (lf 3178765)) (node (node (lf 11476967587) (lf 1116991675178090540) (lf 11476967587) (lf 11476967587)) (node (lf 15637995657) (lf 8634112172065223917654) (lf 15637995657) (lf 15637995657)) (node (lf 131407277777095) (lf 7674755336560062316552) (lf 131407277777095) (lf 131407277777095)) (lf 3309887))) (node (node (node (lf 112710479093893) (lf 3473785) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538393350157) (lf 13691682892) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728595) (lf 1130491476795719692) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 7674728322658879438870) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957885309060) (lf 9150503878454858579992) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802505322663) (lf 8486511180285328752694) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865689) (lf 1130500274231050272) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121032793) (lf 8560262124484747264048) (lf 8121032793) (lf 8121032793))) (node (node (lf 18143888236557) (lf 8486322014807327686684) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 8634112166567665778764) (lf 14161633475) (lf 14161633475)) (node (lf 9445746397716005191888) (lf 1130531063375659082) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3326231)) (node (node (lf 15369281699) (lf 8633913990591875072044) (lf 15369281699) (lf 15369281699)) (node (lf 1044953874766004360) (lf 8634112174264247173210) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 66527500755045) (lf 7010429357724455305228) (lf 66527500755045) (lf 66527500755045)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 9150566939844758159404) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 131956428636256) (lf 1679437) (lf 1679437)) (node (lf 16712081641) (lf 7969741114352389636108) (lf 16712081641) (lf 16712081641))) (node (node (lf 3288604689) (lf 6715317487938654404632) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 1080987067951743072) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237781) (lf 1130494775867523092) (lf 121510599237781) (lf 121510599237781)) (node (lf 974947) (lf 8191237162221244547104) (lf 974947) (lf 974947))) (node (node (lf 18143619768329) (lf 8412724187497681911832) (lf 18143619768329) (lf 18143619768329)) (node (lf 32439015923739) (lf 112162668904506) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 1130500274633703462) (lf 1794139) (lf 1794139)) (node (lf 2105565) (lf 8560289158177139441734) (lf 2105565) (lf 2105565))) (node (node (lf 1319063) (lf 117658213859356) (lf 1319063) (lf 1319063)) (node (lf 15369674949) (lf 8855446078252865290324) (lf 15369674949) (lf 15369674949)) (node (lf 15772442819) (lf 6124994647185017716744) (lf 15772442819) (lf 15772442819)) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3424615) (lf 11074117765) (lf 11074117765)) (node (lf 127555161342088) (lf 128654404042796) (lf 127555161342088) (lf 127555161342088)) (node (lf 130306155323589) (lf 136355146301546) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224435015574619766954) (lf 7969669061156398088212) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 14161240211) (lf 9150359763266782461976) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 7822257256844736544822) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1130496975025029142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056371) (lf 8781695104366632828964) (lf 2056371) (lf 2056371))) (node (node (lf 88520954912905) (lf 131951596797976) (lf 88520954912905) (lf 88520954912905)) (node (lf 1432179320012849198) (lf 8634103149472806371386) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15101305045) (lf 1130525563669954602) (lf 15101305045) (lf 15101305045)) (lf 3285391)) (node (node (lf 1319069) (lf 9150666010240467468316) (lf 1319069) (lf 1319069)) (node (lf 15503909063) (lf 131955623329876) (lf 15503909063) (lf 15503909063)) (node (lf 9003074085041039229092) (lf 7969741112153366380552) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211577))) (node (node (node (lf 1122437) (lf 3441009) (lf 1122437) (lf 1122437)) (node (lf 128654404575394) (lf 963872586918969402) (lf 128654404575394) (lf 128654404575394)) (node (lf 6375989319) (lf 1130514566271811592) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929839) (lf 7969714098252183502870) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516071190661) (lf 8486322012608304431128) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098977826827436180) (lf 9150539923744552026166) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 1130507970409906202) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 8191327239711350259754) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537361555) (lf 963869286773473308) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 8855401037858544992332) (lf 1597507) (lf 1597507)) (node (lf 123160269373654) (lf 1130531062570352702) (lf 123160269373654) (lf 123160269373654)) (lf 3293453)) (node (node (lf 12013854883) (lf 7896026213243641315372) (lf 12013854883) (lf 12013854883)) (node (lf 15638143173) (lf 8855491115348650704982) (lf 15638143173) (lf 15638143173)) (node (lf 131407143526567) (lf 8560262102494514708488) (lf 131407143526567) (lf 131407143526567)) (lf 3195205))) (node (node (node (lf 112160656171140) (lf 3375485) (lf 112160656171140) (lf 112160656171140)) (node (lf 97318390292621) (lf 1026937275353432148) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 1130500272888872972) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662138960) (lf 8191327228716233981974) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10256777027746147745798) (lf 8412670144302153367576) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989974220161190) (lf 8855464076158700388406) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564384981) (lf 1130514567882424352) (lf 14564384981) (lf 14564384981)) (node (lf 1153058410315284696) (lf 8781695110963702595632) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 33537319477269) (lf 7527109337371195686940) (lf 33537319477269) (lf 33537319477269)) (node (lf 46734412128323) (lf 8855491109851092566092) (lf 46734412128323) (lf 46734412128323)) (node (lf 9445746397715736690848) (lf 1130534362313244752) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3195163)) (node (node (lf 11611185285) (lf 8486421102795223040044) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 128657491050586) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361843598311524) (lf 7674512144379207122956) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3211601)))) (node (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 123156845821996) (lf 11208532105) (lf 11208532105)) (node (lf 44535388872717) (lf 126459138850916) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 7969786150348663422988) (lf 1925227) (lf 1925227))) (node (node (lf 1543675923) (lf 8412417942723020161048) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688749) (lf 1080989266974998628) (lf 62125695688749) (lf 62125695688749)) (node (lf 9002984002601856041108) (lf 1130511268542185492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 811091) (lf 8560262115688654241824) (lf 811091) (lf 811091))) (node (node (lf 48929945346057) (lf 123155503644696) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911276715) (lf 8265105217603160948794) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696389844703002650) (lf 1130514568285077542) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249018081) (lf 8560262138778398425162) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564827) (lf 8855446047466539712540) (lf 1564827) (lf 1564827)) (node (lf 117111747289221) (lf 8634103163766457532500) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139264581) (lf 7969669054559328321544) (lf 57731139264581) (lf 57731139264581)) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 58827026571307) (lf 837769598329110582) (lf 58827026571307) (lf 58827026571307)) (node (lf 8117504253868195217548) (lf 138000118751274) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 8191075026037589147668) (lf 15906726093) (lf 15906726093))) (node (node (lf 46731190542357) (lf 963869286505037848) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 8633913996089433210934) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 1130512368188047382) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 7969930279830390702118) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 972861642219094152) (lf 7822194192156302082076) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819325111) (lf 8634112156672061128762) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 1130512369932877872) (lf 14832803997) (lf 14832803997)) (lf 3482023)) (node (node (lf 123705863938201) (lf 837768498280611884) (lf 123705863938201) (lf 123705863938201)) (node (lf 14564253893) (lf 119861129461846) (lf 14564253893) (lf 14564253893)) (node (lf 1892455) (lf 7674611221371986198536) (lf 1892455) (lf 1892455)) (lf 3359035))) (node (node (node (lf 352267) (lf 3359091) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 1080966177230815290) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1130531058946473992) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503516619794991923246) (lf 7969741119849947774998) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108525670533) (lf 7896044216647034552344) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309031) (lf 8855401025763917086774) (lf 4228309031) (lf 4228309031)) (node (lf 53332287348821) (lf 1130517866014703642) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 8781650071668893925418) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407060603027) (lf 1080962877085319196) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 119860458373196) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 1130514570432561222) (lf 53332689952801) (lf 53332689952801)) (lf 3260687)) (node (node (lf 8338730055520019054755) (lf 8855256905078282829868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335753) (lf 131955757547606) (lf 14564335753) (lf 14564335753)) (node (lf 9076870068535266394310) (lf 8781695088973470040072) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227975))) (node (node (node (lf 385041) (lf 3473789) (lf 385041) (lf 385041)) (node (lf 792728653582860428) (lf 14228553812) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 1130512367516958732) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792259289136) (lf 8781650060673777647638) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 100615582834835) (lf 9150539907251877609496) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 8855473083357955145782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 1130531060557086752) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007707) (lf 8560262132181328658494) (lf 1007707) (lf 1007707))) (node (node (lf 86322065875085) (lf 8633913981795782049820) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021381) (lf 136353133035596) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181475939) (lf 1130534363252768862) (lf 7181475939) (lf 7181475939)) (lf 3391773)) (node (node (lf 15369281669) (lf 7896161321232462676012) (lf 15369281669) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 8486529217773582450784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257893) (lf 8781316788803793485836) (lf 15638257893) (lf 15638257893)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p32365 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f2807c8850f7d35962e185c71ac940362598bcea0170b8c57e4fb38e0a1c0c5b8841118fe10bc6b0472b848e1e7c3958fb2a01312a45dd50078e062c22802cd1f0b8e357a801c7050e06334466e85c716e2336a7a6c6a50e1a3d3442f5001806e01d23cac05f008e072c7f382470f2a21d43d04fd19fa21e5a7ffc1c106a93ff60238fe69ff705bc04380691ff31d64439874e9fef00c403a4ff588aa11646af4fcb8fca1cf6043873d0ec51cee3c9879b0e561cec3a187e31f953fce3ae80868e67021c3ac875d0e561ccc3a187df1f973f2c0284ff190ca1f7a7f7c79b103a1f8a7f6c047009234727f5c20b1fd3071412e4fe78396082a7d4c7050e063ea27f2c35f09660ec27f1c5c707553f86382870308aa11646a08b711a7d3f7e311835f0a36100a7eecb711ac53f6e051819f19a53f6666d8b7119b93f5e0518fce8f57013400180f485530aa4043475180ce0a8c3a888750f553f3e7e780869fab21943b44fd38ed23f46432875c9f9f1d7c7b680f49f9b12cc5dd42a98ec20aa43d8c73b0f613f2e00383aa9f93188c6604fc780ba017c6694fc5830628427e1c8730ecd3f060b5816d00ea00d464a4f41808a3d027dfc045005202447dec1171283013404389410e853ee60cc8fae8ef721343bd4fb583320d527d6c7070e063eea11fc7110e0e1c0c11f8fad1f6a3ee41408fbb83aa09727dcc2af047d35760e4805f087210bc6ae8d71005e0d6c00a4fb78b7e0ec27dac23f1f6a0abc6a44fb59a4e08fc12f819f19ce01747db8fb5012e06646804fb793f2069c6bf4fb58516011c5154fad9f5a08fc13c8d3b00be09ec6a48289034e35fc4fc81a3199601140cc8d01012e021c3ac872b0f52097c1514317862e1e4a51aca2b13f228d27d9c7a905453ec643987929f5f1c3c1aa4fad847e0abc38887070e060a0c14387ed839e097211fc199047d1cbe43987da85cb112c02480870eb21d7439587330fea1f7c2308545075108fe1728fab1a76017c68081a70346067c6bf8ccb19ce27e408c8a15014608fc0458091013232346308d77006201e420b842f087235c46ae851b06b605441fe877b109a1fb211fc04500be1c1c381872f010e08f411f8b468e5f028c022872e9f17025c0d7808712821e1a7a0c0a3010e1cbe3ac875b0eba1cac39787330f0e1ddc3b481b102a2151407b4c418e661d1c02a48878ed61cde42687988a3303d402684138ece0c5e439874285cb0b9438288871f5634ec38186b50d56069c0d1819f033235fc6658ce701461cdc6b88b711ace136c2598a0885cb104c5148703146e15fc38389f51f5634ec62086fb034e068c0cf83431afe332c67389e30a36146418b82e50c4a3d047c588469f571c1c38182589f5310bc2084fa78eda072c1048d7d8e761e6a422c87b108932b63cd80870e761d8251ac19b1afd28ce0e5820894570a8c509c08713d31ea44a0c8730eb11cde6738d01142a27e402e87130e0e1c14381851b142627a4121894102a2063c0c687770ef600d403c872f0e6e105c3ad87ed07fa021c1ad80991aba10e46bb4a1582d605b40b78cad191a284601a807493f31c14381845708a627de6b38b711ae1104e209870f0d561a9c37a86110827185420948598cf21cfe39f8858882735f4388870f0d661a9c2da8a3513ee104c1e8868893ef360435387110d6616d435585f113ee0efc2ef44138e0a1c0c5198a1507260e2c20989f893ef1c143818a2b14220e4c1c5841313ed28d635986a70e2216d43828a170e0628d41c9838b1f4d35f66be8fa90c2228f27d4c7110e1e1c1438186b30d561a9c2da86f307260e2c51a8a171f4f27ec209c41307ee35c27d1c7130d6a1a9c7d14fa583fa2da27d1c397093535f66be86ef0c2a36020ecc6cb072214f424d41d783ae076435f47418e8221c27d0c1ab06a93e7e08382fa9f3b052c0bc4f9b81a63e6636682bf05a93e5e2b286c508e22094400848e9f2b034c36382c105a93e4e365847709f614fc06a849c9f231b2c16080db05a9218e36f85010e421bde36386f69033218c35247818f02200643688008ee31d043b846018d8e180436e86f48f87206441487c29f1f1ff4408c88510213e3635288151f1721b44314f898ffa20264428808864f1c1c1928327059a095a7c3c01d003e166a7c2c6db09ce03cc25c4f838c7e14cc204843c9f0321ac43688249eff1b242da8719093507460e881cf06513df61948f7b839e095a7bcc7171eef06641a74f7585a202ac0724b7386d210325b8c36908292da636682d296cf2d9c5b485ed0be62dca5b4cb7d0bde2dc25b3cb6b16d217c45b34f738f2621cc3d443298e0e0ca27b8c8730f8d3dbe3f08f6d909a1daa7b5c2c105a53da636185ab1ecf1c34417886d10f9074e0e881d30d7d3d9636f85569ec71ab435c84d48df31c8437c4f61814e039a7afc539088d3d7628786f89eb71b1c37c4f598e061c1c5a344d990e61fd2269c4d90d5e134a7abcc570a3631727aac3bd09a507ce10081f300453d4e2a0871a9ea31bfc1fb851d1e9f1c344088f4d910a21da7a5c1d504a93d26434882d90f620b27a3c70d0f4e216c43f4f458dfe0fdc2904f438bba3ce27a0c6fd0afe1a9279fcf3f172e13845e14f3f89ca13ac5c44f3d88f611f40114f3b8a16232279cc1d504353cde37f854508ea1472378c6c10de1) (ReplayFast.packedGroup 6 0x1d843b6808720ae03f404a8cc5096633e41e28cf48e6f1c14381870716e2105467a80210966097407e8ced0ed60a4439b8a32a12f35540cc8cfca12b097c122501799c6066c6664c978e0e2b0a3b3c27919d6066c69180f10332346435b86ab05fe40e466887050e061c1c35a87671a2a0c545618b2b0372146c4758d1f01e62dc426d8b208ecf09e4675819b1a4603c40cc8d190d6e1aac17f903919a21c14381870704ba008420a8d1f0a360b845754279a072024408b8279034e1d9c66890171a463ebc84a8d27055e404c381870704b2345414a8f4102d605b40b78c97142231ca84ac703056a199a7d7c1ab1f5d413e12f8a108ecf0b8c08b8091207242843b3909f19aa333c80d90a519a51d9e85081170122010c02e80a320ae413c3b3876b02de21cc42687430ebe1e648569095212d42b602190a2a12b045c048909518e2406c63a90a58522146213cc117012240e402190a504f242848568cd71a7a028c82b904f0ece05ac0b7887318f21d0c027900100523422856d0a504f2045c04882970a3109e685281ab01e240e40d481170122010c6688d190146415c856904f0ed231cc0b5816d10ca325c3e58a1104f23454859c29321630c5419b50a585c6429213cc25f0086418413c8d171a060a3401482a3009a42be80c87aca15b40e4668805d022e024402187030e0e05bc0d790ab0f1a0c544268d150eaa096412f802500cd42ae051805d0ef2053a854d03919ae028c02e81ab01e206a408b809100861c4c382870f0e06013c3a188730e521d9c00a80f706ae129420a85571a9e15e41ad835f1a960efc6a6431d8e061c1c0e281cb06391e2621c80768ef31c143bc877710ca21d43b4878901ee06c60d890a7894a15642ab50a585c23462851c0290099426e012909aa13f045c048903900861c0c0e385190f560a6440e8ce70f36427a850c11701220a2c28c509f841a42762df866aa13705bc03350999a76406c68950978e061fb40e58291010e08447f085bf0cd6352284ac1170122010c3818519009a0a2c1488299000a00a43f6820d20c216fc3358d3aa127010c0275091a0fe357a847c293051234f2846c70308a211546b18d7f2117177433550899afe188c6b650878f1206ba842c043210700ac02750138e0a1c0c8095081853634ea83fc469082141f602187050e0634345b884151a160d5c25983a89f6f1c143818d4f16e210546a6802106ae12cc7db821aa0f712cc590507985c234aa83bc2e11ab141d62af8464a0e71c0c2e8866a9fd31c0c3838a3304123fa4676451980861eac40e879b0412003c0028518a0e33fa469b47ab80861d2c3b687aaa0df116c4fc4fd19fa2083a67fccff0d063402836ccf716e233d2835c08706761d7c42687cca0d333b480d8ce8a0cf41846334d078e0a1c0c229845719822dc465f47a5903a1e923f6c7030e0e341c3f68d28a0cb4194673501b839e406a832c3151a751f6643287d8a0c71d8c1d787e58fa21f92830c7030e0e09dc12c505f8d06199a7fccff9010d1366043846509b21d6282ecd29062a34f282dc38b03e5406e381870704ea096a67dd01b035d331667d8cc499370c540a74c95804a009c64a8c652002326a82cd0190ea5415e05180f4a0ab0c54122505388ea151428f505180be0912827c043012206bc07a8fd59faa1e2a826c76b109a1f841d7504b90ca1f7c1d550498f4a20743ab500184f6400239ec73d0ff5411e3d28015103a1ce2822c70d10d221ec43c4cfb99f632c40958c4499f7047c08d8c48998b331467d811718b504de387813706a104ce387813306a1410e3428666a0830edc26d47418e822012409c87b102521ae436886aa06f1d840434f5999ae067465d4c9186660d423ffc87b0ffd30ee3878350946f10546a7431d84ba34aa11ec23d063a40ea3dfc0470e061c1c51982091fd2334a18ec23d033e408c66a423d847a1c0c1578a36847b3d6411e819f063a1efc4428877065630ec37d870c847b08f481b8c9119ad08f681c823ca07f353c22a8d58a073067c81a423da06e097c66b8fab19a63f1c0d1823d195e0b8c66b8199199a069c67181a3195e1c3c3818cd106aa0ad410e82230cce333c623823f08b63efa18ec31d206f40dc81c503d8056014281dc70f069d40e63818b0920720ccc35b86ab0e1e0bdc10e834ea06f40dc81c83330e1e0d3c10e82df19a140e635b870316d22ab281bc333206b1c3c0ca83509923067435b86ab0e060be4584431d86561a9c35b86ab0df61c0c18d831d057208f45848aad05aa0b4c648819f2067067417c4c9199ae40cc6488c46a067097c387822919aa099463490319f8a0d52648c04319220d14666809102520c0c3de87bb103a21343a58799009a28cc0148cd1043a333a648c25f19aa09941308c69199e00dc35386b70e1e1c0c1aa8fc500ea324416a81bd024a231a817c43900f140b6669862319b93d5e7ab8c46a0571adc35581a305f540a635986ab0e0619ac33386050bc9409e30585e4a04b00140285023853a3ee2809c45708a6404a0bad02302ea31940b68c6882eb05d40b78c90a047324c666817318dd1e7e439879ea0431c143818d3116e234ba80fc7050e0610447d98417004a01a280ec8650f2d406e3c5901990ca1d1a80bc05d033e334280ac117035d404e68f8b711a39404602280871fa6)) (q (ReplayFast.packedGroup 6 0x34442ba8d7516e2406c2af8d6f1a72146c18a8b2284f3345c38182e50cd616fc3df819703461cdc13c80431eb233c418e8d5500ba02446568d1b8e0a1c0c22984571a9e2dc46a64d178e060b9433387bf03461c1c68b829705160a446958cc51a79345e38182e50cce1efc0d187071a320a4c1468d151a2e3316158825885cb1efc0d182e50fdb1fb414c829b1a311fb669382971ab10b9666287bf032e068c39b903900861c0c38387ed1a4e339c6808d591afe27e402e80870eb221cc3a182e51a7609740e78d13025242b2172d03919ce017402189f9010e1d6c43a87a10eee1c1438183150396091412f8a15029e054c00880030a3635c45b884111ace105c7fd8c8d1f520b946bb47ed998a1efc0d1873720721c1438187ed1a4635546718d1b1a6e0c547f1845508b23f767ee8d6c9fc7346c69b81cb2072338c02e80430e0a1c0c043875b0eba21d443287a10fbe092c3118d6d16e210546b183571fc5346e81c8ce300ba010c38287030e0e097401081cf082a343c6b6802908aa341a3f6c7bf032e068c38787ed06a530f628d8d408fdb116c662903900861c143818c3d047a346c7e38cd3205a021c3118b71082a1d7480187ed19b5346e81c804320c231a402d80251a0f021c3ac88730e86014261ec45b198a1efc0cb80430e061c1c02e80870eb21d743af887310ca21343a187df0f2e206c6838d1b187a33ac67b8ced20d2146c12e90ad0a9a00747f48111094a0b6c0874c3d88b63314021805d010e1d7443287df1a0e346c3af884d10361d6443987430e9e1c0c3838c3d1fd6146c698825920c2097c84d8c809fd733143df81970a9215742af8feb1a5e419e69a83c51a653fae81c87130e0a418480d818f133606b40b790ad18e130f622d8cc500860174043875d10ca1f7c6838d1b0ebe213440d875b10ea1fa43df81a30e0a1acc35586fb0e0e0e942f48feb187a346468f851b06be100c595854d17e61604256c313061a12c42568f4c9fd7116c021805d010e1d7443287970e061c1c2e38feb203f1c14698851b17e5346e02187050e061c1c1f8841500420d5c12e8d151fc64082683c45b198a010c02e80870ebe21343e6875d10ca1f7c3ac88730e9e1efc0cb81a30e0a1c0c6838b710822105420b835720ce0d8c22e8fa92172346c85d8c7f02de407a68dc05d1a3631cc015816f00d142ee0218fe2a173010c85c50678e0a1c0c3df81a3032e116c021805d010e1d7c42687cd1a0e10541ab8b710eba21943ef9067217333ac7f18cf4a0cf1efc38187050346116c021805d010e1d7c42687cd1a0e104420b875910e61fd43b38d510abe1182683c7050e061d9c82f8d4e99731c143818707197233c2664c623164933163df819703461cdc81c87050e061c1c0488093011202546668cf119fa34046778c6f19f241847d48ced197333dc18a86230a362c923dfc73704f240e402187030e0e32bc65a8cc700ba1efc6838cc5196e097401090b919960a646648cad012602248338cb899931aac35a85bf0b8e170c65f8cc907760f2c26a50b984f240e46578737198e1c0c3838cc5196e32d412c8d070f7e0174021866b0cce16fc8358cad05160ac465c4cad995a082a662c2790e6e331c6838cb50f7e40e4657805d00861c0c1488cc5199619ac33385bf04161e6c40e8761010e41ae049809519721a146614cc584f232d41488737198e341c81c8caf0e0a1c0c6628cc120bf146c825c62317ed33163df80430e0a1c0c5b88415197e0d5c2e383ab0fc620743cd820a8fdb0d5c82547578e06417a39bc279034a32d43df9039195e01740d38cbb052e066c658809100861c143818757041616fc3f6866b1972332c2e38cbf16e2330422a80870eb21d6c43988750e9e1e8439b8cb7062a188c12547ed8e1e0a741a947bf8e061c1c0e281cb04ba32da3abc1a703361c3c1a981a504f240e46578cb5034e32ec14b879b103a1e5c43287cb0eae1cdc65b8767862a0ce239bd039034a32bc02e819b19620244381870704b2418412f909b18cd09e602186b70d5603c413c8767198a0ccc14b82e705fe1efc39b8f7301121fb40cd906b1fd231bc3cb906110ca33b464bc7cb21611fb619980f1207206a4173829700861c0c3838c97062a427c10481c5038e09743f68d0518ea42de0db90009ee70b9c14b811d0a3128ae382870308aa1164836473784f21d9c66282e701e21adc355833305fe1efc14b8043053a024c7b9873720d628ac6bf506b86661c3c0cd83529457017414b8707145634dc51ac315158528ae38287030e0e097412c802104be105451584551ad91cde021829705ce024c7b987bf00ba40e439b8c97146a116c8354a358e061c1c51a906504be09627b9c7030cd6199c2df866d1ee6083a3dfc29720721efc84fc79710ca1f2c19d4cc5a072331466b82790ece03c435b86ab05fe428484f9096a16b0a2c381866b0cce16fc336820b1ee73dcc1554cc584f2428484b87670e06066485a828b05220a646778ced1a0233147d550b5a07233341718736a14b097467650a18336069c678509f85c6427a430c87b10c21a9284fc31d0146010c3828703213e08243cd881d0eda03f42598d4d16e2353c28d8aeaa13f1c0c383828b05220a6469e8d2b1ab20964662c2b10ccd1cde02180a30e6e33dc229805d01e2012c7f4879b103a) (ReplayFast.packedGroup 6 0x33da19acfc70e0a1c0c38387df0fc22194426875d0ed6021c1498ced19a634cc0cb8463196e105c05184b3082203f469883350a362caa515c04304f23eb481c8fc70e0619ac2df82430e660b9433386850cda2c7c0cd8d37145635ca58fca37008609e47d690391f8e1c0c33585bf04861ccc17286670d0a19b46768cf914570a4c23280870ab21d8c3f28a2a946f010c13c8fad20723f1c381866b0b7e090c39986670cda1c1458f8a3708ca156451587df0fc22194426875d0ed6021c1498cd31a6e06942ab8cb7094a045c05180f69457010c38283af075612941af8557145528de12182e50e06199c342866b0b7e40e413c8fad1f8e28da58fc04304f23eb481c8fc70e0619ac2df82430e660b9433386850cda41d451bcd3305260d4a399c7050e061fe43fd88650fa21f7c3b183ab010e0d5c1af8293082a34c226cc55f09b1090e17287030cce1a1433585bf04f20e9481c8fad1f8e1c4c355870f0e0e1ad4399823d19ae334c66f81990346069c666857509b632bc671855f09660d4c1218b1e8e671c0c33585bf00861ccc3ed8a3719e2065c65d80a309660ebc3f0884d0ed634f608e80f6946f010c0cc81a31962047405184b300aa104c07b47dba142425a399c2e50e06199c342866d0cd616fc02187050e66150c0d387bf1aa2045c0518a3707561f6c3f08873109a1fd43b58465214e03da51bc007002642a2399c7030cd616fc0218733025201543a188730fb60eac1af8a2a8e670b9438186670d0a19b433585bf008628dc0d18d3d01461cca51bc7050e0635442af84650ff221943ef83ab06ae0d7c51b4d3d85ca1c0c33386850cda010c661855f0252119402a90190ff11cce02181171a810b9617287331f7234f26a0c4b3209a03da399c27905ca1c1438787110e061ccc7f08d490cce41cc68b86911a7e114483f8d409a37188c5a34d178e06422a1fdc293062a0044009815507f6092a399d03904f23eb47e382e51a520a4c02180870ebe21343e6903905ca335439982789a23045c4fcc0a305c203d2399cfad1a520ce6149876685cb40e413c8fad1f8e1c3c3888703067219ac33390730b7e1774336869108ba0b941468733032e066c4fc8353207209e47d68fc7051a010c043875b10ea1ddc66d8d631a5e32fc18a80a302aa0aa428d82651f66357a4fcc70f0e221a44382870313f2358c229909093f31c3c38886910e0a1c0c22b845120fe35b2399c2e5051a1c3c38183390cce1c4413c90730d2219ac2ee85bf1f5e40e47d68fc70e0a33d41a9845120fe33da1a9c0430e650b9619c82790e0619ac2ee85bf1f5e40e47d68fc7008642841728ced19e233d467e82890346115c65880870966418a172cfaf21420ce413c87030cd617742df90391f5a3f1c0218197033232ec1728d4d1aaa12cc22b8fcb075d0ce67d7903904f23eb47e380430e0a1c0c7dc82e5067242846788cd71ab234ac6aa81971976028c82f8b22867309e47d68fb905ca3ebc38789f9096a0ce41a944b588aa12d219cd03904f23eb47e38fb905ca010c043875f109a1f340cb83391a2232dc18a8cae9a2340e413c8fad1f8e3ee41728043010e1d7c42687cd05c20cea4fcd03904f23eb47e380431a0241940cb819b199635fc4fc80870ebe21343e69077066d33fe13082a29457010c38287031ada2dc420a8d6306ae0eaa25ac7050e0628ac22d8cfe895f028c28d862102aa153418984b5095e3d3267fc45903363f72672cb711ad92c8e68d80870eba21943ef87050e06353c7db8b7105b635342599010848f09e47d68d2b20723f1c02187050e0600a40e48015048e0d5c3118a3693d33fd46b384511ae11efe6aa81a519751e4e3ac80868eaf3ea46a7473780860152172d08f051a34aa13cc70f0f7e068c0cb83530f7e065c13c8ceb012240e4668805d1a2e010c39b8d232026021c3ac88730fea1c0c17286670cda1a1483a8d2084f3345c38182e50cd616fc3df81970e6e40e4021870704f2338c67e805d012227a43ab8d45216a07140e587928eaf1c0c333866b0e0a1acc35587570d0a17946b98b71089235b24f4c0870eba21943cb87030e0e32b47f390708f27097469b42799a2e1c0c172866b0b7e1efc0cb903900861c143838279199a02442e7873d04ba00840e28415195a018466e473d9f8e334c0e58cac8b9f1c14381845308ae3f6213ccd170e060b9433585bf0cce1efc0cb80430e0a017413c85cf0d0232b4229845720d91a06049809519de1a1467c45cf8e061c1c0e281cb214909e602e8d170e060b9433585bf0cce010c38286b30d561c1c04882790bd617941d28b710b9e071400780050396097481084530a36021c3ac875b0ebe21cc43a884d0e861ddc40d804d02a206b42a445cf8cda32b4105844d08a61e4c6b488730d0a1ea41558d4084f3024402e8d170e060b9433585bf0cce010c13c81c7195a11342e787570d0a35d213cc09100ba09e468b870305ca199c33687bf032e1cdc0218b230b9e1a0404389e90555173e381866b0e0e114c22b85cf216a07140e5825d2041173e6a385cf1a7d1a0681c82e519ca01743df81970ca21c0c3338cff1a2e010c39e868099cb33543ab8ce499ff33fc67746818e060b94333866d0f7e065c39b8b231a8e1a0483a8d4296471c0c333866b0e261c1435986ab0e1e1c1c3ab86850bca))) (q (q (ReplayFast.packedGroup 6 0x1e843bb8113062a0554169c00f048a097c58f411382d601a481c82791f5a3f1c399804304861d3c043875910e61fd43a182e51a6633b40b78c75200200d403b8d05082e00a423081ad009d02960b5903904f23eb47e387330086090c3a780870eb621d43d082e5053a052c0528313022600140148c951a0a31c48278244822701a481c82791f5a3f1c399804304861d3c043875910e61d0c389870f05a615d40d28d49194a32c46498113009d32960b68ca5191d3526034870f0e260b4c2ba81a50ab209e47d690391f8e090c3a787330086021c3ad88750f42052c17280a5062605ac3ac88730fea12b46888ca519f231bc03b841708c1329681c82791f5a3f1c399804304861d3c7de42d384f23eb481c8fc704861d3c3998043010e1d6c43a87a102960b943ae8865014a0c4c0a4816b0ed21c1416981a50aae12946528d491962324c08980f69a9305b43108c8e994b40e413c8fad1f8e34443108c6f19da32946744d11996e319c6598ca5942228ae0e490948c43010c08b80f6862705bc6768ce9039209a412242d385ca090c399903904f23eb47e380430e9e021c034814b014a05240b5875b10ea1e8439683330e261a9c38287110e061ad40d4831302da05bc51580a7095a188425882d309360e3420a802308860714508801504be0d7c1228d3085a7029c35386b705a603b2515c707194a32a42af8b328c431a9c35b80a7026a12b416980e489631c14381841100ee320428d8c88895b09e47d682430e9e1ccc81c8fc7007a00d42448c7c862709e47d682430e9e0ccc39990391f8e1c143818d0119da33f42448cb919e60c361b18414814b087413c4069a07209e47d68fc70e66010c121874f010e1d7c426881b0eb621d43f487770eb221cc3c387050df61c1c0348d43095a34ec61f8d3106be27e46768a2b1a2228dc69b851b08062cac0a8854d0c420c4c18680a509623d32688c75910e61d0c17282791f5a010c0b590011a0a00a402844ad848601a46a1903904f23eb47e3873300861d3c043875b10ea1e8418a8d11048a097c2564d11848640e413c8fad1f8e1ccc021874f010e1d644398743204912b6256824300d2350c18a8b1fa07209e47d68fc70e66010c121874f010e1d6c43a87770eb221cc3a182e5043a014400180250052053c6748fc118e112260218488895b090c0348d43062a40e413c8fad1f8e1ccc021874f010e1d6c43a87e90f421ddc0cb819b095a351c6ad8cc71afe35b41ad80a30c46053c12483ff02d6097c20b806500f63222256c19b032e090c0348d43062a40e413c8fad1f8e1ccc021874f010e1d6c43a8777095a00f401c8d470f13331c6548c89014605cc0a744ad8336065c12180691a860c5481c82791f5a3f1c39980430e9e021c3ad88750f4212b40e2824b21120c546a344ad8336065c12180691a860c546a3824300d2350c18a903904f23eb47e3873300861d3c043875b10ea1ddc2568023013a053c0b587890eba21943b487e90f4235246b68c8906be35d2256c24300d2350c81c82791f5a3f1c39980430e9e021c3ae88650ed21d6c43a87e90f421ddc1d286b30e061c1c35a801b06ae0dcc2568315163e3524688819b1eb1344618a87030e0e34440d28f599a3635b2688c3150e061c1c6888d1b1981344618a903904f23eb47e38043010e1d7443287690eb621d43f487a10eee028c0a7816b0f1234446378cf71aeb188c124806507fd34460218d109a93010c6bf819b034a34046888cca963f0c5458f81971a8f1ad42a186ab074a136c382870716562c8428d84b31981350e13c8fad2072350611e902d19cd2c7e1998b1f02d61e246a0816f197234026a0cc81191a146c696c62308052c7e18a87130e0e053c007824504be2614817818e895b1acc1d280690d6a0dcc00d903904f23eb47e387330086090c3a780870ebe213440d875910e61e1c38286fb0e061c1c69d8cd3187e34c44fc8ced145610e403b816b146e34dc28d8bf70a9a2cac31084ac946f09e47d68a36945709e47d68ced2072334c3898c75031e05bc5158d37146f069480a8cb694571c1428d899a93f3065c0cd8cb71a6e12cc28d854c8e9f0a4c84040698e66090c81c82791f5a3f1c02187050e06104420a84291f52105c0348d3b1a5a0a6c244c381010d01a61ab801b003e1ccc81c82791f5a3f1c0218293010e01a41c08cd918fa0c5401284891ff6065c67944898a860e9435587070d6a136c83d8cbc87031d644398743008640f2034d03904f23eb47e3873300860a4c043875910e61d0c034819b207a356a034d03904f23eb47e3873300860a4c043875910e61f543a1874f0e26063c4fc8cf318de00ac1c08069009e12240ba811101cd27e61498733207209e47d68fc7008627e40d28ce31ab628ac64449f985261ccc81c82791f5a3f1c02189f9197a319c6578a2b80563fea4fcd03904f23eb47e3873300860a4c043875d10ca1da43ac88730e86045c4fc908319b11cce12183a504f23eb481c804308b2115c22589e919ce34ec11f8d7f1aee3ea46ac819b034a323418a8d01199605bc19ac1172155090e1d282e504f2012c38287030cce41cc342824308a2112c6b4841506c60fa2121c24305ca1c0c33386850cda19ac2df903904f23eb47e380430e0a1ccc51b8a2b066a0ebc1d584b306ae0d7c20a8cc1032e) (ReplayFast.packedGroup 6 0x1ec63747df8292052c0b581a505ca40e413c8fad1f8e1c140b6816f0fbe045c31084a50aae15640d947df991e319c8008d108ed705ac67a816d02de328463f9001142228ac6854733a07209e47d68fc70086021c3ae88650ed233b465b811720f2415a2a6c16b00d20b9481c82791f5a3f1c68b8cf5197e34bc6a6816f05260e0663f90011f7e342a19cc06905ca40e413c8fad1f8e010c05284ad067206a4258823f052a021c3ac88730f0e0e042a68cc7202a33f22a6c38104f23eb403480a520720ce40d484b1047e0a5417284ad1f8e1c14381851b0e662dc467b854d19811cce034903904f23eb47e38cf5197e153608b8f40870340e413c8fad1f8e0b9403484ad0086029419c81a9096208fc14a80870eb621d43d087050e0605ac0a5854d0702358a2a6c14b02d640e413c8fad1f8e0b9403484ad0086029419c81a9096208fc14a80870eba21943b487df0eb621d43d087050e06146c2a68b7119ee33040b6816f194632048008a1104be324a2a6c51b0292052c389870f0e0e33d465f8d5f0c4205bc7d9854508ba15d459944b185ca09e403484ad0086345c0a38cf5197e1fe408b8c40867309e41728069095a3eb419c44ad8e0a1c0c256906f1ac6423467244ad8e06199c68b86851ac611346b04339814a068c089829320723f1c02180870ebe21343e68338870333f45b8816d02de35b46548c890c46284412f824886730ce408942438e0a1c0c4fb414780d20b9413c87030cce345c33686851ac633d483a8d6082271c143818d4d1aaa2dc428d8d4e814b408428d8d3680d340e413c8fad1f8e010c121873300d2339c6698113052a021a050c6231a9d01a638284ad028e1c1c59584ad028e15340348043014202940d390a1066a32ea052c4ad0a9a1ccc121903904f23eb47e38043035208fc0528087052a1dac123c0a3196d029605084ad014a028c1c040a1895a15343998243029202840d3876b048d12b62a6806904860e9413c8fad0e0a1aac38186b5035606640cd87db1a5635642588cbb09b612cc6a786230a362eea0a3c1470a9a01a43998243207209e47d68fc7008631c463e808716460e9438286ab0d6a136c0d484ad047d31f62a6903904f23eb47e380430eb21d6c43988750e861ddc0a88003014632c4094804e98e3051c2a680690e66090c81c82791f5a3f1c021814d014a021c3b58b23834e27e669582951ab11dae13c8fad2072010c3828703035208fc14a8ced196e34dc259851b0c4234c43b58415109a0d5c3f083a8814b01a438287590eba21cc43287870ed202942a181a7214206c63df811703621882052c75d10ca1da43ac88730f0e153403480a5202a0e062a687050e06331c28d8cc1082a0e041b18cbc8a9b01a43998243207209e47d68fc7008603c40d187bf1a56356414a80870eb621d43f484b11fbe353a258d03904f23eb47e38733008601a41218d591a560a5404387050e0610541c083631a95051e0348243074a40e413c8fad1f8e010c38286ab0e061ad40a58147096206ac0cb819903361f6c65d84db1a56356425982951776188c59144b18142069c12180a1047e068c1d282791f5a1c1435586b509b6091c256c29505a732dc69b84b3177d091e05081a305ca09e40b580690e6640e47d68fc70086021c3ac875d10e621943a18769014a05bc0b98621096632248008fbf1a1d05ce0218c67025240048518cb2814b010c3ed8cb1096634f2050c16b00d21ccc12182e5207209e47d68fc7008634ac6ac8cf1052a05b40b78087193a31e43ad9001142221d4684825f0e5a1e8412340698e66090c172903904f23eb47e380430e9e021c3ad875d0ebe21d4432884d0eee1e843ef881b022602940cb819b02e601a4256814f05a6003c05080a3048a323c12f821d1f8a32cc1348c66895b066c0cb82791f5a010c3828703062a27e465b8d371a6212cc20a8357075105ce382870716560c5465b8d3709661532034c16b207209e47d68fc70e66010c121874f010e044c052819b032e01a43ae88650fbe1d6c43a87a10eee0b940a582d3095a05cc10e84b10f12097c1228c93039232ca3c4c7130e0a1c44381807500f6006c01c8415087912c635a86ab074a136c383878920f6319a0b9c6b50d560e9426d870700c605cc3c4907b191d12b613c90391f5a3f1c172873304861d3c0218087022602940cb819b05a61224034875d10ca1f7c3ad88750f421c4c38287110e06087463884ad1a2212c4649825f142231f41868442992740e413c8fad1f8e091412481c91a26343c311907c98e3009481c82791f5a3f1c399804304861d3c68342d38d6a1aac1d284db0e0e32dc83d8d368227090c81c87050e06350c20a838106c63362052c069207209e47d68fc70e66010c121874f010e1d7c426881b0eb221cc3c380a505a634cc6768113146e34dc2af854885a7029481c82791f5a3f1c399804304861d3c043875b10ea1e843bb831505a6053a089c0a500d240e413c8fad1f8e1ccc02182430e9e021c3ac88730fea1e1c38287031a6633b451b8d370a36157c6988461082e1042052d03904f23eb47e387330086090c3a780870eb621d43d0877702d60294089817506260c542448155001e02841228c9f04be2c7e01c8074862733b40b68c988227029481c82791f5a3f1c399804304861d3c043875b10ea)) (q (ReplayFast.packedGroup 6 0xc540cb81530146051c03f90391f8e0d7c28d8d7f1912188c09990b71a1d05ce6aa8d5118f2146c3ab41538486319c7d48cc2829334dc63a8d330a363ea469841478d6a01a40cd86ab032e0e9426d8199000e025404982791f5a1c1438187070cce41ac0a3814902e61a1482e81531a8905ce38287071aa235cc18a815389662c720a4c00701261c0c3338069033602240a481518d0a31dc6a28fa91879052603480070e0609e4839819b074a0254044804b0e0a35cc642851b1ad2104421883e8828f34a43428d3280d3001c04a8089012209e47d6804b0e0a1c0c6768c6f19f23ea467b80691a02188c0a48cf5028e0ccc0d187db1962146c08e8911078a05020a3c00701220224637809519f23ea467b82791f5a33b40348d010c461c14381870719e2051c18a835b164a33cc1fa8439162505260038091011231bc04a8cf91f5233dc13c8fad19da01a468086230e0a1aac38186b5074a0d7c0a383330346069c3ed8cb109b6146c7e64147800e02440448c6f012a33e47d48cf704f23eb467680691a02188c0498cef00fe40e47e38cf119720c5467e81a51962028c099821d19d104ce02180290392411c1254069800e024438186810ccd001e13c90390e0a1c0c034800719b62dc468b8d42800f01a4172903904f23eb47e380430292001c0cb8199033606c425680870eb61d7c43a884d0eee1e843f4881b028e345c099815102a6091a099c7030e0a051c5b8817302660e040518155062a412c6a74133999604cc6ac41738e0a1bec3818c3f1a56408465b8d371a76028c0aa8bf7065a12ba0a3ccbf1a5e3534099c0a3062a0552003c14900d240e413c8fad1f8e010c38287030e0e04cc0d381a50362051c00383f316e205cc0a9877710ea1d6c189808682a705440a980a3062a32ea0b9c27900d2069c0d890391f5a3f1c02189f7096a021a003c1470266069c0a480690e0a1c0c3838173000e09145b88313866a40fa122cd6719ea27a4227816f1f65001e0b9814704f201a409981a7036206940a482e520723eb47e380430e0a1c0c04387590eb621cc43a87430eee1e843f4824506262dc41c080a302aa0c546788d4f022e001c6964381997633041fd8d2c8627353418a876a82e7051c13c80690266069c0d881a51f5a27dc399414784f201a409981a7036206947d68d171a5e0fcc6a683150fbd04ce0a48069207209e47d68fc7028e04cc0d881a3047e0a546768cb71fb6045c0b981510eee21d4843417384f23eb4099814700d206c411f829519da068c65b811705ca4084256814920723f1c021870502d60c4c0b78c75200200d45088d0500ee00a420b804d0e8621cc3f384010cae0acc5fd4133828e09e41728069095a052481c8fad1f8e010c3828703010e1d6c43a87770fd204cc0d1823f02e6054400880a3197e32dc5b88d2d198105ce381870507022dc417284b1207209e47d68fc70086021c3ad88750fd21d644398743029205cc6588cf7023a013c69641738e061c145b8816b207209e47d68fc70086021c3ad88750fd21d64439874302920b940b78173022e013c6968c8120023efc686404f8086001e003804e870305ac03482e5207209e47d68fc719ea32fc0b78380896305ac81c82791f5a3f1c6768cb702de31d48008fbf1a0904ce3af884d10361d6c43a87e90f421ddc7e387050e0606a4099815302a2004425883151a9a35645b88d2d1a9d12c63af884d103634bc6768d370a92157c2ae906682db0f1469a41338e0a1c0c0b58133048a0ce46a68cf116e205b40b78d4f193a31e431180350802105c03b43398e0a1c1c19ac315165509166808d59142a0c5412f8155001e0912099c70519da0c4c69b8549035a04cc48a414784f20b9403484ad20723eb47e38043028e12c43fd81a30fa206c43b18086829301a4172903904f23eb47e38043029206640cd81130362029425680870ebe21343e6876684930c5438187071a35090e663851b198105366bf851b0485052603482790e0a1c0c19c81a7034a05240d8814d0a9a0fcc5b88d17207e0c543a3833504911d1e665845519810cd6021833487e706940d38069207209e47d68fc7008633d465f83f30146045c3bc454d9f5a34bc68b89f6836306c414982951a9a345c6ac41b19f5a34ac6978d170e9d05360a48339034a069c034903904f23eb47e380430e0a1c0c043875b10ea1ddc3d083f316e2345c25a814d029e003c051824b1f92332a0a6c339029212d43ae88650ed21d644398787034e150c382814d062a06c467844b58eb221cc3c382791f5a28dc67643f3997e34bc6a680a31935052619c81a50296153404287df0292092625a8d00829309e47d6806913ee02140a5816b05ca40e47e3804302da05bc0a4844f08aa3ecc6608ca31902045c8008a111a1a097c01481c9048a1e8c4328747009d05260b780850292052c381870704862854646844907f20fcc12f827b1aee2c4c1248d131aba1e8c4fcc8650e6127de81084551a751f7e03482e5207209e47d68fc70086345c67a8cbf1a5e045c3b58c410f45153619c81a5034e09e47d6854d0fbe1d3c4fc47df8672069c0d2854d029605ac03482e5207209e47d68fc700861c1438180870eb21d6c3ae887310ea21943c387770f421fa43b487330ed62dc43ef8d01214233dc1fd862307fe092420b806504be) (q (ReplayFast.packedGroup 6 0x5439688750eb61f740438fe501161f6a0a4c06b19761adc35582ff1a3205cc0a38d4d0b8e1acc2f48703201501ae68c8173028e35342e386ab0d6617a4389870501e2065c3df8cf10a361a043118d2b05ca41840b7818f133101a635581730d6617a435b806b1a3e35c4802824902e635c480286ab0d6617a43898705032e01a45f98315029634c44d79061031d01ae03581730fda1aac35985e913d23fb402e87130d6e1c0c3838b3f05fe06c40cd84b1029208ec80d906104b209740c7825f038a05441228d1d196a33ac1898d0306be028c0b7802d011600543a98066848b0b9c65f8cb118ce171c0458cac82a3001c12281511a3a31342e083e11a490546122815107c23592122c7050e0e2af4572814b12dd05460038c55188631242e3816f12dd052635586b30bd21c0c3838247048a0f840a48d1d1a2a349418a862302a112c635586b30bd2001c38987050e0e31846938ccb1ace0f841738d810b8a2af45729065029641840c7896e836305cc38187070f9a12c43b2406b8d5605cc35985e90d6e01ac68f8d71200a06c4124c2ff0e8d06c66b487130e1e065c0d28cf70aea35b42af8c0e80d705cc3f686ab0d6617a435b8b3f05fe01ac0cd81b100c64184488824502920924189414985ce052418a8cb6848b1c0c383874f062a0912123c007189e0c5412349118d561acc2f480070e261c1438887030e0e31846938ccb1ace41941738abf15722af41fb891083631aac35985e913d23fb438987110886063c0d889f91a4231cc675841b02de262a4fcc7110e26110c58e8afd13f106c63838d27199635dc64681b105ce106c18a8ab480d71adc3558b3f05fe05cc35985e91fda1c4c38887030e0e1f343b2906104b209742218a2b04be071403582e1146d2cfe3878b23832e0d423b2c7651a6d06c602e8d7703624264680841b011e00b47fd47578e1e1c443448713088628ac5918b3f0eae0b9c2a68d210cde349259fc9f9200e2c963298b0c9647349c17387051aee06c40a6841b158928560038c6108aa31340238a14963b1c44389844305ce330c6338cbf0836171c5ba4a37a0c208ec4fc8afd062628dc69049f98e0a1c0c4fc8ae495fb171c6b08c7f146f106c56549f995fa0fdc563406b80ba332c6bb81b12132359c051835f005a106c047806b002a1d4e4fc875294571c4438984430e0a090c6618c6708362d7a50ac007189a31646258c43052e00b420d808f13ef3fe403547df800e314c1d281130fbd0ce619c87578a36090c1738d2282931c0c38382e7197e332c3ab814892232ad42e2843d07b63602123c0070e061c1c6268c45048e31823f4c3c308791f9e38280a515d51d3e35986ab1a5e17a43a78b028fbf0f246aa8cf10e261c1438787030aea35442af8be28f9b0c5438187071a3635fc28d83388f47026465647799ad2026467b476b9aa202646784769800e312404c8c588ecf19bc57f47658d661aac69785e90e9e407a399c73305260a4468c47338e6634aa3b1c84d0ec91d6602189408eaf332c3118cb68e8f1d1c660474f9a76171c68a474785ce2c0a399c2971a291bee39787428d0334640a387050d661aac38185e91a9a171c5f746578ce60aaa2a6c70517f512d62a184b48a933f540d944b588ba1c4c38781ab0abe15d43828be689630abc12c44af9fa2021a256c29114651006381904287f70b9c57543f58fba0fce43a87e887031c14381844d08923f7219ac043010e1d64439874300a2001465643139a2a418463942e598f2418469542d3810e3f4c07b42798e0a1c0c20a424785ce09163118abe836334ec8308c8c82e71acc355870302e5054e02e815282e7199c33586830bc905b6173851882a7028c173901082a3170459f41498b8e2cfa0a3c23f1ab1028638180a08267009403540a1937226d432989ae80d335c435986ab0e0e17a48028b42800f1c0c81c80070126022404a806919aa31a466f8fa92086350a034c007012a022404982790e0a1c0c38380690332066c0508fb30266051c0a481511aaa35b46bf83151991054609987050e0e2cac0a48279000e024c04a80a1028e04cc0448fb300d2066c0cc81970e0a1aac38186b5062a32ec6ac8d4f0c46054426a90091aa505460348199000e02540508149062a35441e28d4c829309e40038095014204cc034819b032e3eb43828d2f196e34dc6998149177e12a40b6414984f2001c04a80a11f5a01a40cd81971a6634bc35586b5078a13520a3c7030cce345c69f86851ac104ce0038089012a02847d98069033606640cb82791f5a1aac38386b5022602940a98315026635b40a384d51ad612a459041478142001c04480951f6604cc6b483c51abd04ce0508069033609e4003809301120254099814d1f5a02940cc8113062a065c0a987030e0e146c3118d63028e35ec08f81b911c9051e003809503360f146b941338e06199c68b81511ac10286034819b0332065c0038095011209e47d687050e0e051c0998149066a1ad435583a509b61c143818d55197635646a88c7909663ea40508bba82931ad435583a509b61c1416941338d6a01a40cd86ab032e0e9426d8199000e0254044809304f23eb40a4815302e60c5412281b10a3604cc6a24245848a32247d48d72848b1c1c83d41b19a8e35b2099c2791f5a001c044809500d2066c0a4819902e6) (ReplayFast.packedGroup 6 0x1e0038c6087f7001c62e43f9800e316a1c0c00718ad0cf60038c548673001c628431d800e3132189c00718bd013667d804c85ff21cc3e3833a85cb165c011424990b61e9a123c5010dbe1bca121c28d047f025c15140a585be0292035c05d062a0a5c0e582e700d508f6326843c82e7011c173905680ab024c02a406b84961e8443a806a829b20743e740a5852e011c05241498e2e0d3a09bc2e30a31029618a8a33067a1e5c43287ca810f01a40cf82490e0a1c0c04380a517ed044e0038c4505c63132052c087047a01a40d18149034e0ccc121851b212e348c69b811905220b8c7d39056810f01a40d381a3068a0ccc0438137022602940a68d40822701a41a281a3010e1c1435986ab0e06044a0a6c0310e261c44381840102e6199c1e182b3029902960a480610e060fe428d90971a4634dc0528291039610043358d730b7e1e8a09bc069034605240d383450e0608fc6688ccd19c6334c6a08c690522173c335808b026d08fe3898069068a063c12381a3010e1c1435986ab0e0608fc089c2b5045e199c089423f80d2069c0d183330e261c441fb82430a36425c69180a519120b8c200816f0886259a043c007188a313417180868227178411f81130a9909261578faa848f40ac03441b190e61dd2043c007189a313c1488623010e3182052c0a51a6d05d600f83a280d340d4034414d887a01e20a4c045008e32d2043c061008e001c3818707080231643b48449010e1d744328797029208440e281cb04ba313a0a4c703213901a681d814900d2001c1118c4682930524034903b000e088c6294149a07601a40a6814904460c5400387030e0e315c68d8c60829b01a4003814d0446315a0a6c06918760524111814c82a300841d1414d862a0544003840118b21c4c38287110e0e310c221841b1622066c7ab414980d23eb40038223189d051e1db84d6826f16fc39e41138ca62fca052c6231afd02863af808680d301a481d406b8f9242c2034c0070d6e1aac38187070d6a01a466b8cdd188e33440308047052e01ac6a08ce72036418412c8455199e31a412f802d014227dc047808b19be405c6668543032e0f7c17f8caf19c2135417384a915c502860038c47083a106c66c83d519bd01ae6688297008e337403087030e0e10043358cdf0b7e1124035906104ba31a40e280a480d733742008cdf08921c0c33585bf02e633440038c470d6e1acc35a806b011e02646348ccd006204dc0cb814880d70a5c023873c80d3001c02e806900d6314c68c8047063a02843f68147207e044c17283cf1aae0f242e180a51aa1044e03580a1028e34646a7800718a601a435b86b30d561c0c311811305fe32ec1e785e11aae170c8054113832e06943ef40a18e061c1c3338cc500d6353c2008d5108921c0c33585bf1a320c74023805d0e6602840cd876b19590286399806b01421c0c33585bf0802354468c8d4f000e314c03486b70d661ad40d4811318f200c409b8149830608a405c83b503be008a09bc03108021c4c38883128227112418e804700ba02960478cac814301ac2008d5100d20e940788197034a1efc6788113096901ae03480070d6e1acc355806b0142315c68f8d71167e0bfc66082e7014a0f3c2f08d6f0792170c0a487671ad102963838a34814301ac3f680690e261adc3558b3f05fe02940cd814d203641840c780a10792017400387050e0631346228c611892312c621804705ce1154016816f011625c47fd83f712d502863838703029a097400e801904b2097c38980a50336418480d86ab00d601a402e86a70d661c3c38886b5142a110c1e786890bc216dc1e683c30de6126c0d88713031e02840ba813701cd06c638787110d1235dc6468d8108362d9a0a6c0a50d6e1aac59f82ff00d61fb403482470792091c3818707079e053418a8d1b0e221c4c6938ccb05ce06c20a6cd3b1a2a09242e18d38814b1adc3558b3f05fe01ac03483a50e061c1c052823b2036418412c825f029a0f240038705189a31147ab83fa829b0e9402e86b30d5628541e785e10ead02960a68315067202920a6cd15196e0b9c3f340a58e0a1c0c3838abf1572188c0a6406b80d2017438184010cd6199c2df866d00d6347c0238297014a33041738149039608443cb8865192d05263818707198a34c2052cd69074a065c0d28cf70ef235b41c084d880d71c0c3338707198a1adc3558b3f05fe1c0c33585bf080201a402e80070e261c4439980a503360524124831500d632d46268d2119d60114051803108920264043875b10ea1ddc0a7816b06271fa403b406b83360b7c0e580470e0619ac2df84010e261c14388870700d62afc55c8211087a0fe43cd881d0ec2021c1e187688493066c02e8d3319da345465b84490132011c17384ae848b14442bc41498e261c443838443031e091418a806b04920b9c6908ceb029231ca124c7071962330c0a48c66848b34cc6768d1518ea32dc20d816f05ce259a052c6b70d562cfc17f840100d20e940d48151014906c63f4806a82a31c0c3338401036e0acc3c440a58e261c445158443014a0c54170806a814b1c146998d1518ea029420d82e7158905260b7841b12ed01ae38287030e0e2afc55c83f7156901a602e8fed02e627a43f680691a9e34640a38d4d063a0d7c2e3806b1976028c0a486231a560b9480d8d09005a))))) (q (q (q (ReplayFast.packedGroup 6 0x1032663c265198d332601d80ea998f019c8249050998b177410d4cc38f1a1cb2660cb7116e632fe31f85e8813f027c0518de285a701141694cbd807e008a65dc29303960b9c84f8210997311642e083aa86430c8412a427d84fa01e265bc33f058e0c8a65ac54100e6064a659c5130c6132c60e1853718fd32be26f8f96995b102c2574ca985c2397a652c57d0b4d328e23884df091d32860fa8b68993f034c16a4c9d8712008a64dc0db05a9326629b887e992f14dc24d40ef88fe149a074c0ef002e03a264ac3930b69324e3bf8822991f1ae42da4c8d88f20762644c47909353216390871a990318ec38d4c7f8ae631f60d3835098f31e8c4234c778e3a1c6a63ac6430d2131ce37a8c718e7e19fa637c7890e5931a636f86f698cf14c423c849c98c3070c393857898bf1ffc41685a50d3e123262ec4790941316e30685b498b30b0416a4c578b1607e42db4c558b1619aa629c2bf17c5314637382f8989f1c9415a868a989b0e5c625c477093d31261cb84a2988f07f416c4c45833615ba621c0590285310637a87770c5130fe23b849c987b191415a84689877141424d4bef873a15325f1c6e7020e0be25ddc7270d9a1c6a59fc25106511f0640087c0963b162c25a4b118e4e07041a84afd8a6610242924ae58a6a2ae2562c8230ac52af6373810709f6135255cc1610a4d2ad602c83ee946f205451ac801091d1e1639282b506a91c363c2870c946707d42004a2b83ea210a50ac58f0b1a008a4fcc7670df127de23c852493d314142b7499985660d524bbc58b0b6d25be82286f092d70b04191488380c2016c441496780c2017c440491190d6211a442c2af069d220e22f8422910315fc314487f8e4e1c6a43ec4730a4121ee02387e31fe235f47f9800b041521e6299852a90ef00e403b4875812a02240498e1c90e70eac436c6fb00a1219629d819290bf00ac1d5885b8df6424a428c03100ed213e34286648aef0b8407a45718aee1c5c2b8484d85ce03d22ecc4a901f90b962cc82e48bab007c05580ad077617542ec86be90970db41b586be862f0c5c105417385ce05cc4438208909300a40294843857e2da21a5c34b0e35210631f85bc907f162c2da483d8112009484948398a2e055241bc53d0e351d463a88066906b0d1c38d483181ce03bc0558b68905f19a433385910b7920a627b847703b1209e2b0846090370d641d443198e861cda026c02502de0132178c81b06310ba617882e90d7d207e2c885e48ff71fec25647998e721e6240ec2e30c6d206e80786f8903312cc07e480f819607b401147638f620aaa35ac7630d6920361b083ba83a7074c10148058b8a0d641d547fb8f321ce418147f388d61a42234c4690d211fc631f871a8fdf007405882d504051fb617187e9895a221c31b47e79f8618da3a8c755035f1cd40d7472b84ca0a2402f8751000a1caa3efc12521250d9e209909286cb0d9c1b286be8fb7424c20986368faf0d2438d47d38e5a1e342b142fd822e18da17ac2f50d620bf23e8c20f0f9f3fbc1d547cd8dde0c1a02ac04300a91cae144872a8ea3016c3a847c980b627da3e3c04719591cee024873a8f8b017c82a47bf851a0aaa0a9c29702a5180639286008267016c099479585221e523dec6c71eb90146021805080a7010c02946298dfa18a2313c6fd0c4d189637e86248a3b1bfc28e45a98d8616a20a7c05d029d0826023820882ab01740aa43ad80920eb21d5c0490755019e02d806687ff01841ff43a980920ea21d8c04907610ebe02483ae841b011c1064211808e0842105c0470415083e023820e81fb011407e40f7808a03da07cc04501f103ee02280fa87fb01841fe442188be1082248c6c509211256362849489271b14249448f8d8a123a125c05f0495100e030840286331c0418c45218dfe148228fc6ff0a3d0c6e380831a891b1b1424645ab8d8616aa2d2c6c30b49169e36185a6848f1b1c12347bb90da20623dcc86d106d1e9e436880c8f4721b4417472990f61ca23d0c87b0fdd1dfe43d877e8d4f2194353479b90ca20f23cbc8650f711e4e43987928c7321cc31c478f90e6212a3c2c7d30f091dce3e987728f1b20a44134789905220123c1c8290fe51de641487828eef216c424477590b620e23b5c85b0fe11da642d88308d4b22143524767910a210a3b2c88510691d863e888508ebf1f44420475d8fa2207a3adc7d1101d1d5e3e887fa8ea72074427474f903a20fa3a3c81d0f790cc642683308e7b213440d4739909a1eea39ac84d0f191a0643a86808e6721d43eb473190ea1e3a386c8830e191cb6440870c8e5321e438646f990ee1c3237ac87f0e191bce43e870c8d4b217c35243318f8a0cc200ac73900291ad639a80148d4f1cc400a46818e5a005231cc729002901360488043009912b602384ac8c6f028c07ac04501e918d637f90528c6700ec7ba46318d8e1be22dbc6c90b6d0b5e36682d68bd31c0c31943258e0e0c922e7c6c70de51276365849c8a4f1c1429345bd8e0618da294c7050a5114ae382852a8a4b1c1429245b58d9216d22ddc6c90b7916e636485b88a9b1b242dd44a38d96128a24fc6cb093d126e365849a89431b2c250452d8e0618d228cc7030c7112d6381863085ab1b3416a42d98d9a0b62258c6c70de90c8e3838322895f1c14296408787e2021a200c6cd1ed5) (ReplayFast.packedGroup 6 0x3e04378502f8a7a0e440ec84a10a160392562c813158940b666481909acb3594554502b8902008a429c76710a540960c8818f036a03aa80fc615203d40863c48832a03f09740eec1dd039e16da80dc4830045405e2f88d64a02b0e4c69b4f8f9e6e3e3c65150138e1a05ea807c57d0bda33ea805c1f90b75402615781f9050d34ee0798d3aa00f120c35f4cd588e621f47c7848c98ef029c17d448b89163352598c6c718ed0ace39282b2965f2cc47f38b2e990b1b1c64250058ca62eb2423c7bb108e18a2801c6f10da62a2a7fec6bd1ff70d041924ff988ce15d27fac6c10d8a29f27f6c5890bfa16da749c95f065a297a63ccc790b4d392643486f09c8b0abc1434e3f8d86310271ec60b0bc50ace159834e9c770f741e285e291e713944794c418dfa310266ace3d1c8a157c7244c418afe3102245c4dd1c76156c2b08cd5091638fa71dce3b1e1215747494feb8daa294252ec7010dfa29727cec4eb09be2a22723c6fd155938ee2458e470aba38ea150c2890541019e1468066901f07ec40747ef814e1fba027c095009d195e04d865699af011c66b454b889a152a0b9c29702e51cae046872a8fbf0cb47ce4027804e1f7a71bc6411c6d355e2998d569ac71b2c6b14cdd88b23372680c4711a011fce39187f288d3191423447bf812e1efa7f4c53718753f6e2988fda93331c944cc4fe78bda329255cc53515711ef638f87bc963b18f458e4d1f8e3e347a7f2c03704053f8e2e3873a8d1b186c3464fe182c2149c35e83289fbf01e47eec01904ad35760e08d5c9fb705847d4476b8dea1dac2114fd9858e0bda7eac29d06a93f4e27b849a9fa3126c35785ce9f9b1aec2f24fcb8b1618f42db4ccb999617a27e4c1171c013f1e16083249f830d641d648738c5a199239dc8730e753efe08e80529f7b00ec0764b21932e0cb45904b358be617c459a4fb786f616a27d9c32f139d3ebe29b849c9f5b1b5c3698c329b1f049c6c748ed924623b41bd88fc9f5732942d3857f16dd35262d58d490cf108260e3829704113ea623c85269f4f16540114f978c5a336a7c4c1d504ad3dd6094809121253dae01785a307053d7631f8597080e12d27acc1cd043538de12882809b27364c08e8e369eaf138c27384e917311d562e387549e8315040c94f0b8a7a1282661c47309191d4666185668117022c3a84ebd896603da74bc5b51d2b1ae42504e6f838e0822735c2911ff9362e6e7841d1b1539a635288669ccb16242db4e358d721ab426b4e1d8d9a3d4a702c57d0b49380614b816c8bcf1c946b345e38bce1ab42f14025804a25026cac409096936461af83fc90e7004c00288729b0300ac84983830e661d126bfc6df1a8935de238848c90bf0d6442f4d758c3a18c26b9c1211b2935c608c8d8e9adf365408a8d90998f04a4092811d1c692086108888701f91f763708d448e631cc47c247c58b121792398c809104107a60e387dd0e6207a2027c7490fc2013c1d4462f8c5a18bc2ef4137823a04da39dc73b04151e9612e82c706491df629a81928ef7071c3aac2990415053e1b1840c80cf0c541328067029e000c0078cc680cf1df43bd87a50eaa1f140028066998f0a246634d6d814603f26b5c045206d1e56240876186e21afa347c03d074612641f6468d8d1a1c5434742a18b8e018431181cb0f8e082c3ca879d05421d8432d4d698dea1ddc31248d78eee205a44bc8a700ca225a46ac8d70bde2352249c065065e124a6b3c7070e35359636886f09ac711dc37386be9ac30eec1f54d5f8afe16926aec53b0ae935561978d549ab71c646acc18f031a00d403c4d578812111269bc5891a6d355603284278dea1dac2134d538dce13426a8c57f10561d9c3124d4f8ca616043124d4d87160e6c011449382f61e042494175802e05d26a5c29d0cf135263d188569a8f1b746a2c7210961350e0fa827e8def1c8428686f6862f0c5c0284d4180b208e269fc5451a5134f60e183509a7739ac16f8e649a7302fc6814d378bfa16d269ac6d90b023d32699c185069534c66988e0508323802698c41b083a39ba697ce6905c63af2696c72106a134ae1ed849a9a5303cc72c81291b41349e22f87d29a431c846904d2599861592691cc6f1945348630e84b098d314046344d1f89fe31a268ec1c306a9346e1bd85a49a331e242464d1787ee3cda68ac0590c16140c1db83ea9a271c043964d1180b20502687c53709ea30fa686c57f0b4d342e1fb851c9a1313b4682c473091d340e23884e3091d340636d80f309c602fc25c8f89091d33f637a873f0ced216642c86f499f71bd43b485a499f31ddc31349f993f2189a178c70106560bc267bc717164533d6114835499e7070c6214cf18e8e1d2a677c47f0a5504ce012909320b204ca676c1bd06a11d063a0848e99d70abc1aa4a35946a1bca674cc6f0919339e36086f110d2339641687290d36169a671c03900f10bc612082f083b7076c0ee86be99c33cdc27285450807204c4118564876311441af83b107ea100a66fc45506be171c1d84cdd8b8e0eba169c0a305a5336e207841519b314cc0774cd7852e3fca06bc0d705b1152e2ad854a99ab33542ad85611d2d3356785855f1d29334e13a8cd1839e0952667c3b300452ae623f8ab88b5315fc2d44ccd883610646f8485b90b60ea208fcdf9023e3782665c5190c7e)) (q (ReplayFast.packedGroup 6 0x37410082d6a21302ec16a50f9a1763cda874c8151002330a837c78d10b93d1631a8b5b21f22e3264acb5317222eb45db83f71a9d2a3e1cd85b890fb194c60747d5872610f2218c1610a6a10c429441dd9526077455946b588ba150c2b1437d8b1244220eecc9503e63fd454d8a8f155a3d1427581dd14de0fdc558845f21a22a2c81f8aa906ef0edc2c485fd0577199c82a41dd89d611cc0b586430c1a077453783f71112222c52882cd0daa051443e8cd5102a0dd41be837710021f54061c301091e0af415d86b501853d160f98a7e98b7190c62d42cd8c1a190c874906f059a0b3c6a647d5a0de16d40a2857b1f1a3d120eec1dd196d18e631c87d50705442e2c485b8a2130edc82a5107837a1e12881c6e522054176321905ca20b190c2dd5103876e1792880c1ab0f0943fe38c90fa90fb21f453783f7155943f6239851ea1f701e40c850f988e63d120eec1dd04ad43de34c8ce8a1d343a47be85b69fbf1bf47ef50f583fe16ea86fc58f0b1a437a569c6d50da22b4a64ac64902b243a430a8c94a1df2e6c2788900a1db3fac3784f55832e3d52874c6bb0b1e429286ecf271d3e157c7974323a1ba0c8a871c19d0281431636a86d11605323e0ac906a83e70e5c0f948258a8a43442b183f7104a1e9c6474ac58c6a15145624c8f950a231c5268c8f08ea3e12821c5810ca6189a547c6ff0dfa2a3a7e8c6d50da62912647ca8f0a8a2a120f9cfdb03e60b041d0c0e105a907ce0f9853f0742137424d86b90c223f4438a85b4874307cc29f83a10bd614247e8849b0e2a323a1d0c53f03e6431454d8f3b074214243088f2e9e772a4c546c545151507ce29f90d303e5299682188c883e714fc87181f321d2035406f80e11566345c53286bd058e126c30a8a8d1e7617c416386bb0d62431c87690dca18f23141808a4a9e773cec821c301149d29960f990e901be033453290ef218e0cfc82186c90e0e1afc2dc86e903de008c879c3b521e310441b950c781be0c940be9043218d43be87480d503e603845598d1721dd299687480d501c207cc5598d1714ca43be2f58a8ca1db0ed4875c6670bbd299635c8a650b7205147be4d17a1d623042748a80951b2acc54d900310d2204c5568a9314de345c5454a65a1d21ae423780e101aa07cc54d8ab321d6299480185eb1519431e86385b4a1d713c427288bea1d307cc29f84a10d7a43ac0a282d521d143ae8528191003201e2874c53f0946128435c846f09ba07cc8748a8d8a4216e2532c869102629945468a671e8a2a52874c5eb15362acc5329002a1cf11b41f450b184fa0d52532c86910262ab454986351e8a2992290c1ff216107ce29f864903e618542da85bb0d7616347be817f21b507ce324853f0946128426e846f0d721af423d847d202a2fbc2da8f7d0bd60f740a2843d07e207cc5598d6510d22a4c4098520a1cb067409d50e38a7e190c30685b50d72163c2c684a1019a037c01150e1a1ba0c9286fd0dd0046057485250dd859a0b3c01150db882a111286cc1ff0b71435e37c88111e893f6e7ed90d582c20c9a27cc363081d0e862ab853f218a0e841c7855708ee14fc7b284f9093a033401186c90e0e0b342c786be9fa711dc29f8fd29fa314243088fd0a15314fc85450d388ee3f4a868c545158a3cda7ebc0451fad433e18088b2a19b14fc06a850b0945432e37282170b1217fc2f050c98c862cc27ecc33f1fb1410e29f86b90b1e163482184a0a0df16d483785baa18f1c541a850c588ee13e424d45fb872e17ea193c1a7064d40563249014a1171b24324908a8d130b1c34450a98a1a42a27efc6ff17ed181e3038d468847117c03284228ed701943b54fdd9fee0fa2218c5351fbe3f743248430a187142461b50c1867e0d4285fc13906a142f60d68d24a17720543d38f84a1731e9c40a50b7828a41aa85ac6150b6942c60f78f3ca15722cc18089dca153035425150a78b023072344c6890645429612b8328a1473d2437850a189ba25be360896ea13f163c0f785b68bf7190c2c485fb0b692dd63688b74a1371b8c35f50998a6211e401f803b0941425e12b904ea12b11d44ff50919abe346668c883291870c04461508f8b3e3d32846c37b19d1422e3838f52a1130dec62f5069867e085c834508780b20fb2841c9e3141e03cc45c5081817e233283fc4b31bf541f62f1822307d1220611d8880a0f71d3c3f15063a0c620ca370c2c7196e0cfc3708f8905ed41e67c48cb6a0ef0e942e4507588ba1d42839c33f20e31c9415a834e886314cc0b085270d721af47be83250a9a10c40cc818ea0df1aec7be50678dca0bea674c6c519d1409665b833f0d133e247ec46038c061a227f0c03700f931060e18572884b0dec362872d0de631043c187a3084a09a47db4fdf8a6a3f823b0c36f0ec12f0627084eb17813f768338fdd1fbe0584812506d8f463eda835c2c7067e0c92834c6e51fb1419e00e8256a0cb07e414050638f121252830c23920bf2144143505d8b1217ec2db50599a9a16d27adc33f069d185e38e86171eb531be6378494a0af0dec6bb50558dc6177a829c369081d41461b183e6932713844c9504f865241360cf8322a0971bf42bf90499ece169a6b4c6fd0afe35a2823c19709a5410e0668022a07f353c4889016a07b1bc481dc6d30daa2b8a81cc8cd0602294281ac5651f03) (ReplayFast.packedGroup 6 0x1e1454290ec864f1b8406182c1058e40e2166c2cd030107462758a7e8303030c16086bd064e060416386e10afe1bf415b86c3152614fc7e88a8b08ea40e43dd80d5037a20540e8418181861b8416382c1056e0604385857f0dfa3f443618a8b14fe11c481c8861037a21a43c286f1150b17cc55846e181860b0437048818dfa435a43ec6e30d7e1fae2c98fa68d13165410a85e4874313845e3432989d2247a167c38d0941030e37b80c31536327c48f8c8f06022bca078c8ab06022752061c6f701e213c41d080c3059e3e4c46642cf89ca2a2a078c3a101e22ab20e8c3290c6903c63f586f70742030c43e853f037a03540c681451f26145c167833f196e1a247c48f3b15161b3c17a847501e20742167ca8d0f0a3f442bf86ff15162ac423a81d10be60b3c4b7487d991e0e8481c86f690a70c0446448258e4a30f23f5c3a101863f6c549470b89ca3e7453844b189ca13ac4ff43a18742030a234c4f7187d0dfe0f681fb004507ce37282170b260ed42f240c38dee1c2c25881f3191e2ab47ef84eb0d8205ac2bf8469152622244458a5121da11cc36a886910ce424435287ff06f20dfc06144698bd617cc5498ab111021c9415a846914dd12c638586f7104a323c64f84b116120c0449944b1991e327c27588530fd610040f08d0d097220cc36a87890962236a429cc8f193e17cc5b48f7d05aa05f43c28817961a0c0449b47eb922a0c04575470b8dee29fc5d98c9f191e240456c84f10daa1c2c63c84b88e1717cc5db8b691efa0b540be87848def416c370c18115651a9e2818c428c8b1b9c7cf46299ef625aa313c05907d509ae361826b0e521be482588550ece19e4130862684d709ac42a882d108a343413386268c131b0c37e8a948a1b08ec13844b98de23d24686445589de13844814425905a1ffc6868f45091d074625c851e830307440ee8c070302074460943fd8dfa10920c0c86303a22a6c1fe87210d8e0774160910d05aa06040be8d6706aa0ad432743fd83a22a6c38385410c8a07441608f9516d20b540f080bb01c22f1c60b891f1736340c40187691a1a3f9c2f58d47181d01be0378f40859b155455c42bd90fa305a0e8c86303ba074416641f382c23fea0e8c6c303a21b842868e4715162ab452882bd15263cec23a87290df21bcc7a8880b1022200453781f30c6a15040de8b31065305140c642bd95161b6c556857f1116222472386c30a2e0584193846f0d7a11e419490a514fe08ec0e284df19d238fc37c8f4d06f60de41bf8767057a189c35384550fd60ff2286c6c303a20b0488682d502c202ec0708fdf1a522efc6918b9083a3218c0ee81d1059b2a8c370872103ba0b047ca910d21162da416a816102fa155c1aa822917da2f3457d8d3f124d07463708f8520de34a40e88aad059a15fc54589d114de0fdc79b8815102e1e8c3bb862904ce16a47db8375215229fa166ca8b14de11d41fb82cd03e507467c2906f1a522ab42a08f8520de34a42ab81dd1e76074430486f70d5e1432304c1d10dc2422c7fe8a8b119a139c2848e7683a31c1c2a08645156207440de870b13a2099c429860919651c2e39083550e1608ac659470b951629fc26f85131d5d0b3e38587091516294423a86350db60b747c641d18e0e15043228ab10dc23ff484581d11cba2744133860710a507463708a851efa07441678fe520592a160a28a8b14a2233423a8a84a117043c00e82cf212d3ff65458a5101e62332694c5570dc21c8436381dd05823e548868b6905aa05140ce81e101760604070817d1ace0d54114908b1a523ff2845cbdb161234fc4994d298e0e191484585450c6a20544008ca315b234a4480508b971a2f7c4878d0910061da47f38d0d17aa17ac6a3506f9f0a416c549506d89be415a82dc15922193ff63c2864e9f0b05847fe832690a7274455485ed0ca609ac4298626884b0fdc212440389ce100c79b4f458176078416b4cf988be1d4263cc1e116d109ae2bf867904c609ac63c86268a1b0354286849c966302ec06a8ca314fd19163228b308c4f15fc313432782c20c9c5724cd58dfa3d9c6af4cc38dea15fc67c4c958722433262dc0f30db611d42a28635097342e425c48d791ae1892555d0e921f92a5683686f291030fdc1bd8cc319aa200c0a2877711020ca2542d0bb0c6929e611483e894d3212c1dd48c78d86412a218c37b198640842d541f3951623345288f3b1f09077646381dd03e6435421848c783ba20960b0910c8e6302cc08746dda0de158a308c7310ac50b3685c8f36840312041d9837283bb080437581dc848f0b0464f4201859a08043188a9484031b741668c3717ee184412382011559091e30881f318b629a453c8aab08be1c843708cb3048e231c54284ed1049316e30881f305823e545d98b7b186a24cc22f84ed0e42091c5b48bdb1efa051456242cd859a18c454942cd859a18c454d42cd859a1b76845872103b90b3616681dd83ba18c61608fa48963442468442cd83e6184439086e11966091c1668f3b14fe11cc5378a8b14a223341fb90f8859b1c8438382c109622da416a86310dba3df405d84dd028a06048648f45102a205c40087771a0a3252100c2c10402437c32182cd18b616dc0ae905aa22707f42dc510f9002443a888c3f106ea10f2887d109091d44361608f7d08013d3e7a790fc8403))) (q (q (ReplayFast.packedGroup 6 0x59c870516d84a201dc142516b83ea0a028b4c32f0e51459e2af81b291df247422f88eea2bb140c8ae45cb9fce172c0f08205046124ae2f7892aa2cb0d1417b4a9d954a2a742f88a9ea2c70f2c26d5161838215ca8afc251196d457602c88778286065c09f4439887221da67dc57d19f5456e2f88922972b2e5427888f8923313ac2778918a2b313ac277891a97532e842f78ba8a23306f40a1490589de241219dc14d0675146e28d891e9427026c50945238ca644646a7436f86de148c20a51578156008a8aac87922a70684292515198be39228a7c60b20a945360fc914b8c9616da8a4c53d073a126a70fc1a11c3d42be38c818ea15b42bc85649a38be6268a8a3c6cb0e0a14c438d51158a7e4452018c03100f12af623b8abca28b343c29b84f5228700f424d4d0b88ea342a8a0c107027d1a0e3418872a27f19242dd513d815202b4293513b8a7e128289cc2df227142d631e90b4925b2f4c49684e3175544e614b820ea26f171414b87d09fc711647f15135842e08ca899c53d0945207e333881f0cd144c608c8129025a367a897c0ab01c944b60ed8254a257099414482a2a15f42bc151435f86be11441d54d718a0a3eba18dc2b90635048e09181ab198e35c2705c05f00ba382a509c28f1426195a035cdef1bc2378c6f4806b1bd544a6311872aa24f152407a512585120aaa13bd00104ee077a5ffcbff173a13ac60e512386d20eea43dc2bf00760b523afc5c30ef61e743af85f483d317140f483aa802721ec1d5800d00261f1a2b1c45b089e158a874c63d21d1197e22d865ea243102443c511f814e043a88ec29d0cfd446e08381408e3f15142b24151807e054410144ff8e3e13fa86ccfb70046031c16a504980b24362694c59307721792673c5f3190b1b0c67386970d2a41224ffc0db0a16127a457c9ff115e13ac4554a05940a287427688b693ff13c42778a008f3327fc69447558e0618fc642430585be1d543cc8304a233106433b5117842e0bd288acf3d093544363058238a213182c11a50fd837238de1a1834c9a0f0abc71b4cc383fa210a62ac40b0a491a2e15a872520ba183c3458c550b6d1f0e01f9096885f10bc236451f8f86147a3d9c6c319851d5e32385e688c7010c68342a781360a9c23187570f653dae20c8f6a9037115c40d4cc186d22dc46608591077543e6228835f075143b6316866692ef18f430a897698af190430a8c56a1d3162c2f44fa98a623ea207cc459038e03e27f7c3f109693f3e0a586349f7f142c6334e6185c20b7c7304ea78e0225ba352c2b70d491f7630e87dc8e831d043784e958c963a542a64d8186b236026aec3971a6d195e147865689ff1b7c27f41f38c1607ca412c61b1049355e3938d5c97df19245f74d358c7e355a66fc52f1d4d057e29a815e83e3192c0f84c898a623222658c6fd1a69216e3618d248f9f01147e744418e4e32c221fc4410e3210fa3aac2df0411104e2e38cdf1fde083a07cc5c70f9e1d52027c2e301f2104c7df4003822e013c7b686210022000c42d50e580ba0b4a86fc6c30e5143661db850307d933963618ce48b9f02fc51a44ff89fe173a86bc6d309d21bc286ac5b5213e3532866c2c505a94326380832d0e511e0623980bf091e1e043ef4c418a0e310285dc059020e140c09f50b985960b242c481f31a9a43647cf502384ba0a1207fc0ff05f50e3e2c6838f0b69019e0468066831743940c550078d761ab417c4fad8bb61afa767c105028107c62c781f10b6d33260c9818f015233220aec02302ba4382755c48106e524267d68908969f13c45a74ea78a9e03ba19cd0230671397638086fd168d2cae37f8701165538b637190069c3f069c1924e119c223b3c70f82691d5538661328e2c9c233844130826d1c31384670882651d4d057e0af8e5c9b27073c12d41159b26049408a8d9ea153067c1a85091831e064c84880a9033e00f4034909786c6008a84ac32b13a14246010819f04f309e4034508b86de1032837c6bd05a9416e17d81a305ed310e3568c431c69055e0ab818d032e02e27edcfdb1479412e25982d2a05b3cec54d4ffd82b6149a7fdc3611f6d3f9617d80b30d7d3f6e61b824116993f4606580229f6f0b0c16280229f3f0b247cf4fa7834a050225fc4cb097e1afa7cfc2cb00453e56373848305961afa7c6c53f1e7a008c066849c9f0b041c17a4f7b81a60b627a4d0c50de1146e48a8545121d0ec628d83b0815702ac05686be9e8b1c5c0c64f418a6a149272ec4870a4d24263688bd490ff14ec43f48fb91f6138427789089a8f13a447e4b87976a24d42718bdc93ff27fc27084ef115927fe4ff84e9115523ee5c384e911f534fe1d983ec9a53281450684e3116d348e26b8c43834a134261ec6d317bd2ef636a8b0c966306740c64aa58bde17cc5524ab98afe189254ac47308e22ef2346c46b0d192a36369896e90c31bf45d947bb86fe2da2385c1c10f091bde02c851107dd09162338244864f11cc84a41dd8bda194c135416182c241aa061c0c303ba0c9c1608aa28dc3230c5244327991e030c0ee8aa303ba030c37b8c9f15f60b361808926830313945c140c38302030c1608a9a8303030c0c082c1155906060c082cd1f260c9a166c6e101860b040e882cd0dc2030c16382c1056e0c9c0de857f0dfa1b0c5498a5114fe11cc36a886110d2) (ReplayFast.packedGroup 6 0x37840cb81291bc9053622c844f0f5637ca07ac2950332067c0d38de51bc637ec07a805d022e05346c142959bde0a6c14a8051044e088c6f28dfd1bda19c404b82e105560bfc3d442959b0604746c18def05360a946f281950336378c6fd845b075600a46f3821d052a024c6f643ab832a027c6b78576854b06ac0088dfd044a0d3207ac19f034e378c6fd805d01ea053622d8227044637f46f6828f0ce2025c3b18d6a81eb069c6fd845b033e378c02e8d83012201fc82583ab1be501fe147807f029900466f782e1054a37fc6c1809109e6379c01487db2126378c3a1874503423f0c3998dfb231603d425284b3095200446f98df90bba0efc89183c51be237d47b58df685fb0bf46f142a59b0601fc6f782e11bde0244152455b8ce20aaa279c1ab08390a56051805d05c21f3a03fcd8300fe0a5414d828f1bd637bc6f681d50332068c0cf81a71bca37846f1809f1bf6045c10e8de70052424c3ed87430e960b6c7e1874f0436188475e85bf095237cc6fc83bf22ee17d41e2866f1bed0eae02e90e50eb212a40158df907530efc6f84353812a118a19dc3530bba0cea1a9c4a500420eec19dc74d1be50b4e2e0829b197200341a941e9812a04a48b3414d9bfa08946f640fb834e37ec0cf84b31bc601743f482d31bd60a2c3418dec80a307a46fe806b029a37cc10f8de700a237dc07d833a874f0b846f040fb875237c40a68df3033237bc8cb82e101f50cee1ef8df881f712ac07d876f0fca206c83d414d832e41ec6f0814d0eda1d1c03581991bde07a46fe82231bda0b8419d8df902421f320a6c1991bde065404f82e10bb101ae0358df9029a0aa61e68df2829b465c6f481e91bfa17140358df907b237c41ac819b1bf6115c1d587e31afa1f847b682e3041a003c40c406b9bd207a46fe83a91be201ac6f98359033237bc0cd81971bf6378422b82e7226d01ae2d182a91bd207a46fe83a71be605346f582910396065c0cd8199032a37846fd8def1bc601ac25482e7110e187c84e42a985520ea61ec8df903d237f41ea83c31bee0e9c6f942a983d237f46f48dff0b860a642ad84f31bf20ea41148ded0dde17e441d8fb12272082c41082a91bdd13ce0f48dfd07be0f346fb84f31be5156e6f881e91bfa37a42e1866f0ce237dc6f682291bce1dec3ce87e5033637ec1e4845b1be60d642ad46578dde17da2d1c3c91bed0ea66f391770ebd07a61e78df3033237bc2d18657044e37a41168de707c20f6c16f8e6f1bee37c43ce844b06b21f940f483a880a301441d38e608f570f146fb433b851a0f346c18093023a0a9619d87aa81f712ac09080fa829b06646f78197052e066c0ca8de11bf60b9c04f85d90eda05343d88d7d1cde379c0e782291bda083c19b85bf061619a412a866d04be0a922ecc5d9113b0f346fc4821812e379403f820f05be06646f7400b808a0b9c0058ff3202240740078210801700240058820910f08444438d6c89b3113426c4827851a1e4a37dc3ab0df61cda3adc3651979156e1d585c50ab51d4e1178ded0cae0124030844901321e4c3fa83e3013211246fc8753104d195e14586568ea70f6c666474d834e41fa32bc2271bd1168e1178dec83d3465c25583e31bf101461ac844b00a20ea40cb8de1033641fa028c5a3005e1f943a687e30e9e01446c181e91bda19d432b85f480a3025402846579fe2112c024809b113a06647f9828d1bdd07a61d38df907b237c41ac844b0452379c8bb802f03d2156e1118de889e70e9c6fc83d91be20d646ff86570cde37b41148752874f466c8ca9199074e065c6f0819b1bf6156c852876f0dde04843ad84f2a333112c8cc83aea337112c8ca83a9233312ac8cbc1971bc146563f08f6d214b066c0cc81971bf637bc0ca8de1013e0b8440c507b833637ea81bc3e31bf939866fc83d91be122762df80611bea017c6f586571bfe1f1e316866a8ea717048bb8cb920f617d227cc42909f10c861e48df2855319c42e1800b034e37ec22d828b008e1f1c81b82a9038a072c3a9825f1bd6196c19082550c3e0c7c85243178b863984000800b062d05b66f0811f02d9195e32b85c1051e19cc22587a90f1e197244dc89b113a13ac451519396d23e648b5c03b01cd395e49389a9174a2cf43c08bec9b5713bc2788b928563191c158916a899b140c68844bd898e12f435f41d7899a133c0eb4d739ae636ac08e8e569ae704bc6b94a05947a287c2758a06915f22bc50248d591aa2362628cf9f18a14646086918f8dce13528c6c8a5127602fc4e14ffd8a6a3ff2720c5410879107610e834c862b0c54720841d1bed0c5620f84191be9092e18a824aa317045c07d5189895603ea099c0890265420601e80ec9cc30a6419a4d6f9eda34be3a4805281730be40cf80b8998f39846974a37a102258a28ec473146e1472091ccc7024635ba8b8c39322e144fe1c9913ea30f117c2b3518588e21384247518388e602fc2475181872e434a386c70d0fbd45fe10f83ea91af0fdc46b851c9ad31b0c6b44f538c9a3d4a8bec6b10d76177a8bdc5c51b9940263259008a2f30f642dd4fcd8d623f328bbcde70b4637c23d9c6510f6536c66d886231b7945d637282170bca1aec17b517388fe12ba8b8c6490b6945be0fa8f7a827f032408084fb027d43862429154849b428c6af416782ce093419141678046)) (q (ReplayFast.packedGroup 6 0x379403581950332360c6f18def012a054a008c0051bee02642b0811b0a92046c0068de923120c640244005802204dc6fe80051b0600346f480131bc2068c6f781732271004e0028d830022004c6f681371bfa00346f482e30452379c0e38173041900463ce87e5026e37f40028d83001a37a41ef83c907aa37e46f98df10b8a3f0425384ab002237ea009c1371bfa00146c180511bca00346f4828b012e0f7c1e483d51bf237cc6f885c506b2004c03f84570f3a37ec3f281a5075a12ac6f041738b8a0c8209bc00507c2360a008c1a51bc100160028dfd002237bc0d38dfb02da068c6f0819f013e06646f2809107a60f1c6f88df300560d9c75e4011800a37f40068de9052e00446f0819d034a065c6f18dfb1bca0174048813703621e1c0b941b1801a37a4023879308ae0f1c6f94173836615741ee8df8826f0a54008c2a5001a37a41738297002217646f28085812204da008c76d1afa00346f482e7000a37f470082090126379c1158dec800b00346f48011012237940cb8195033237846f18def05ce0a942ec81731eda00146974011802200346f480851be6171400982971bde05b41d58318810b0a94042416d8332068c6f281171bc102160428df500c200440aa8df902da42141d4416d80c200346f4874320323f0c66b8def0346067c6f0881d1bc505560068de900aa37ec39b874320323f0c66b8def0346067c6f084a9013e03da042c00d1bd2015400883c5077a047c6f8873700561d0c3a2874b03621ccc3a780a31bfe0534148828b1bd637b43168085109d053608f800d1bd2011c4a0805d1bc606740cf816c81470a6418b4085876e16fc1de8df1078a37e48298b71082e119c2159015010a073c8bb85f717820e12042c51704ba0c2c0b28de30a4e055435e80a3064a068c6f0408183b60972008c0851bfe020402a8dfb08ae37cc00887430e6e0f1408f4055801a37a40d281a70336378402a8dee810b0204042800d1bd2116c0a68dfb034a069c0b6c16d1bdd01fe042800d1bd2171422b820f1bf606940d38de100930b9c6f740119f6206c47e18085001a37a400885bf1cd6082c1078deb038a003c0248de105ce37bc0cc81a71bca37ec31084a9078a37e2024c19d034a378c6fd84531bea0da4316825d082a0c2c41c40119f861e7c040800d1bd201246f780111bf606940cd8de100ab3f246f240498332068c0cf81a71bca378404f8dfb0c42114c25291231be900460408085001a37a42a184531bea0da489183c502da06746f18cdb1f2e187c6f581cb0495003600680111bca01440cb829b1b05004600681ab0022360c11181191bc2068c1a64011825200361568fc3001a37b41128223043a37f46c180490556010c02a8def1bf61d2480c8735039a379404881b3002207a42ac855d1bc237dc6fc819d1bc601740ea86851bfe01fc22d8ff283ab11b41e283d1082e37cc6f891771b0107360cb83a70bb100360068097012603d66f280511b0501261568fc305a6068c0cf83191bc2027c6f980f501ee37fc19d8cc4801b0ab43c78fc305a600343d687af20321e6c39a80551b060144113821f1bca37f46f381b3039a37cc024825f04c237ac0ea8f391e86095c2df8dff0c3e0c1c07a828f0cb6378422d81a51bf507360288de5063237bc0e68dfb0aba157c6fc83df1bed07360d281a11bc2027c2bb4049844e37f410f8051053a0ab43c782d318ca318c02485bf0bba0c1c6ff80f51bc206946fd845b051e1972024c21f04363ce4010827f07760f2402c83cd0786075c625848b1155003614e82d3009200346f981cd1bce08e42e98f391bd60a2467f41cd839a08846628dfd05fe37fa006c0491b06015480c8043055a3f0c16983191bde0a34151823f04423d646fe85bf055637ec22b8ff3001a1bea11fc25f051a360c14e82ad0f1e3dc41698de704720cdc13082e11bd637840ea8f3904ae06942df85d10c3e37ec32f8dfe80930ab47e182d300a2089c10f8de51bfa379c17f8dff047e37ac0ea8f431be6012418c8def0486097c12b862d1bea018422888268633068c0cf81a71bc2027c75e8dfa855b0b4c3a187a9107601546c180510446087c6f28ded1bce0ab479c8deb047f0a24130823e855b089c6fe82231bda01446f2809705fe37fc10f85bf042a17742ed8df3060e1efc15691251bde097c6f581a3033e069c12b862f1bc2378c6fd861f1bea12cc1d843078cea37dc1ef83d51bf245dc32b42ff851e156a02ac0551bda08744248de685a7168c6c182d3043a37b4049831905a6087416d8fc30bb238da169c5a31b060b6c6f3802900a61d0c7e182fd1bde168c6f384f31bda08946fe82ab1bf6360c014821704260b6c6328c631ee21cbc7e185d91bca02440088f751bc21d240ce82eb05e6043408187350e72378c53481e90f9a0c1c8598df31bee37e46f5845705a61e946ff83d105fe25dc342917722b517660cb81951bc218dc6f144f38b46360c01482db0126424c3a18f711f860bf419b8dee85fb06640d1819f1bca0bf46f0433781260a34856833704be098427945a380a2088c71b44f39bd60c2c7a543ab9eda1d2439b42ff88ae065c6f2809110be1cdc6f8874907a21cd40f48df6855706940d3819b1bc200446f2412b832e04b46f2411f9bf2047c09581971bc90a960948de5032e0a6e08e8de0852b) (q (ReplayFast.packedGroup 6 0x1da0bbc1770546142427b8be0854705dc29e82a30a122dfa151c5370a620a940bb82a305520fdc2848c190a1624e42a281ad08050aa62848bfc854b430c0bbc2a30a6214dc0bb8c1317ee142c49981ad0552208c40982a506022c2431a8145029641ac5a342a989ba1c7c152c4f717b505de0bb853d0552125c28588f106020a9456542a98a620fdc154850b12290aa61fb8531092e0aaa0bbc5370a6214f415182a90d82125c0bb8be709ee2f1c23a8a9b05a622040a582ac85a714dc19682ad98b22cca0bbc53105460ab429b853d05521b0424b84f70a16155c28d8915121e11d46708f5102ee104472142ad892e0ab427b8a8b06023e6457142ad835a14c467082ab95260c047cc8aea85532d7c5b284f70a162d6c47881ad19c10a967cc8a6e854726d415189a90afe14dc28489bb0a7a262c298899b07ee268438b871909ba13dc4cb84750a8a434446b845d08be194414489b90c0626ba151c5370a1226ec29e898b0a62266c1fb89a10e3213dc6ae8997135e11d42a285810512235a121c723048509e63668fb704f21afa0a3c503028d0a6e2a88ffc852f016488642958c7e3652145c02104a90a2627286d308ea3cdc2a2881510d61e9c37885c1096d0a16275896e84eb1904128828484db117c33b424b8a06189a057c33f20d602bc17c42438e06320211fd0d5213e28546a690f4842316e435d82d6841f0e7c785420d8b1217f4547420b90f6210a103c3b7040d082634c86951469081e10b8e3c83d3164c1dc85de83af0afc32241d5876e1f120e7c2bf039b085c82d41cb86fe210a0e3c01f003603920e2ca7b017e257a0d8ca39143a117c4fd414d9eae053427784f1170105ce48c8b9482db1514201400f801e388470982611c35055638a834e829b3d5c0a68bc482a7119c7af414d9eae13b45c541379b4619bc6d2412b82563cac3388ee8825719bc3398ef2823f151422f8b5a823715145ef4115822a247447f84df1219045608a845511e9045627588f281fb03f472c811d1b5903f609481191b4103ee6358c6d202503de8988d7281eb0e4489940a38c961532050c4e120ad027e3288d4a81333d141aa409786562962041cb31027501fe70f8ae480d7190412885bc80c3102442040558e2e1c5403a844480a31bfc3628f4e8027192c0fc8fec80230454090812f1b1d003e0078ed104d23ab2007c26d04ca3aa2006c42f07d1002e2c5854c8013105420785330a4d001607e8f6f21f1000e2eb8fac800300146fb8013000211346fd800300aa360a001c0031be622740068de9000a37dc000844d1bf6069c6f781a51bc20b9c0cd8de50342027c00985610236449a000c0051bee01446f280091bde068c0cf81a71bc2027c6fd8119000237e425480f70ede1d742a540018002360c00182a8801300146fb8013002200046c1800900a237940018df3001a37a4023829701421cd40058de1034a37ec2af81b3079a04ac6fc400b801a37a402380051bee004c00482971fe640740018df305ce084400783cd0f9e046c6fc4009800a37dc00980031be600346f4805d0106378c0ce819f034237846f78dfb001612a444e400180a237940028df7002600346f4806100ba00040048de3033a067c6f08def022e0d9c4264061800a37dc0098011001a37a419a82971bde068c0cf816d1bc2378c39b87431f862072028c0051bee004c0068de900d6065c0cc8d831bc23dcc6f74013812a026407a40118b7e000c6f980051bee00346f480131b0601446f283cf07860f346fe8df11bf2170c2b08dff0022000c6f980051bee00346f4804700c2448c252807f01421e4c39e87f508c2105c5b985170aaa151c6fd407f800637cc1b4800d1bd20a5c1488def1bd6067c0d38f9680c300146fb800d1bd2011c6fa831506b611843fc87f70fea1f641f987931ed60ffc148828b1bce187c6f58ded0093073c13a82568027004c0068de9052e081c6f7816d07560bf2009c5bf002637e408f815500020532009c0031be600346f483cb077e37f46f880a3005637fc231801180be01846f587c71be9000e0028df7001a37a422580031bc2068c0ce81a5032e37bc6f18dfb1bca0a5c02e80990026360c00884a71bf21cec2e28dfd07ae12246f84011801a37a40018de1034637bc14b819d1bc601740028df7032e379404c81a51bf6011c26c866d08963fcc7f88010802700146fb844b000637840ce8de300ba00346f48047032e379404c81a31bde0a5c7f98ff1034a37ec26c866d009237e42538011875e33742df86691bfd000e0028df7089600346f48047002237e40098de50132000c2598dfb034e06846f78de3013e0a5c173805d1fe61f3c7f881171b0601261f183d91bfa20146f84003800a37dc0098de50132112c0248def033e378c001811921c9000e03f80051bee004c6f280491bde069c6fd855f089602640018d83002237e40068de905320a446ff8deb07b20ebc6f88ff10ff2118423283150cda43b203fc0491bde067c6f1805d034e37ec0028df70026379422580990006360c0068de90b7e17142e38dfd1bfe1d4c6fa81192096081c07d4049800a37dc0098de5089602640018d83002237e40068de9052e002c2e29036802700146fb844b001a37a40358195033606646c18de31bf637bc04a84b302a500460028df7089600346f484ab0022) (ReplayFast.packedGroup 6 0x36207fc2cb01fd25b6288846292b7016406a850b223125063ad83e892331b2c382909903a5245637e8c2492230afc7cc8c770395242637286670bc123d610b910290fb0d0c08182f4860f31641608b6903da07ec51986cd0e0e0ab4479887d060e164406780c7119523ce156909a91af1c6424d4481890221f2465c2c116d207ec7be8c59115702a4073489f88be35523a6c341064519863308c4e875f11dc29b84f5075d153e2a7874c913b0abc253c7271a39118e2538462910f076c12d40fb80ca03ea423c241108d20361ba880c9077052c62d44199dba3bcc1328e2e862b0c2c08e83151b16106420f8d88832320ec0c848819bae047473c487b88e21384887486d835641d242fc6d308e20ae43ef8a8c8b4b17cc1bd85a5109d1a5e1bd85830b4b1a5c34c8d190b49213e8448e488f8313bc23247558a821d5218dc14b23061f0418d484d890e3154011484985ca1afa41fc0c70f7520ee0ca819290730e341d8483781ba3f4218ac3151b0d209e6d181291cb5208608c804c903b047408c8dae81130a64044481b8d2a1a743a048198e4e34f240ac63f0a722eea406d0a30b5520163938ffe8ff320447e747f787a63222139c06504e51fd62988c5c8fdf1bfc63947e980e6193414347e58726187a3f1c4710fbf423c67447db81c241bc89d47d98a6e27a23eac4e11aed1f462be85ed0b491f3e4e4832f12b51f26195832d12951e7e64d86bd0f921e7a3e6d12d0b790ea60ce83a88f3f13cc86c83890f3d1f261618c9a873b19241ce853d1d2d02de05b90fa8ec7194c3b186768f8f0b2c5f144b18962282c2708a008f7f30041208b2c8cdf19bc33a8ef08f73113c50947b180ca000202ec05d1fad017e02f805d1d051ebe08c851a8f573c3c3398ee48f531b0c3628ba28f4f1414255c5370945109e79e84a0829b0dec2134115829a045222bc05d08ad12a625584b309523be2255cefb09563bf23d2c0d9093d014619680508f3b1c143ce479f9e7a27fa3cec6bf090f121c3ce4147828e120480d479d890a008a185cd310616380c20f8e7282a719340a9479b84ca38ca3c9cc450af11e3e3208e448f0f1c045a644df9e7e30545ee84df17691dee79c82308edf07d416c42bd857a30423b6c4e11a8d02260448fe28ec7106431246b59f061ad457e475f8d9620da023d0171222410a022c045008e398a3aec03322ad1d4e0b1855501dd1d3623f84d48e971abc35685270e3217a23a3ca8b09c229fa0e2c1c511911d0e19789e48e7b25b4180889e8e773b5471382651dd519c679486711dcd1cd66198c390bda30aa228cbb909da30621fac45107ea43e2397c37b20c6346a221c443163e10f2127c24f03bd1c8e23e80e48cbf11f432f471fa2921ae45f7470d8a1603d237dc1ad09da1e022aec6c3219111ce3618cd480a311cc0a5870100a228d42ae82a48d53117c33f469b89d63412266c107099916667cf80230b32358a20dc08f0835002e1c9800a8d1728dc53f451f829611cc28f831a8d0f2dcc84584d68d0b07ac0fb80228837106c22487c88d07232c4b080bf14f90cee2f8833a8cdb1aec16590588ccb13bc5a7465f80e2039232ec2251f7609fa32dc6d51595020635886a90101195e1968a568c8f1ac4040c6b70d7a020231cc63912b104ce78e8f251c52375420d8132862f0c5c2954639865a296205ac0b502d1036606480d9004505de29f8176828f1b8c0a340af859602ba31bc40521c10236046912a8c4f190c345445188a23642279c50b09e51156393845488c71c9c23142ab8e4a0aaa0f4c6e303d118862ee8664859f14f4167461f8b1642d2301c6e31a5117e627b8c4c8bef1bac48445d98a6227da151c1830545175e31e883e80b7016c70545d388ee45122e8c7030ccd115e22b904a8a0f0b2c7f2426b8dfa09aa220c5070881104e14c841283bb1bf40ee42a188b20a8200bc0170fdd091629c824486d70d841b584a08b9f0394074803d1911172e0dc834c88970a6422545c781be03343f545a38a72192423387d48b070dec27591508aef14fc06a850b189115be30590488ac30a7422e867e8abf15f483685ed2042346a2adc57d0b0618e22a5c2b518e9152636885ef12dd05c631a81710e3d151e1f7880d07d9145e157834c89e703641cc849e89b3162487542198432077a25bc61d0f7912d63628a34894f069c588423f8c2a08fa249c3890935122e28881428913185480544758c2a44fa232c6c50b9d118e29d916088c344741aa43af875e325a22dc32f0de5115629b8c4088a70dec23880bf0925113632582af20c9010e6198c390ca630da012c05b00860224012444b88b2171c3e8442f8aaa3ff2215c32f00ca3d1c1394403a0e206643c243ff8812455424380e7007a00d469a43f3971a13bc48743b98cd212d21d8c53d09350ebe2b78f550ae50eb610d823087571f7c649871e875300c409d43a7867e0b1c5f1436781a61a9a1acc0d30285002e31e800a867715f4368867710aa215c41687b90b950cde4f38c6913e5090e33482430cd50cd68c78d530216333a190c32f065a27ca18cc6c518dd0c5e8a98168862b372420d8dc6861734c4736430781ba032c3f542ff8e4e359a17ec68708d90b9e43690f885af090482142d38de61a6c2d242ad815a40aa155c647228d0aa68a98cee854b0cb438642a3806a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcbc666801313a1211e1ca85f3108e40545514847872a333437789631536004c4e88a6f155a1bf4360845f19f206ac42341678682059a468c8d309d613c446847a5937e1e9456749bf89d61394566480b980617bc60542dd8a0e100c52786d5155a1bf436085eb0e521bcc4058801060223248248059150e1f8c23887d505ba0dd425d83a507d126ae4d585ef1349257e2758c08908f162455686fd0d8217ac6aa83750b7234dc0f087151faa10aa3b5c50715ee17bc57f4439999a10e42019015169e2ac221cc4390806333442389bf0ed6335c2f88fdf08061b042f586f910222ab466d895f0a4240b24afca6f1516342c549476b8806333442389bf1fbe10e422e86c10d3a2734535895f15221daa4dfc39708f23fa423648478872333c66e8507108e1c9c4df893b06562e141a0830106a2070c44a49bf8a0e211c393832f065a26fc1a0830106a2070c4524847908e26f266ec3950be2100c66685eb19ba336e66d8aa899bb1b04723872d0f12333c5458a7f230a28dc05d851119e5336e333837c99af27441978962950313ac2708a80954b2a9454f4cd588060ea221ccccd091210e48044ccf880611b2080c6e3020133361ca8cc58be62a8a1cac403156104061db85eb04961a241c38395004604040a34cbd974213845e54cb98da61b5456f4c9d8286029c0a04c9b8a0e2b542f98ad099273cfc2f9818099030e5c8824c77873200ec2514c759e7a124c07280230712109a249c50b093a142c24980d8977f34148c28bbe95b73ce414047a589c22b6a1d0c7a509d60e825e0c3ed07de0ed41d1452982ca2b4c29486bd1c3d2b4e0b2852a958f1a6436a86d115a631d456341819782060263ad08d15e92b763688adc91a7234c2778ace93db141c4f64c6f82e617bc47b4aef8a0634fa576c32f144127b657785ef15d925f68918fdc928b25f44a2832d13d925f6197832b12f931b65d684eb181d23de6d588f698d70164634c2b518cb08e47ac82368fb703843ed82d518c70e641c48fb698bb42545314a3f947e0cac4de4c5b8dc60edc27b84771a45233e62581fb03da233a1acc05906b131561568d22989f1af46914c4d95e613ac56c4c4b96d20b6406e8fb6829b0dec02c8751063205340d580bb00c6062a58bc32b162d31160d381a309a5233e7db883705a915460dd8550912f225c4674c4181b63efa12bc25718230d044b54bf7865e0cb44df4bef80b217ac3718477076e04fc279824b0d1232725f3c50b19112f8e2838ad8972b1bf458445a99ece16a20eac6e303a9211e197894e85730ae44234add8da61b5456e4b9386022482462c30111890ea62838a64832714fc06a81bd03260ea40c643af8aa60eba5c6cbed0a8a2f325c5c9e505a9241e20082d9120e2d1638086fd16891a764e6832f12bd123634e848c8c530d0431448798a5e0c5a0b1c48702c621e25c2c32f12a12e0e1808afa91e71b3438382c1080231640f681fb018e1fac4794b718a0e1b822f0c7eb0bc1282e38086fd13dd240605580e6806f00dc01d81928a430e5c29b85050a4108460fe82108a4317ac2c7852109351f162828fe90a42163a1cec5eb0c920e74066823e8b1b0e5c02c850b1ac2163423d8f7e8a0f282c28387c50be224042f58a0b1f9607f45544a0b9202330c5c18b4f0f8b24044c58b708913192c2444507920217ac31e858b0bae1c0c36486e5042e1f141b085071415264e66889929707262c4808b818cce432a5b8ccc315612d7e15788048217192446b823f0216153a5a7c5f11551272e4e5832b065e296c061895c96631bf461a48fda2b22e5c27888fc952329ac55683f715212cb60ff81ef0045282e2f58fed213e07fc01149938cd243a246bc39308ce168c2eb8b7107c916ee0e1814289b3442c26c83d11cca1c6438a910b1f96264c2bc44d99cca1c6438a910b1f9615e41de84d88b1f16e42dd86b911ad08462f585b9042216342c789e49333282c2dc4993877e13622a8c5510ae9263e36487030b163e524c5c34320e105be7148e8702de3a721c7c3970a160e3a48bc34315191e965cd84e5171916d64c9898e871f17ac1c785b50d72163c3d2490781760c62150cf131e3a3b0c7768ed705423cc2159c99903320aca482c98b120a2e0a47cc907170a13a447c490789de138448342cb8a16319c1658c8882f30cbc0bc48f7922e13ac47b4b1f87123e3257ec19d05e92b961dd83e895c728c41958b428cd71a4431d866a9597065c17a4a8f836e14d40ad8d58885f11fc217413d8a1604f2546c1b706a1296623c8531062e02a42954a138d961c1423c86be80670e641f78033093d282e10f83e8830306045c942eb8d7a0bac26d49e581c627921cfc53d08f63cf406c839f094524468a1849c9203100c48848bf917e22f42748a70917f138427788be87e70fcc27084e91201243e0d1814086530ca45e384f1121d0ca62728328923311e448c49978a0601640dc911a9223265c2f785f3122230c2500d12307d124460f98217132e17cc3728911156127fe163833f206641aa4fbc9f7178613a448d49f789e2139448545998e0616624f4c4fd00b2070c88d4997932e30a24f3c84b07d527960678022932f17c44cb8c1e88cb11c423249c98386144402c81030281266e29785510ae5265e372821703e62444551498b89d2138447b42cb8712) (ReplayFast.packedGroup 6 0x292c1ce8507018203ac37e8a4c81d700543608507018208441ce8439202a291c4688a411a4e150c67c81ab05ba242c1be902d02be08fc075871521621df21bec5eb08720df42018666873b248c21c4211818200542f8850704220e7452546a38e021bf455f439d887208441cb85eb22160b74485853f03de109c0668b2d076a16241ce840308da26642efc6670bc50846108843889170edc37186890bbd10e60608015059b17cc21c40c181820b34245895b05b9122e060879f059904162f885f31725020e0de8082818304140608cc5002905362f98b70820b122c0a682cd0ab60412166c0150be6030416646a18be6249a2efcc4f16d20b540fd8c548b3f24ac467880508ce0ed41c3866720f9122e06080150bea0e562f982cc849717c42f9830112420914495414d802a03040a3c5f10be6307a060c0c1029a051c42385070aee40e20a6c14d0dfa248c556414d8dde17ac060814d028e211c0df81b5072a29fa0dac0590a0607541db8215049606d464e8d4c872b03040a68013028e211c06186c1155a06fc54d836780b21cb43c4890b002640540de818b0176031451a8ca3047e1a8c52b89c50e2a3244178418b837a01e40c541bf8a0e40e20a3c147029b00542f889231551040602c85031d9d036e28580db0e323122060c92305ba03040099015020214440df80590916031411f90e31ab504062f5892305ba148401b80c192460b744b68923002a17c446240158806141c0608a4f0806141c060810115ee1dac58286fd12761d3c2f58015193e45bc46786b10d7622441da87b30bbd005620180c102021d3c283876b160a1bf449d8af10d8225cc00a8c411f222fbc37c8ae715821fe456f41018806030428385eb10ca293a060c3671c8e03043a7895b08061d3c49d80c1072a0d9c54e85eb0d8206f454f86ef152e29ec39687890b3e2a1c080904914d611740a6459f952e1b04651885f20da02ec52f8a6b196a030a1b3c395018224ec3a7840301a631645a283670ab73dec2f58c9f119e0ed47e6821d01a601640de834d0277068c09d4367993e0adc3ed86d50d82202c5d484eb037a0d9c43d84710fbe30a21cac9230729030649d874f05ba259c060879f0029030616e874f0f3e100c49d896710162ea427582dd0e9e01642f586c101ae2cc4060887b0a060d7422e875103563b3a1aec50300b22ad48438aef1ff6050e86c801d0f7503062018967134624ec40582dd16621b0437c8767111e13ac36a84710d42105c0a18a3519d20d7406080bd0b3e22342ad8c1a8d4311c420182dd166224ec4b3880b09d61b5437586c116ce050c84686a1184232c460d49678bd6219416e41438d82050a4a8c0591d9d122e02c81bf091524ee2fa874e91232c1406189df04822b020a1c47102861bca447c89112ce223a495c53b0382201458888cf055e006c03c819f031d248e2f5886583fa2da413ec6bb05860b146a69112806f14ec80a81c1100a00dc732820d04fa21940c780a901d500de664803704f709ec03c4211872e0842483c10f223e11f47d748c383462c8a43dcbcb0bde2f42436c5370a0a1c9c3668d671466100432781ed03f63cf40ec483f8ed61f8e18087d59256248a3a7c4030a0e205a304c6cd03ea0abc5198ca10c8e0a022fac51100b214922c3c83f18b114960e1890f1031041616e8105028f16242f5890b22263e941c58fb6820b0b7429285eb0dc60edc34480d7020a051a292c2dd002a17cc2018c930bea2e7c6008bc9122a035c02c86c10de6149443685868beb00542018c930be62e942f98c070d821bf437982dd01ae01642f985f508ba2f342c3c8010bd621ec6bb8fb706ea161a2fac6c10dfa1bcc16e85f30ea206ac5e685259002035c02c85eb10f6328c7db80bb076a0b6409d8fcd0346107221cc50715f5005616e84030a0e1b0400a899f12e626944c889b109d61b542bf86fd0de610e44c38101132a11c40a1c87b056e3d3200ac4030bd6050c8248f3f176e100c16e8b310806141c2f5904919721b043798525080616fc2f590490a0e32e400a8bde8b0f0ed41f4414388062edc20182dd0bd6050c1db81010496035c1d181e98cce07a20a1c40305ba3cfc2018b310a0e100c65c86c10de6050c292cc2117ae1f8c15b887a8287035c2838403197211742df86c1002a2f0c5e587d30ea210e42a181ab16ae050c05d80c7096a11bc54a85330a4a10147db87ba828701642f582d502861ac435d83c521d5035e0fd80d68b0b0abc0fa829688730dec30481e1120d005636086f31002100c238887b230a0adc05e80c11e9a1f7c2c38585111e22342fa874f00290b7616e8507087233542f890c68873100c16e8847153a148421c85eb0dee0e6c3ea42dd908e0b742908507121640e43eac51100b224ea16ec8470806141c16e87d50be61f3c44e86e08fab1a74527889d10a50b7655686fd108e10e428385eb05ba17cc52487d514ee14dc4a888c28fab1b0437988010dc21bdc82483750faa2a0a16ec403108e10e42838a4f153e0b7429b895110a50b762018507149e10e453d8853080617ac8248a8709c20b724d1c9ab0be2268a4a8c51118c124ee0e185bb193a03b2485c1ff0419091639381c304891db63b68b8909de242a469cbf712760cac4a84847872a17c44238aa882cf14cc326844700e2059a423c963108e)) (q (ReplayFast.packedGroup 6 0x1e9476c802d0392099c1318eb109723bbc10e86cf0bc907262bf87090d8207244eb88a713a61b4c23890d7061e39a20e4c6c10daa0c0437888ad10d21094433408b8c161c2c2cf402d9db239e401681fd02be0c044ed832b157500b60b582d91d62099c0e481e70f220cc41888e89032a05fc74f8e2b023200b404547a581e20cac55b830111b91df6855832b11ca0c0455f476b8fb619da3a7c03d10611d0e3a7832d0e851d3e4bc832b127d19de0e786768e7b1b4c36a89d7065e25a2352d11f219a043a33bc03705620c1c31446098c120cbc195897e8c5318a4197832b0ced18a631489d3065a24f2314c629065a0c0445446298602224a304c9ef065a251a183c2b108020c1c061870b0c510c1e01b82c105621004834830703c23e9400a903b0de221a441686a50c120cbc39e46a5802a34343528971065e2772352d0cf065e26d2158c1f5194228cc16184a71896182c15883b50cce45f2253c60b14660abc65081f50d9a036c25346898bfe442a212c57f084919de4b283011131109623886a5084919c632485b68c1322c418089da89c3182427084ef11bd182646e84e9163100de01b81f508021822337c3730d5e1792323c40f14b1182601b81f50d9a18243b78b69055e036c38a86471a860a8c1aa42b184ba0ac2253c2390c8e21446a14037806e0ea62ff8864806f100c01b41df837e3fa201bc015006e077c08883a905b61b9415f82170c8a0bec4218f9920d21e7c5988d93026a122c253822b030232f410b80150d821bd43b485951211122e61e8f3f12dd020e02c80828753077c01b83a9038620640d18d1116622ef400a90a08753077c3cf8037002a0ea465c8f3f166225ba1d4c8f3168a00545de8bb7050a305a0efc1cf006e077c1d4848a8c532014115859e89171db45de8b31002a25ba1d4c1df006e2ef459880150c5223f44b741df806e2ef4598801518b6077c4b7886d13ed077e62d824b006e2ef4598801512de13744fb81df192d0b364f2837f05b1083e16189e5041e3eda01bc1cf006d060676c87fb1d8900de01b860b002a0b342cf88cf018639741ce903b030240ec72e80150dd60ea44b7439d876a164c15d42cd806e0e7446583070802078481d801503020b3437e886109c22f6a1cec037002a397424580d70286164c1da82bb2076060215dc60b0575060606b8143076a007c305805906261b34360872912de215426e83eb07da0dd41ce86b10dc62da429281e11ed20602245c037091518a627e847c8b2b15ec35d8c790b4d122e72e8015077a13741f9847d8c16122a1dec96f0d321b5446d8ad90f8225d21d4c60b09ba122c08a42dd92de1a6436a82dc82873edc0a1439d8c1611741de867f0cee1a2414e8651052e45f43ad42dd96d20b540f080bb19ce12d45684037806e073e37281ce806f148401b42cd802a339c48a896e806f092c62d8015006e076426e8e5d207625ba01bc24b18b6005472e903b12de13741668b6905aa07b44f28389006d0b3663182c3006e127a125c6bd08fa11ec3dd41df87320e247db81bf0b2a07b410a825903bd06fe1cc838913ca3cf46b840c18e021bf45058c8b12fe01945894037819e038c64489e51e7a1fac8794015806e17ac49182dd018201640c5896d0029062e0fc82af04710056060803712460b740de8059002a100c35185f113964054485818b018a08fc38a8351036b067c6ad414d8cde19c205bc7190e221afc05580b6818300dc49181be806f100c0a681b5154a100c0a681b50ed6030400a80371346118c28887e2836b05340608015080617ac0da82dd12da100c06085eb002a05341d481b58b3e0e740da80ea829b0b34060896d029a030416685f10be6141c314824b15e918a616680c1080617ac2cf42cd8be60b74060801508060b341cec727055e0d9e0dd8354859b0df40dac86d0bea232a060c4030a0e030458682cd0183005420185070bd603041ce8059036a0d9c3a786290d451d3e02c80d322de3dec0fd855b810615040c543678806005416e89a3006f0cb419783670bde00da0dac0c108060e7402c80150a0e17ac0da8b350ab6030c314c2af18c9156e2018015036a2cd42f885f305ba268c5198aec873b03041ce86290806156c55846a381860842314c2dd080600542c280eb0a4318a4200443981aa14fc0c6439d998a03042ad85f3002a0e3c519839d065e26a21cec5f314510e564ce832f14350e3e2c2837d86fa25ec19789ea86fb0cac196894286cf0cb41978b41146628b20dac5f10be6141c2f5832b065a28844d18a9d03ea0abc46782330042086a060c403018206d4429421194be0cac4e641b5829a030636680c106ce06d42f98211002a100c18088b50656239a1b3ca33018506d636681b5042318243b782af19421c5432383550306350a0dac0150602057e458832b11c103ae075898106562522075c32d065e27c206dc64d0c1103062018015072a0c04450832d065e239c51988b4806f2ce45198a24802b17ac21c8037002a1444432846305b9005600a85f10182141c1ce8a4b073a0b7421c80c10a0e004c06186a30a0e036c06085eb08720e7416e8037036a1e9400980c317c62ab4360850706ce291a06dc037087215dc1c780db05b900de00a85f10182141c1ce8a4b073a0b7407584390bd6148401b40eb802a17c40608507073a) (ReplayFast.packedGroup 6 0x261248ac2250c1617ac15787150e2e0d1c43a8669093613741e5837307e20e0419080431216243e6b48c2a92172f645838d3b12610c5e18b85c08703397415786c11e92214c434886f0702182218bce5d11ce214c61c8c37008609ac615403f8bd610045b482c304aa0b1435d86b10d7a0b6405d884311c2006c071803f081e0c5c1a881a3034e24268b184d4862f1c5438b8875088e0c5a207c6b107ba0f1c627431791f223d4207831691f3397418f88af11ce1bd439f84ed0cf2010c46881730602194c49944ed982e23f45db84ed126923d618f88f30e8603ac1be83210b4a239c4fe48f39cba0ef437a872d00861cfc3c48679176e34145fc48e781d60df430481dd128923865b482d902ae13dc41848979cea3b0474d8e2705c6046444b47e7830a1f5a097cf2d1cea3b0478d812f1e210206320808087031cfc3f34339856a0ce4838408780d20e0419c821d010d237e561897515d6236c3c08ad88f93231c61543218f920c844c148dda18a22b6456896e919f1b54142441d883a0bda465c0eb12dd22f636088191e91021604284da916b1554208429996d208d4161821a85231a4c86288ac810b04d426840258366009470780851c1106ce14c82911dc1045e74881b31d22045c73148b18e0616447168481004522060a783b8883f366c6ce841f1b0920866eb8e791d3e38ac4108e888c47146c79741299bae04a444081971d3d034e069911884af3c7479886231dad076e12b87070d9a076c60848ad8c1212e41be48ab832a3f1a315c66f0c56178a454ce9f023239e2453ccd10b7a228638a8fb502a9224e835833f15f90c2e70b8e0705c6236a120c43f15920c5446c414b8616262458a89fb16ba09040a58e508b8b400481845c1916e285c4f089f3143a283441d894a84ff17142e0408182aa0d54151808104fd22464408180911f3edc5c5488d845e088c7e645c3880e050a209c34104aa16f438a8fb4825f0b8c20940898b8604bc08e8e711cf6022470345c3825e047472f45c18b8636cc2e08dbc8b8b2074094811d1caa1714729483d8e6e20f40488e0c90f739dc1718ec290eb19a42f4486d8cd2219617285e890c31c841aa403d807a240242fce991d0a38940268dca827704ec1a845c38b8645ea3f1cdbb1b7236cc6de8d970fc6170480647b596d20b0c1d6478b85c61ed20d9c09103661e2c80c883d212600ac70a4827904e0b8c16f8e66904f32a475d481d903a209a429cadd12dd200e40188808ec726cc5ec87631761211e487835084173e6410588ab20d5206643487ff10d612543a186f2902b37046db8d9f197637123f3c6fd053a0abc394894501d6194c33c47b586061fec3da8d990fce369a245c0eb0915060673c8ec505c60602401c6a5057e1df2046ce2b1db2023477744579aa23432013c30919e2009a047cd8d1b4a36a46e98dcd1bba023c22b47f985c61fea3f1cdb11b691f7e10d8236836702440d947c586720d3a01fc03d007e0b623e0cf7706a91eee6e98dcf0c4636fa3d9cdd11b86188c6ef402790ea20f401380008763193c03a843e871b3cd476e86231e41083e29e824b076212741c680cf041e1eea0a6c14d1e663bbc3398f268f53194c5ea411b8236305a3d2c6bb06e50cc61208330896b24e460c81ad137509ce238848f1006092437e84b5080207845bf8a3d065e09ca25ac3210969046e08d8bfa8dbb1b7433f479183460d423becb6905aa00ec7b0476b876e1b8c62784d716d20b54241916a86370cb418d476388e22d1c380832d09691d3e6518545171d1cf63a782d88e5f17b4389c57d0e5d043e81f87630ca6043a385c615072e1f1221ec05908ce10f237bc82d108a357c8888ab88d3f1b446364209841225ba34bc6d309ca25ba21ec6f707ce1934305912308791a4e563896e85a721a4435882d05a5158e22f826d230e19fc2b1828f1f1519de5408a7109ca29d2322c6fd22d118de45e84eb118118a6202852a8b931a7c3a0450d880225ac0f0850c8b6b037c0668a148b3f004c0fc864b05023ce430a823287eb275468289d882af1ac462783b31f6d043e1fa85c88163043c0588156841f1af410745878c2a219213ec61504f9158616085868aa314bc2a842eb8d620baa258c60b11e911fe275869687ff183464041d58bfa07521d4c70310290e762998636871f1c8444243598e26424218fc6c10f51020618f8080859f11ec16743318dfa27e2169c6c305a50a9638082a4862314cc1ff42098d260822187c2bf2325013e08e804e860f1ae462142e780560b9a154c47f05510726320916c811723e449640378c1642e2016c015006e00b43cf808b057e085c5158cc310863e647cd864520d2078405d87430c120df468688330f124614590408b805a035c0a1808b039213740168307037a0d62183c1c909ba00dc016879f0b0a016429284b1065e0ac62da84eb09ca26320e4c02d01ae050c045802d01ae161402c81c903cf034c2ad41c9805a035c01b8143076a16141d480590c16005439e86f110de1cfc0e48403071e1824075824d09720dd40f083e90ac20a5a0e4c02104ad00b60e7802d09ba11f401684dd056200dc37581c90c52118c3ed811483930ac4290402d839e19dc467802d0117100c1ce402d8cee1dac04588cf076a182c18382b10042096c2c98037002a1bac35285150efa))) (q (q (ReplayFast.packedGroup 6 0xc840218c3702960c1409083f7122500be02283290642010c1828ecd1e5a3c3475b8ee11c6606cc017826908350bf62168f330702010a178cb690d623484421803f00ae238435282d91062318c1578ff70d9a1adc35d82c30eba0a242008255044608bc14e804b04fa1af405d84dd07be0f341b982fd05e210b600a8734860b243c61b42f196d200fc36682d90d6e1ac435d82c310861d741448401017609f4690804b053a08bc11182af04aa3fdc02b88e11062318c35284dd07be1af41e6837305fa198c1f8849705e20e7432788350702010c7668eb7060a3c1a178ce5d085a0c8402182f1125619e2216ce5d0ebd0bf61f888750816101c38a82fd0e6a0c2e18583538be217cc193c92106022bd2185c9a30d822cac075811b0faa42f440542fd96560bf40d5830b06420bc4495867f06a623ba185cb2b1e92248c43888b90ee2420c09842fd96560adc44b82f111de12d41a942f1936e2f7449a8b0b1692305441d8bf8856f3d24491885310de03ac39f846113fa117c50f4289876a223201fc03f056a186c11c403f96d2210c161803f047208c4305821a826728f406ecadd01e21d042388327141100fe5b486b11a42210c13e82c30d760adc35b82d908021b341578255007e1f6c62580dd063e0a2414c821b089e1a9428a811505fa448c1e083c70cd206dc28c80f70266390438a8351066622e449982f111d504ce0db80f700f2193c09942fd807e1f6c5b4844f10861a9416c82c508020b0c157825518960374144829904fa1b343588d21022a145415782550512086c35d86b70d7a1bdc17e8373070e0f4c671864f026634cc07b4133826614d441a873c8267155c28d813306163b5c1348eae85fb1adc1b183e705fa150421681b7106a03dc39ec82711b51bde12a86bb10ea18fc17e90970cb319a428c42fd85fa0f9a227c84305b22da420082c3055e095401f87db1896037414482990bd60a743588d2104fa1aec35e80bb081e0ecc0ab84dd07ae0dcc1d881b7085e10442a0844f09b6069c1a8871507e9113e2a0819d031e10cc1fac44f1e9221bc39f88690ffe431472e83f512de107c33c8499065622e224cc8e50ca6238a227c043185630e433c88550ffe1bdc5d88d0517e90fd672e90c51e9225bc43487ff06020fd220fca3b182e2edc195869b164d0fd61fa832b15850ec643a84070e2a1c6403c81b72152063a144c2af0d62348435d86bd0c160ed48be80890a2a053e1f583ed070e11b2044c667036e053c26d81a7034202220a7c19d034602261a887150e2e16f40c7840700f100fe2008b6905860abc12a86b11a42210c13e86bb0d7a0b6405d8a11007e06ac0cb8195068a066c1448299043619a42f5814f0762107c044912307820f1c227849911720ca4021890b124a09ac49a4499887e0c5424c804316f227ec5b5826b16f9126627484f116a9113e4138381048102265b486b11a4200fc0d5840105b20654421819b05120a6433480bb0d7a1aec13e82af058609545088197029e0ec420f821b068a0b140448115059a318c7d4820f21e1022615782d9142210045b482c304aa210c413844f0112236a227cdd9102a2c94584441f880239741578b69108617ac3588d2105860b1435d86bd05b2137428a849907960b347d4837307e21d7c49c8e5d0ebe0d4a1d8c6b10d7a24220a7c5eb0cd2016c14e8875197e146438c82fd07e2149c5958b73029e0f9c26d84dd062e0d4c48688a311d224741d5891286a72f8460c816d17f90c5e7a48853124621a443780eb06fa2514416873f194a381433f8679005e113c32c908313fa0d4c20f428996d21ac4690803f0336065c0d5840105860abc12a827d0d76182c11a82890e7a0c7c0718515022a0fac1f785dd08ba11b465f8e5d005a0c843a88bc5134224742328b9881c71ac435e9040807f00fc11a8843053210045b482c3055e095435d80e30d4a0a2428a873d01ee0fac1f785dd08da32fc01689388513210c14c8b6905860b1435d86bd059a318c1da83e922fa0dcc333811f880e11b2071c03f10860a642008b69055e0a7413e86bb05b202ec62d83b708fa1cf418f905509ba0fa4328866708ba11b41888b2b01c6047c49b867b10aa1ca41be85f30641047e595831f023e0c8439488550cf630e208fcb2b00a219ec2f9885506fa1ca2028c30115822bc45738ad500a225ca071c0e316560c7c45c8289077a0cbc195889881c72cac18f8289077a03ac33c8855023e038a144c32118e630e208fc3bd06020cbc195896481c71ffc18083f4807f0abc16c8a1108022da41618255053a210c13e80bb0bd6182c112803f0d4a047c00d80e30a2a03dc08a8515053a1af414488db104e067c0d388b9001212bc18f88e711e50a2635d86bd10ea1c5438c8351033e069c29386691995047e5b4884305b220c46318fb704fa0a741578a110c1600fc35285eb08020b0c12a82c50d761adc35e86cd122a0d440cf81a71f5219a4144811f0e32126c26e83dd07620fc459583170ebf214c0758609207e251208fc351034e17ac14e871b0ebe125c07b811f065224e208fc11f11710a265958255053a21b47ae85190e320fc424d84dd023e17047a4885310de03ac4a2873f0cf2283c50f82891431047e5958923064230e4495867f11de03f460c811f17f924ae42a90df1855248e429832f0656) (ReplayFast.packedGroup 6 0x2b40fa81fd002e08a405d81e119a619a413083e906ea1a3c65f8009095e041413f81ab0226397472b85ed128a0c645d641139cba046c0758c290d86349418c8b96820b0a740898105103a06ac72e8e571ed235243048653128909863348cd3045608a40f0845d08da32fc00484af04c209fc0d582fd1cba395c36185ed128a1d4460742fd9cba046c0758c290d861f4c60b427f99a6400410e822b04520d44199827f0a360c2439c8749107a1f8c3c58da084ff09fc5a18bad16062fcc18d89ae84c30a74089881d0356041433f885510ba20b43c685671342301c2ae8b2e8227146c1c68932820b046c1c68c3481371374007800706fe02a40fa81fd03da07ec447821d045608a405d85010092026c35684c3020a0dd41e8868f19b20624089422786a620fa089c1e100f10416007822b043a07d40fe800706fe01240f681fb111e02a411483e9022604140c4c3411f8d041622e831f053a334c59581050642051c39a8c72828f26dc5da8bf9169224d437d8c14822702a466c846c820b117459580e3002a21d431f846c8137003c115821d03ea07f4003837f002e02b402481ed03f6223c28084dd01521b3426d819b0136069c7e340f1828e20fa04dc669045608a414e80bb03c2334c04d808712023e1c296871518f9026e2a1831f07e21554595807906ea0fa422e809b06421f4c5cc851d17c9026e071809b0fa6202c08289ec81c743147a4896f10de31c40754079965601e439a809b06322ea40828c9a8137268c075832d166901e645e832106323da45d140498dc6207c2f14007801e08ac11482d103f61b3400f80e704960e240038d7507d60ecc04d4007801e07ec00f80e70712092c10e822b04520b44366850909ee1a9404d83e9005e1ba403c800700920b941b94079801e07ec00f80e709ee142412586cd05a208a404d86a509ba07f40fa8c1100f1026e1da912306da1ba404386be80f3007c0738389043a08ac11483e9005e1ba400383730b2e199c52c822b03c210b42ab80790113010c0d78f3480f32cac46e403f987224ac33d400786ae0dc435f9029063a044c19e844b000d00be00f87eb0bbe047c337400f880600bc36682d916d21adc35886bb0586210c01f875d00ae348413e82c50802003c03c8233011205ac3ed87e901023914140818903063eec79c834d0b7e0ed40d181a708da18bc42680e30a2a0454078809b035e3bb473b8f251d3a19d408c8934835f30645fe854517c1026e0998f131dda3c7473b8f251d3a0d7c04d8119035e1f82099c11b0a3603e62f98b8281e339e474f8f1521ba3cbc25981191205022611986cd05b22da435b86b10d760b0c421803f0eba015c35e87c11062086c38a8c63094e0ed4140862f06e501e6007802f0d9a0b645b486b70d621aec1618843007e1d741ab80571a421af405d83e30c16089c1f083db079e055c1b986a507e201e43ed87e9010239141408189030605fc439834d0112069c2934089822a155c04480f901e230645fe8be11f1e2ee207ccf131d8603e475740f18236146c3d5830108963afc3398eb88113155c73d8f310f5e3a82040c715010101e63e088310e2e126a007c02f00f208cc0078b69108600fc161821b0d9a0b645b486b70d621aec161875d076a45f433381b706aa0d3438b819f0826063c203803080f3003c3ed8b690d62348404481150a2a210c13e831f005e1b3416c86b70d760b0c01f875d00ae1af420085eb0c160f841ed83cf06e604cc2058405110e397433180791c2222e4078804303623ca2078cadd1e9203c4180886910ce27744ed842513ad04ce14581150a2a02ec09984070cd20bf40218a3d1de23b6c1308eb285fb2cac7a488690ffe214c20f80dd06560bf424c83ab86022b0a17ecef104c63b6a099c1150a2a01e4708813281132da43588843001e00bc36682d90d6e1aec161803f0eba015c20083b302ae0f8c1198f4b04361aec35886bd011245f2007cb690d62348401786cd05b21adc35d82c3108600fc3ae805704fa1af405d84011fee1f0441888e10e2a1c5c631849b09ba0f7c1e683e3088e0dcc11983f11e96086c875840b001e0a2425a82f193762f845a68bfd07563062144c6c11656205c2f9837d0e5a1e0c117c9a914522db42118c06841f0c04586400f801e170481d86f110d206064a68a290aba27d205ace790302046474f402f805e1f6c5b4803f0d9a0b6435b86b10d760b0c421875d051210041578255044608bc1ab8d2104fa1af405d80b50cc60bc43528515022a0bf429a842d1d8a3ccc73c8eb1030203e408c8f151d3e448c10742fd885a045428a86631cba3ccc76c8eb10086214c13380dc85e302d401787db16d200fc36682d90d6e1ac435d82c310861d7414482af053a015c690827d0d7a02ec20083b302ae13741ef83d906e606dc21784110a820bc421683f485e31c5421990a9215d06ce459832b11c902d601787db16d200fc36682d90d6e1ac435d82c30eba0a2420082af04aa08bc02b8d2110ea18fc05a851503661962107c1950a5506ce891836308da0f9205ac2c304aa1aec35e83b302ae0ec41ec8372805f210c01f805711c21a945b482d91062318c1578ff70d9a1adc35886bb05861d74144840104aa088c1178d2104fa1af4178849b041e322438c80b510ea19a417e841106e60f24017801516ce)) (q (ReplayFast.packedGroup 6 0x3f140cd8fa919a206bc20c85c080131374067800f03da0b341da824b071207ec3f5837307e2182c002800703fa07d4016840b080e0024117c341030322ac1a64009a0761bc4437873f10d21e847f081e10f822cac38a88cb04aa21943288679045e339c0c0826304de386a002c007001e07ec0028009061b039c05481888613114449c42e7974234145f4429196fa309c61787131769057e7f385a70b922eb207dc9bb096a2dfc19780fa8013003c0f680cf059a13dc00483b30e2e01161aa819b208d001600781fb03da001c16881fd03ea1f0438b800901ce1df4002876b0ea6011204dc1fd063e07d41a5882706fa0db457c40458436039c054801f0f821c8438b871502be1f7c7fb8cd10cd2016c022829107aa0f2404d90da85233fdc22384430786105404dce3510e90116236840d0a5a10b4022809b115e23e439d87b90f363b8204dc14d0135057e10d80e70e421c5c38a822d0bd602a400f81e114223344334815f05220f041e98e35088621d41864291a1b6111c43a83c71c69057e595801f063e05d4236840d0a5a057c45788e70de61e8c276826b186e3434615426b91ee3f9c0b9415f96560a4461b80430482052c1718ec6800b001c3e0800f03da1c5c00481fb03ea07f4168877d055a1f0438a87170e42039c04e801f03c228443a98cd102be00147ac86e3076e136c097c19b0093069c1a6400589ba129405d823707be0f341ec844700921034334852d000a0c7400a833d1855001604d812f11ea19cc78c8ecd1d023c8c171800482bf2cac26e85eb0c160f5c1ee8669088e1034296829106421f2461b4009819e0b341c490d2800f001c078800880f321a4437882d0ffe1cfc03c40f182b20622004c00f000e203c3ed821d045207d466980090d4a03c46ba8115036e03dc0adc137029f121429a815b0c522a3a09bc5570a3639dc76b87f91d8503c6004800f000e1f6c11585151a8a1abc07881b71ffa069c69640f1801e001c00480cb19a61a9440780f1029d044e58185ed15f503f608d8cc7161903c6007822b0fb614546a28f6503f607d40fe86070dd6087411481b70cd234b40cf811304c203f4078893302be0da41b083c506121ce43a481370e6e014c04a802b1e1104de3dd81371b71057e1158d451eca1ab435586af0c0e1c84375821d03f6057c2a083871c3a063c0dac43306e5057e07e827b08da104418487390e9220f43dd87e3026f1e2c09b40f18eaa03c4436414f801e08ac00387db001214543528cd3043a08a46a28f65036e34b440e819f0a3639f47648e8b0fda3b72078c1b7036a34b2004c00f000e203c1158229076610bc0a7800f03fa001c10e880f0456180c6bf800901e21cd2043cbf11a0a2eaa004c00f000e203c0fd81ed055a0b4400440798cf216ac24a8ba080131374007822b1afe087430183b319a61f6c114829d03fa07d40fd81e10d9a19a40db8079103a002426d86ad0d9e021c0af8c39008622dc492826b1261057e5958f4910d220b40488c2902be0b72048c4b9194a24a2004c31309ba0ecc2a184c30d7e0d942bd83e908ba00247a48c390dba2472043c3b10a3101e618984dd0766129426584bf06ca1e542bd859707d211740048f4900863a947868ddf1e463c6404882e6801321a4437882d0e7e169c33f8c28800f003c003837f0152062400440178a2a045407b88210a3621ec46a40098012021c00380170c0e0eea00bc00f19a60024043800706fe07d40fe801703da07ec447821d045608a405d81e10d9a145408a83f91122175403c83bb04f214cc188913d002a066c0d380f7104e236213cc46d178101e608a85151982058c12b8d6106ea01e212bc5911995058e2ab8015186e06bc12b4009810e003c003837f015202b40fa81fd002e07b40fd888f043a08ac11481e11afe0edc0c48cd300121304267819b034e155407b8279165622e42bd816311aa209c6378147067a24920b1c31f1122226c19786f50ed2169c47b89248013003c003837f0152021c0c48cd3076e19a41158d7f015a07d40fe801703da07ec447821d04520a740b184d51ec60d7c8b9874b00110d7e665842d11f222420b1c00f000e0dfc054808703120edc0f681fb111e07f41158d7f063e0a7416880bb03ea078436684dd098e058c3ce8cd906be0c9e5b3838d07460c9c3c38a270856269a1d1c5ed0be626b4517878708550e3641f8787136e10ac51c435f801e07f40fa831f06be0d2c1be8b6d06da1e1c602845f18e50db61de870116790d2e0fa81e10b2a0d2c3b4870902090d7e0fe81f503c203ac614834b8b2a33943b488690dea3d243c34163845207840b1831d067a30ac193c5f1064d0cf62f685f318650c7618f814700a21f520b1cb2b09ba0c7c18984bd0af604143b485a706fa0ef4615410590de1bd47a4832081372cac07583bd028d021e007800706fe02a40fa81fd002e07b40fd888f045608a414e80bb03c21b3404d8d7507d60fb41ba83a3085210d421b808702c620d41a58fc70352334c2ab882f0ed638d465f807911f231bc39a409b801e001c0f681fb111e026c28a8721020a0bf60cd8c7c820b003c003837f01520624082426184c209fc2f68b8c84ff2fcc2a28bd484c3303c2f68c068227046c07e8936820b003c11581ed03f6001c447809b0a2a351435686070e421bac26e837f0152) (q (ReplayFast.packedGroup 6 0x1a61a781330e1e1d82018c6cd001e07b40fe82d10006001c00281f5106e038400486a5025e051c6ba86e9022a057c034821b04aa067c09b86691f72037432787e706aa03dc38b8031031d03762cb851880d31ba407081150aae1a9441b816b05a202ec366834d00d205f40c1884b02da198c12d80dd1cce12a47718ed31c463c043d4872a81bb04542ab8b2b02de06bc28d826101ba0b7419583aa82df3b5c7768e8700ce38a20b6c597114d057e3b087030821051e6ba86e9022a155c1ab811b1cee35ec4258f1304363b0c33482e308963cc2099c54102aa0d340c18444825f0024352800301c2003c0fa81ed106e001400380bb03fa078426e85150c3a348443087df0d5e1ab436781ab00960f641e683730cd20fc40978f5d0266051c0af8b2b02da15940b7885a82db09fc7f3882b10661d9c3c48d4f0e9e2f6a0a3cb2b180e1b0c5e38b3318262e6c5798a1f08e215fc15c41338aae2cac08d8a3b0266051c692832b1695051e578891b057a2f0c0798e7e825f04bc0a38c0702bf2f345f6816d124d051e59586c3028e057c2b28d2502df208c571882d1fcd057e3618b2b0a3609fc7f388330ed21dc43c686f50262461c58b9082828f2e6c5b2872f181d04ce36186c5174104be08d8c17176e32bc5ef4009800603c4001842f001104663298c1e81f72cdc1958a22810f005460b8bb71852160c25c8b768013003c0fa81ed000620dc1d980e1000a001c0fe80fb1aea0c1c0048c45069a060c1848c45010e198c021825b1de23b6c08c8e1913c104661a68f01032e0b8473d408783c2229c05d8087035631141a6400981f635d400180e1001e07f418f81f503da20dc1d98307165600140f08009023222bc47e817311a223dc135882b0f460c043b3812f07e23aac1ba900f03ba06ca097cd4f03661bca08cc015076602ec7a48869105a1ffc42281191d560dd42d5849518522c6c5018b9d05ae2e7a08cc0bb07e2046207dc00f03f607d40f682ad000620dc1d980e1000a001c05d81fd03c2137428080fb00a2086c0d182550cd2051c09981a709b61ab409741338a0204ca0a3c5970bd2146438a8fa1010d04ce02183f118561cd422b8c36810f101c61c813316fe461c411882d0ffe021a099cb9916c630143978c0c810f021c0998fe7124904ce0438fe717d630146848ba281f7137400781f503da000c41b83b301c2001400380bb03fa078400480151e9221a441680fb0d5a086c08c83f1025f3aac08fc3d907ae08da08cc0151e9221a43ff882d218a2cac4b7841f02be2b8c81f8c2481f7003c0f68009000a43140fd82ad000620dc1d9800705a207f407d81138346069c26d40fb802a1b341a7834d0e1e06ac0cb86bf09b616542a19035180d0026366800f03f607b415682d10006032c17287030d7e1b3c40783b3000a1f6c00380bb03fa07d40f080510346095433485e9197e1c541aa819b09a613741138b2b1e921a4c434882d0ffe00240af8a2906562cf2004ca3b05ce0cac6528b40800b000c078800f0006203c0fa814f00061f6c30386cd001e07ec0f682d10196203c3058005022a14543f5800703ea155c004802d1b2606bc7ed8ed68013182c381800901f61f0c45340fb8d5e0ed43058373023e0f92028c1b7069900261da836522fe1792002c8b103d1000e003800f03f600240738119001e07ec004830d000a155c0048003001e001c0fd812f0dd207f418f81150a2a07b410d86a5017607d436687c10e1e240402881af1dda39dc76180fb05c60d2c57c4051822a145400781ed04361a940fe81f500a2066412a813701ee0c2c04dc22d0169014600781fd063e045428a81ed04361a940fa882719a204dc0288113013504be39087c08007003c0fd800901ce001c00181198f821c5c097913c800700240028607022a1454305800f03f6039c05486a5000e02ec0fe81f50aae000c0d78eed1e5e39dc0c480fb8aae145408a81af1af20c7c19081470cea0bc43e981191239000e004800f03f6039c0548189005a164438180050aae002400781fd0c0e045428a860b03f6039c05480ad0d4a001c16881ed03ea1b343e0871501f6066412a85e9000604dc05a8133060225d4508816e81f7003c0fa8009000a181c08a8007005a1f0438a85910e0614540fd80e7015a1a9416886cd069a06ac66885e90006015641388de8013001c00781ed0496033c16683890012126c38b87c080130024067800f03da0b341c4824b000a001c16881f503f6137428484970dd203ec11786e905a21b340ed81af0aae1ba43e085c10e1e1afc1b8859700aa198c0218d931fc23bd476f82651c6103ee00280090a121ba424b84dd019e003c0f682cd0496001c16881fd03ea07ec0f080fb045f284c1b88ad314b103ee36680fb03b71c1c42481da81f71f04595870f0d7e165c00a88dc8013033c00781ed059a092c002800703fa07d40fd86070fd60ed413184dd001208bc1c48373017603ec137834d033e069c7d4426f832a066c7d440fb86420fc407d8c2b186e3f6c71f40fb8b82101c7f080fb03560bc2004c00f019e07b4166826300120ed4125838903f61fac1b983f1000e07f40fa802d0816101c117828884c70ed4305838903f60fac1f2821f005d0026007860b0c0e001400381f509ba00241178263069a067c0d38fa9035e12d47514263832a) (ReplayFast.packedGroup 6 0x6ec1a840919572429c312408796561d7a02ac317127101465958316809b2da442184fd08fa0a642078553037615c200bc805055e003e3938b11038214ec43f819f034e063c6ad843b0ae9003627e81568007100c00182d50d623484162800f03ea3e640fd8fb70d761adc35e8c5903fa07b4366800d0d4a014412a81a70012086c3348017010e1f6c28a811501f6013411b805507920da40a68f411872046c00a8f2e80ab01547a08363080a022623680ce80ab05ac043819f013201542a0818708da10440af814d023501560cf90fb03221f5c1c381b4809b045428a81e10bd608b400880911271005e028800318b23e6400781f505aa07ec7db81ed04aa0024334821b001a069c35286b11a421aec35e81fd0332067c00b8369095e146402687c10e2e0dac0448115026e058c04d8010809b4004216804c802f000c16a8051033e31647cc8199001e07d40fd8fb703da09540048669043600340d386a50d62348416286bb0d7a07f402a80170f821c5c2938089093a045409b8011045a10b405a40898a2a047c2134017801e07ec0018f9918b20b5435d81f51f6e0b140f6805104aa00243348055033e066410d800d034e1a943588d210d7a07f411582292002022428a801707da0fac27c84ae81130b3c63190e680ab05bc43285190e2a0d8c3e0846d045629e2004c6bb0d620ed430590eb01e205bc10e821f0012229a028c0031f32003435282d50d62348400781f503f63edc35d86b70d7a31640fe81ed0d9a01543ed8515022a0384044836901de096c02880fb843a08a4008815a81df1f3431f815508da08ac114854681131454028821d19a603ba02ac0031f32003435282d50d62348400781f503f63edc35e8c5903fa07b412a808901c2086c02a822b045203bc0088ffb07de127c2368115073a04da02ac34d029206ac0ca819b093a149c08a805481df08ac11483eb00220e2408a882711aa2242070c6bb0d620ed4305808d21d502260018c59001e07b40fa8255001a0b543588d2103f63edc35d86bd0a2a0b3c63184a10e320524115822908da0fa41b485bd02ed003600182d5001e07ec7db83b3001a1ac435e8112810f05bc432819f21fd003600781ed03ea07f40fd80031f320b5462c8fb702ae038435886bb01de03ec077825b1a4213dc26e821b00a210bc21682290456198c00680431e0e393c7708ecd1bbe0b7c09287fa801b3d24437873f10d220b48628e5d0766078414e822b045200340c8854112de021c20886791d560dd42d58088801b0ecc13d8387001a3aaa07dc6bb04aa21d438a8a8c81df0ecc04682ba81c31ac41d986bb0d7a03bc0898d21076603843338015229e1cd2077c6b107661aec35e811301dd03c635d86b1204d03be69084f7063e13741d981e101c23974333914f043603bc1908c390086041439f8679053a047c75583f1060903be72e88dc81c30ecc046825510ea1c541a8819b032e136a046c60b0bca087410f8f4b114e05bc004c36321cd000e001898b0011019e5fe8b7f185610c45dc4009801203c400187dd001e07f40e7812f00061f7400480e100ce045428a800f06860232048c5f70de221a44168091124d023616d81f503da037477f82551db203bc3d687cb21663a240bf8195033a023410e80b481df40743cb84ad06063b1410f812881bb08ac1108acb0699033e1f2822d07cd019e001834300cd022608c80fa80d33ee411582290625019e00186e70012032c00782d105ee088410e821f069e1c3c0d9800f00061b9c16882f7043a0d3c3878155001210740c2819503ea3f140d582171e96087c11082f9019607ec0fe81ed0d9a137426284c9097e03bc436859b06ca0fa422e806900061f7400781fd001203840b581f5025e198c04480431e0e3a3c7708e3300ce3bda044c08916ea1b445188bf3185a307c57183fd17590226378886910e220b43c685950ace301a004c003001e0b44044830f0efa02a4056800906861f7408a8515039e082c00781f5200e0bd4110821d043e3d2c1a681550292066c43a86690a4e033c28381da819f200c31140898112000c19f800f112608740c040898112000c06e86af0686033c00781cb0712126c38b814906a2087456541db835e010c79841b383da1b340e5875b13cd05be20388408267010c0d78fdb1dbd037606e800e8113142426e80030012073c00781fd03ea04cc1a18088829f232c0a3c6f110d220b44b7837d1fce2512052cb2b115901361158229068a0132044c6cf0d5a078405282f5044208747a5834d02aa21d4334826f033604bc04440a58d9e1ab40f08197033a0694179834d06a23ea41158cd30e2a21d433480890a0e06bc0218f051d1a3b2c0528ede81132cac45680888267003c00180dd85a20d0c06e404d8aae207428d8e2f1bb63a8c0268e8a81bb037420e412f8a0e1cd2004c003001e00241a1800f05a21b9c06ec19705f100c610e916480131b9c16883430839001e27b838907660faa001c40300050016277891e8007000c078800f03ea07b40018837029e0024352800301c2003c0fa81ed106e05ac002800705a202ec0fe86cd0aae04bc6ba81150dd2051c0188387051601a410d81370cd23ee4425876101ba060c099815f9dda3c747148f3122523b5a099c1af04c23d2443487ff06022efc56c40dd8aae0a8407b82610135))))) (q (q (q (ReplayFast.packedGroup 6 0xbc02687190c7e05540d38255001221343ef8b2b009d013601784dd001a0114001879f0b0e0b543588d2105b207843b780d7028601640b685c306d2102c595804d1e9608dc078804e809b05b41b485970bd20134334404f8bd6019c81d814e809b1ac42cb808c805f003400182d901ae050c02c802f0e2a06e409d4045a2ba000a006c00301ae050c2cb80210b0e1e7c02c86cd001a07d4168804500ea01341a7835504aa04e40b7846d08260da4828404d8b2e016410e822b19a600bc0b7805b0e3232cc05d801f00421c0c26e90bf0666069c426846d009a1ba45348940809b2cac18f8597076a179431586cf06ea20640288b2b009e013203ac00d008a0b440fa800301ae050c2cb80210e06016436687150e4200bc0b687610dd2182c11b82550bb617a2017c597043a08ac66980750b7a0ed41b1802f07d10116168800301ae050c00f87030d9a12041d98503010e1c5431f804501ae08ac236835c810f07d400180d70286165c010803c80eb007c669886c801b000c02c800d055e1614320800f95b608c2006c00300b20034007805b8372211a02acb2b117a0142007c00301ae050c5b4800d001e165c010825502de1af405d84dd027242fc19981a7033e11b465680030f3e161c5b486b11a420c7c595805506421be44088bfd17c230644dd8fcf1699015659580030f3e161c02c8b690d62348406b81432076013402a82990bd60ada02ac31f076a182c1f483751032013e37885f306fa0c645d2404d8236013a007c6b10d7a0ecc281808509ae069c591400d96d21ac435e800301ae050c2cb801f00421c0c02c86cd0e2a1f342e1836906c6102c0b4800d0aae003c00883eb0c1600f612a8874802304e409a81a8801f1c542cb802104aa0d1c2f482970cd1003635886bd0a061a1c0d280848007100c00186cd001e311c3b78f9905b20b5462c81ed03f61adc358800d009a3edc00b8d210d4a01d401e803f00220e1c1ce8467087e0fc41b480cf01321374199805512722ff458780ef1771015600a80868023005c0f087270c9e1c6c02a809900b624e400882291f69016e72e801520760fcc45640558a5e078439384dd0ada0d5411481231272005481d80a4807f1aec35883b50c1643aa01ec00f0ede000c16c81fb0d9a3e6462c82d50d6e005c3588d21188e07b4026800d0d4a3edc16286bb0d7a1c9c1d4803d0136016c02a8a3d127200441148355035600fa02ac3f300a9026e205887880b713743938055147a24e402d8cf50245015681d8b2b03c21c9c12a86690a322dcc1b1809b0356032c1a980550fa9026e18f81e106aa0a74115822907d2117404d403d8e4e0ed4078821d06cd003e001800f007a03861a18b10807b000c007803d05a21c9c0708003007a07b402640e18efa0d0c05a40cb9656051c02a8936816b0d3c012c21d05e9003e01e81fb03fa07d400186cd004a032c23188050a1e08741158229016a003c33386ab0626178421640b58d9a1c0c00b4025800600f4393802504521f0202dc05b127102765fe8b0f177226ec28f8b4c80b706ac27e803e80ab2d2c4dc8bfb0f022eda027c0eb169626e45fd8bb70a3e2c3201fcbe116fe30ac5dc84531375009601e81fb000607b402680e70152062400187270f8200f40fd800303da013407380a9003e07d439385c505a21df40fe81e1043a08ac669803f00b6013c02a8024809f1c9c17e402583761ef418f829d013a007c393855901ee31fc33487190a7210340ba852d1ac224cc2528025002a2d9c49a83a31249009642f87b311da045c0158025009e1954740405b80061ef439381bb1336000c39380f718fe1c6429c840d127220bc296802c807f00f411581fb000607b402680e7015a02a40fe81f5007e02d4070852700b5038627e801f0ad614e40ba8ae4816b1c9c2b48c7c80b70a74168877d03761ef426e831f03c21c9c2ba845d08ce02d402d8938816b2cac18f809b864e038a02dc327103900fe01e81fb000607b402680e7015207d439385c505a21df404c8345034e00fc02ac52f227900fe00184fd04561ef4669821d053a007c0f6804d03fa07d4393803f0aea1c6429c840d02ea20bc296802d186e09040a580e1127100fe27e84dd0f7a117423383d11c76194401f405186422cac18c8bb8809b14dc0df824b187500f600186cd16d21af435b86b10d760b0c0ef80171202015c02682af00790136421910d0f6900f63668b690d76000c35e82c30802210c0ef86b10d6e005c4808057003609f46908727053a095402686a5007a02641a280f718fe266c0d387190a722cac2b8840d08ba20bc28c8939005a00540718799011623ec3b681dd120900f6421800308021b345b486bb0d7a0b0c0ef86b10d6e005c4808057009a1a9412a829d006a006c01e8d2104fa02ec39384dd0136067c1a2805b034e02d414c86690bd60f742ba85510a722cac665841100aa0c540288b7e816b137442186a50d9a000c2008b690d6e005c35e82c303be09f43588d210e4e182c11a80b5078a17742ba855104ae330429c802d186e09040a580e11146243413988fe81c30c540798b58816b137435e83e922fa1174233856b0ca2149c01fc0b5007e24e43508936807f2cac0708321007d03be4dd831b1699038607c820e816b207442f88ed0cfa215c435903d1271026e00180998e4e) (ReplayFast.packedGroup 6 0x12343944095884209b41f88094800b13ac00240958ca22c72048c4ef1265023e2f58fcb00290236321860d0fe5021e36086f312de200434c86d30daa123c56640858d822162040c08115c21b5c58040818db21b6c5e940798bd6175c00a4075821202e2033c3970c2a163a02fc6af1ae1016e3fa83d718cd01560e4803504e9014637888690ffe20b425c8ca5179e2dbc82b8ba6809f2bf4192404d8d5e34aa01fc76d170d00c64548121025a396a016c6bd0f4900a65db90051765009e37f8b90804b0da41dc402390a21dea010c21b04690046233863f1ebd003640d820880131c0c3f840038006016400485110a490026006800914661482006c00300b2003466188431f320afc3ee80c7004e1c1401081cf002217ac01287348023000c0068f9b1456035c42181ed1f32031c0138023001200440e787dd00420c843cf87050176078415f8cc300b200a472e8043009a137c0164023873a008a016c04d0521009e0088003001a3e6406387dd057e210c02c8557004206bc1fd80270053186c012c2b50f0a00948384027800600343ee80211986035c013814303e61cd2013c00d0fba004401081af0aae00244218a2b1b260b6c0018111039e198c0218f351dbe08843fd8eca80430044001800d1f32031c42181e1001228ac15f8f9b19861e7c02c802d0a0e008430d82b50f0a41c419c8025846e04e417781b2804317dc72e848b0742051a008c003001a3e640638843057e016437385032236314c0eb8349006208843e281b2801b003415781f5004100360148003080600242c380d70286016400680d3004e0e743cf8d751cba00940f08011064230e402187350099009601f80290006100c004858700b20034069879f1aea0c7c72e8021053a0a6402785eb0049013e00a83a107010086014800301ae050c0108059075900fe004800301ae050c01484030b0e016400680d3004e0e743cf8d75063e397401f81e100220c8461c80430dea1cfc02685eb15de117433d829d18c9013618f86f50ed21be43b38cfd009e06c459d8c1d05ae308a008ce5d002a431445680110099013e4638f691f5632941bd8ba6809b005472e8c2901d601344638f6906f62eba01fc00301ae050c1d9800d004e0e74010848700122da435884d109ae069c67b88b5055100a600180d7028601640068027073a161c201879f0c1609e2013c003080600346ba879f0b0e0c7c02c80d301ae050c0048e5d004e07840fa8029007e005486288ad009e0046008831f1cba1be437a87670ed201445ff8a05184a0b5c59e4051802a231c5d98ca512bd00fe1908c39186e30ac19e88c6805339741da860b005a0fac1908c3718560dd42d44027801a000c06b81430042100c004805916d200fc013821b04620d1c1a28846804f2da416c800301ae050c0108009004e0abc06d808120460a8c1a6402780060164004840301ae050c0068b69007e1aec35886bd05b202ec6ba879f0b0e034c0888027085a155c010825b0cc6007c0b4831f1cba014426f83a1064206bc021805f1d6a0c1467e8edf1e0a37742248293005202543ac40518aae198c18f8e5d020a01543ba81db06ea397481d875f115a214c37883f106fa1d0c4a280eb0c1221a443383730b4210943d49076804f0ecc04281a509ad00961908c3900862162008c8e71409003600180d7028600842c38403001239743cf8059022213742818513063e0044243800d03c207d402d839d1fc201441908c390dea1cfc03381a7033e199c0d184af07e20da41b1846d07d217ac305822b008628f40128679053e02ec013808e80cf000c20185130b0e002400681f50f3e140c02d80d7028600441ce8e5d063e13740f0805106421bd439f82491872019c02185cb053a19e433d8b6703620e8c22f87bf04e1019e00180d70286100c1da860b00ce00fc16a406782720d3410e85de8023000c289879f0b0e140c26e8009001a07840fa805b002201441998321035e027202dc0d700b2079a008c0030806161c004800d03ea035c0a1802104b6078428185570a26137400886630266014672e8015207622b2008c00308060024281855701ae050c1da860b0b26004416a86b121d5004600180d70286007c0b48010801b000c28184030a26137406b81430042161c004879f00b20b645b48f7b01761af435d8667001a086c11882350bd60f2c1eb837307e20abc012c31f1cba04143bb875f008602443b1400d876a182c8be400980060164004840118b2100c006833f20d600bc09c8135004a0d32027cbb709d6305a026cb6109d62d42022c46d07d900360068009000601641a082c1064a00be0ce8195028100360048c59000604e400683410699003600185130f3e00243188c59026a140c26e84010ac2091c519821d0456003438a8341217d003614e82c1209e0d042cb82c10e061b3400686e90ec20ee2006c2c1064a051418f8597076a17942f186cf0ca218b433781651c3e0dd41c3800d035e331c56b8aab15d1003662c80bb0802078400680fd0be601145f686ff005d01162f98395179a2fb45b6845f158900be62c80bb06321bd4124850d140d003603c86f08013000c004884321fa087443e40098006035c02c8403001245bc0f34009800601640068877001a0114001879f0b0e0b543588d2105b207843b780d70286007c010805909ba)) (q (ReplayFast.packedGroup 6 0x28402a40a58172041c28388430d8204dc06b813b21ae21ac0524137820e210c09b807b0172141c46689d11516023c36984e912de141464341378172053c00b81070a0e210c45f815b026e1a720adc8bf20062a8c1698a7f06f629ba05cc017020e210c05c8aa281d701ec00040b9820e210c0a5814f02b61a7407580210171056e08388430296141c53f88cd14de0dec277802282af14dc36582b504861a320a7c1070286053615a872708d6186c335868c82971c9c1d741478c1644d20a1c2b50c0a44d20a0c69d1a0e3a4a09dc9c5065e255a052c0a512c504e60018ab0826f03ac3e780b98b4a02e209ac84500aa148c554413381d225bc3458ca6825f0c042748a448253115402c8fa682430c042778a42820f17d4082c003207103f62cb816e81f711ec41c40f989c61192078c00303a503be30a858c81db088432e40db859219b2063c61b18d502de44a832d1175028e360886900aa11fc31c8a6706f60b4a035c0a314d501564a990c914a500e61ba8426803709440e4803900aa006c3fa806b0d76413459f406b881a01aa048c6cb0121026e53a809b1181028e54b847f14f5026e277884e81231c0c3208c98811f258c0328a6e80cf097414040298426093a011c6c1004621a4378869521ed008e3ff809a802f005c4bb80230052162434485fd041a3fb4372914b00ce030c12c80f907161b247cf80b71a99019e37285fd20ba070426c4029804600a41cb80a3004600a44bb8003011e031c03384dd01b500a60118977002e1854014864b091211340f880ed01e203ba014c017068625dc01180171622030c001809101f6096414e90710c2a023c37586c10cc6397406d817311fa22bc01486791dc23adc42a82670e5103ee30a82390292055402b8135047e401c053819d21f5036e0618e5d0d8203066b2809d98ba4112048c02312ee005c001808f12da06f430a8059099a35040c585f7012213740948c9d19da1c5411f409181863974022c11712dd008e00b89770242005c022833f12ee000c0478091072e030401180670912137427b88d30bee0272060c0fd0121026655689d105ae298a048c017008a25dc19f8e5d0132000c04786c101220a740608627055e03ec097817311fa215401486788183024414e8099002e011419f89770006023c3138129055e137407d4091813225dc001808f0c4e198c06080db01d205cc47e80290c2a024206dc6151a81030600b804512ee0cfc72e8003011e1b046b28869025e192c0768280808b011406d8045072e1a244bb80170006023c3608d6510d21854244807b0212030409740fd8a16019a022c09912ee005c375810509ba03f4022811f022903f6082809912ee000c04780fd01d205cc30a862711fa198c01480919c9e049c31b40298052194c04840fd8132041426e80170006185402c8d410742041c8a087c7210203f2082c977002e0414090d05d17010416099809912ee005c001808f0c4e041414e82af021203ea082c615024208e40aa905f020904d62a683db0b6d04ce00b813502661a242fe83bf22e904d600b809912ee04cc022d05d0bfa016402290ca8267005c04c89770006023c313861500b235040c58235053a41e407dce5d0d82234c097896f10aa03ea097c8d30e51026600b8343013104a61a2861500b205041768234824b16041984123856a0232090c615047205548bc41058c2a08cc03d8f890209047e10b81d48237088c0a041198e4e3d6a08bc0c318b903ee36880fb16e9044e0e0853b1ab10426163833f196e3e24027410581d23b647588e2b1c9609a48c640fda00e0bd411285b881f7303c3548c308047008c3fa40f985920862077c1f104b903b619f901e81cf06f488d40cf836e38da00bc01700330abc2cf40178006294400c8977002e000c04780cf07fe03bc06183010daa05ac36086f110d2039c0618a5d0d461ca2067c08f000600640b5801712ee030c36a83010c4e033c07381d11535039e52e896f0de2025c076886910de21c43d0873f0f1a220c4448562802f006407386c90e22005a078c39b07160572051c53f014616d474a40ef8a7e46042bb8d1681db27041958a52819f084406740e783821b2443f86b30a9a338c1ac4097812e271a04ac86f0e7e21a43d0809481a7195c4ab40cb92aa432452a40858a62179a024c727009215ca011c1c70c8d006600c864b1c8a113400982af0045006631380cb12ee000c0478019010a1a74067caad14f62a5c52786fd119d011611a86210089021606580190c2a25dc001808f1c8e2ab406980cf01ce016411c829d010a194c1d0837718d9033e07584eb019e2562073c8d1060218da010c0d709de03aa00cc0d309ba25dc06580030e8e40e430a81c300b21a9c64e83770042006407640d392ee000c04780e71fd61bc4069896281d7270c1978954817302e44a940e79c8e038e7f5896e8197189c06580db89ba019a06bc8a5065e2252067c32f138d032e4bb8003011e032c34e8b31177a25ba065c0c712ee000c04780cf0196196c37840cb92a621a405c80ca819f000c04786c1019e3d2437886890d2a1b5454d837512ea227c4f140cf92c621a406780d390d61b0405240cf8d82391c39440cb8d821ca437e8b7a818f18541cb85050b1d02e619789c0814b1c2422d89d0813b25bc37f8a928073072401c82748137) (ReplayFast.packedGroup 6 0x296a016c0290c16186c00d822100821b9c0168fd9008e013639380a0808f141c0268003008e032c749404d803607840028c848083000c283859d008222743938885067e0152020c5f7003607840018507009a01048af867700a101060018e930082032a026c3a11909010631c82b109ca195a016c6e7000642ec07f8fbc805300a402082af005a0f5c1f180610462084c157853f084e013402b8355069a1c5419f806680af060c0be906b01d90136157878f030638da016c029055e010429f8057005a084c02d804d0461015e014804103d600b2020c06d03ee015c1cc80df0081016e164821320b500b658f91148053000c157806f0c9a0e44014802d191a026c02d83e307ba071c0b3806105023eec118402d80de00a4326853d0722182c41485f7005a0abc0018507205a0184722806300e201cc26e83e30de208c443482130efe109c63a80bb015241ac71b81ab206a268431c817a80e7076439180f480530e445f3802880df006c030c34301b9011615790fc8053193429e839100b2142c386849b01f6032435c86bd073e1a141098029046209dc86d402d8c16186c00185070b3a1414231889d055e00b408c814b012100b62828537000620a41c881d901ea054c21e865e804b000c0124005800a43ba012c089001e00945af9039001e06f402280d5005a10e2022c0a3004a003c0de854100e6063c0cf8516804b40e4007896d001e00940c98025014500b60ce813c804b40e40128c95001d009681c8245001e00940de9038804b1e1481c8061005a003c037802506820e1c05b402da072003c0618e5d005a10bc81d8677008900b6071800f01860342012c7852072003c2a08061004a05640c6402580c2003c03780870a8218fc06282e5068202dc203844502fe0c94012802c80c3003c2a08083001e01bc04380c505ca018406880e389ba254433b40d1965631740714087a072003c2a080832072040433b80bb001e030c72e8117010d00961da802480df034403740b98c6e13bc2788a7480c30a5403086691e96334405c40d78a7e11dc7e984f712220e2405bc12902b901f623c829a801f000c00785f300fa2094558400f8006003c06b807d027602dc54d40d7801e01f481c8a7f09d6091454d400f94a21b5403e86c32072258c007844115361bc443480fd0de221c43c688691026026c54986ff01ae25ba007ca510daa01f4361903914fe258c3788869001e03f655684b90c8a078409b89d0801f294436a813b027e2a6c81c807d0c7e0294128800f01fa07dc3a640a599ae0a1437f80a5152504fe52886d514c6258c380832d12dd04ee81c824500f904de326800e826b1374646412984a60c8a078c4670a720e443ec85051fd21e9c2bc836f1f8a10fa05bc4e5016d035e0b880b790522a2a052c533081214a2007c059055e003a04dc40908f217640d0912080fb16740018a6f00fa02262f785f3002a2ac40838a4b018e231203ec96300fa026c196801b0146335c81c8a6303ee07ac1578f3d09260d040a4407d8136006c0f086c11536028c81c8c8509ca13745458059027e01f43428389000e0ecc30d808880fb11dc27981e1118e2ab438186cb01e21b8c55480c700fa2ac204dc09b19ae227481c409b8036078481c8c850386227426e8fe113a2019409481e114fe05441bd8c7b1ed101ae64e8fbc801f0a5c00740478c7213c405b401b802e041400d86ef0036029402380d7013601ac5b284f109ca23c45ad846d0add026e0018cd7055e0a5c042406b81ae011c052801b00d6000c360809b052e02e414e821505962ac454d8a9308be1fba06bc00314de006c09a84e501ae011c26e806b00061b04558896315522a2c22f805908ee04fc279813713a20cbc03e413780060abc19d8653155a01dc3c7407d88be258c4e8807d011e077455682e5026e1bfc6458c830fee2a4a09bc45f19f61cb467e83750f06194486984230e323fba09ac0a500062a6a06bc0a50036026e0018085953613c44664047814a006c15a8003153613c404d88cc8037021400d80150be6100c06b401b826a021400180a515622a6c5378963065a0cbc53189d1055e006c38a815506aa0cfc0d58feb1f02461a00dc00300d602144b1832f13a20cb4531801b155a0abc09a8ab10502418411d80470c162aa209ac08500d61b2c0018a6f12c60cb41978a6313a2006c3ab82ab155a05dc549841107ee186c78f4085810a00542f985ef00062ac455481078c761814330408580d6000c0528a9b14de258c0428ab1020e06ac0d688cd026a1bfc34a8a930de20b4c1ba8be6826b000c4b786971fd6133454541078d8233e48c386951f010216001808512de1b447f581431551021636586ff0e02391c5498a630c760212082c003154501ae0358003002e2a8a035c06b00062a1400180a501472a6c53f847f14dd01ae03582b50137186c6a0406b8006005c551800301460294082850700d6032c376809a8197000c53f85a514dd028e00180171546041483981430006029428380a31aca1a7c04dc6370cca13c404d40a38d8221a405180ca81af000c0a040a5814a272408340b980b24422052c1070e4e0294050c3431109024655188cd0bee1b0402a80911cba2ab40508e9301a613a486b824d10d221bc39f8134814325bc2748a8a80ab1b040ad88bf01a6400c43487ff0196))) (q (q (ReplayFast.packedGroup 6 0x235c34180e91c9a011c03d8001137601340328a6c809b22dc19b812d0549011e0218bf517e2285c0928b288067001401c8d1f0065009e80a80268073001400489c90e161c9c01a89170fba1a0c0748615004e28f44dd8b7f006f0194075402da0d60cfc0ce80b4804f119c2d18649072625f47af40059536262c004802d0a0e1b0401c86e7006e01044cb90251cba009c00280c0804f20a41a180268073002401685070d8200dc2fb8ab115162aa427286f110d2211401c8e4701321ca4022c0c319ad00e643487ff0c3e0dd41c983971aee02545a940378d921b940f99015006e085c2c490cb0072005a004c0091545010630f8977131e0e2c596403980a20bdc59685d101660ba201ac6e5006e0732019c009185500be3bb82d6803f3ecc00f833f16222582004c003001200b63ee8ab280531b9c4ff402789ee11dc373810d232211b417a84d703360ecc71b8c51044a00ca011c4fd0021007600e87d080432abc2f68aa6803b0074419401f939e0cac530401d8f121242006ca991f3a29f2003c00701b10026001800d003e0024011802909ba118c01086c3003a00b4096812709de270c013895514e61cb4152877914aa42dc0bc401d801a13740048029004622fc008c6e719be06742a7400d80220024011801f0a0e0032008c0e1005100260118029003e002426e84630b3a1c9c26e801d072201cc07a8035002203c200ec4dd0a6e006c63b8203003a016c072805e801300a4011801f0a0e1b0c2ce802f008200244698a8b0072298a017c7270a0e070423190c109ea01f48018b2b0139002629b86cb0e4e0b1c17f833f0212013c0aa8009043a006a016c023119900a60018029004600140148023003e141c016800d8d1629fc66b800c805b00a40168a930dfe323c28380a3003e31740268c850a92437c0f08aa910aa20940a38207013e2ac2016c161003e141c217804c8053008c0428a9b0a0e007c011802d005e233436189631526335c0d686ff190a34940f08029205900b6011801f005a01140168023003e137429f85071a2e11dc61f849b122203341ba83890b32042455684730656025c27888ba805b00bc00f8507005a41a419f906b018635940a2886910262a4c54d863501ae2a2a016c507003e14fc016402f88f214c401784dd1222319c011801f0b3a011c2e7801d0406323400d4051842e419a023c02f003e04d45474045914a13c44e3402f803e00bc022850713a220a480188690d86258c322809b15590116011801f0a0e1674017801b03c2246484c86cf04060074072880d0fe900be0b08531003e141c016cc5d009a298c3808549155211a42e384b08047000c023802d0882070c393802309ba00bc29c8355003608a402240498036011603585ba804700b400f804708821c9c0e190c10222141c16d802280731b4c753402f8386012443e8103023500b6016802f03720142017c02d008e044400f850705b600bc1d3802391a6321453f888b11122744181896314c6008c0f281e30f6e1c041bc8681017a0822017c02d008e007c283802f20d2335c2fb896f01461bf454d8a7f014a2ab2017c01f0a0e0132016c01f008e00b426e80390a0e335c02c802f20d60112016c01f0072011c283805519ae2a6c545802d1525015601c850719ae2a6c5458697190a391c0f0809b0035011e4b6804680a313341d04047808e007c2838c8f009b3174022ca9b1516298c38086968083174c68780e5003a080c014403990523e4c02b801a805b1bfc34b401f80060134157801e805320a400d401f803e0d0c02a401f855e033c157801f0036193414380710502011401482b300c208e40168051007100b620b82b304be141c29e8f3d105231d4039839107be0f34785823d015243b4835825d013640b42ab83431de63c0c78b8f351e560a3422c812b054d007e15780cf055e00b4326801f007238dc0fb83430dce066c0cb82f918a20bd41d982ea807301141598040803f00b4414802d005238dc0fb81eb1e7a40bc00f853d0d9619341598507033619a41dd80390a0e0b6c0ca81970a4e0bd4816821f1e6a3c5c6ed8ef31d1639f422c828f0126047402e403980d21f5a016c02d06860552016c507005a011401481f703d6141c3658f3d00c61b9c033834d06aa01a438b803910561da43b2886f1aca1374376849d18ea18cc05380ab05f6135c018857b040a0e942e6892e80731b2c0fb81e10b4e00e42bd912e80cf07dc0f58f3d09ee066c19a4063805238dc0fb807700ce07dc0f58f3d0566018c1414067832a41aa031c25d03360d0c0cb81951ef211b417a90070a4e087c1dc88811401018610981eb0465015e55e84fb034e066c7c2821f223500e60f081eb03ee00e42d54055869a065c88b404780b2140c073402d8006028a014c029055e033a014c0290c16186c0168047008a014602884a500a9014639384fd00a1015600180b914fe2ac400185071aca21a462f837510e21e34437873f0eea21143ff80550afa1b4454d8a370d36123c549810f08de1ad4556405580062aa2028c53908ce1e4a023c61b0c1600a4022802d009a0abc3268003008317dc28386eb022a1bc443488450ffe1454099804115520784140823b14fe011c0e288c91a062a1a023d043155a457c0698a372309010628386f110d220b46528ce5097225741968aad22be) (ReplayFast.packedGroup 5 0x2a6a00bc00109ba009400b839703de185407781ff1e7a16247bf4025800a00940018a8280030ca41f984dd0052005c29b8463000216bc2d88039006612aa023c96f000a40ea021c32b1a2501062729016807f139c308403b83723b3a019c03b0066128a00bc71f002d0076307801c807b0f4430f40398a6e14147d18bba806f447c39880b08033001400c40318e420e3c0cc8cea8053000c00280250dc1009e0018012803b1c942a54013800a2942000c001001f000c4664001800213fc0018039007e001427e8027001e0c04551870b0246004c074803d0242299400e8e4b0be207545254027800213fc010c00315650076393822306cd004e27e872703761e4407b400180061ef4559800100721ef401f8005001e0c0400e8003149203a401e8013005240544de8a411fc21ec200ec003060200e4002800f0e162922000c039000a0004001801d001e2924010870b148500860018001000a00745228a4b0072003c524812f0f7a00fc69c878910e2405c0918a64803b1ef40028b0f00031ef40028301010200e401f8003151203cc0188a7d0d0603a42388d3909c634043fe88070a8620243b984bb074a0004634800318661c9c01c8aaf0042273c00e803714d900860018ceb0316065c0108e38803b2a242388467004e0fa45508375003900060018301007e1c9c0258131035633ac4e78ff70002019453685391ff100c600187bd000a14143858157120e00840dd8030807f00fc180800312c100fe0028003129d00f605f8a4280732c445af81a7033e355c23381128017002c00b403586ea01e2010ca9d0041003633b800c806703a407280ad093500860108aa0805f06b42b3402d8c263512008c2af03f20042014c5890bfe19c400b4023811e274200fc025000b000c002400983f20022008c7e9002d002623a8016800b0014004864b18ae185411f81f1229a1ab422680af04b90016002801f002211040e1896d048a144402c8048803f001400f82b5011a002200fc0050e4e245c00280330046004400f8029000a002400d87270a0e1bac360802d11a600d42fb80391cba00ba01cc727003600b44c940338022007c00d800500121b24019814b01d2010401c87110b6616b47ca8b2d0822080201cc6150dce08fc06d848300e900ce008801f0036001400481ef0e4e141c37586c1005a2cac4698029006a17dc019802f92de1bd401f879909c2022c01788fa8067162c31e803c805300143858008803f00143938917000a002400f8009000a1854013401f8c2a13f4373810a802300143938039094a347c00f80e1006613f438586150052047c02080111fea27a40a680430cc6)) (q (ReplayFast.packedGroup 4 0x2a6c0028017119a1b54063801d0bf6041c22e8677002a009a007c01f0209002e002802512ea0014012801f15f60014008800f12da002c0618a3f000a002c5ca896d12b6441c62686c10de621ac00a8005008e0ddc7a44025803e1b544b18105002e23344ad896d153600440058e4714fe005401282848017016400580110c7a07fc11f80c50ab5009e37888710f1a44042b3400f802e003a012c04518b9006600b8d750a26233200bc005004e0c0401080170e3a180430c861718d20ad41ef88a10d21005e0138301004235d40128613003200b435786b10d5a1b7c8b881390a122a2c537801708be156401389d114fe1b14238803f0a8640b401488230f1a1ffc0218d3914c601fc4b14029802e117c0138301004235d426e802f1ffa258a012c1391546009c18080211aea00a4012861d10c61424018811101d229fc51b89631516335c65580f8804b00a40128027155a005c18080210c0e1c846ba86c710c6348428486ab155229fc54581dd0abe27447a98a6e8053009c18080210c0e17b45544025804a14d4013830100421c8400b85590c3a218c5458f3b0aae03cc4618e7c804b009c18080210eaa005c2ac8005022218744318037151603cc2368e7508be29ba00bc0270602008425b8a9a8003005c2fa8000802f0e84001801709ca) (q (ReplayFast.packedGroup 3 0x2a6a000c013000a003c005816b00363f8455886d5000e2aa400089d119ae29bc011845f001a391c643803d190500363608d55006a25ba000c55909ba005c46686eb00b2000401d800c80030e5c68a8000800f004c0028ab10daa17c400886f1008213ac005816b001e006c00b88cd14fe2a2c02c861503de001c2fc4011800a2ac42f8800b001e05ac00d8fe10d8221ac4e880230c2a322c22d400f800a2ac400b88cd003e105c1228a9b00b2003c80a83930fca185455480790cc62ab43298f0d1bbe00ac02987450e660e0c1c2835b09d640fa004c01f00120412002c017119a0014281805900750016009800f0246) (ReplayFast.packedGroup 0 0x2000c00c40018042000c004801f020a005c46680010bea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32365 : (runProg 6 (evenMask 217) (s32365,get4 s32365 0) p32365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h54 h63 h64 h79 h84 h94 h96 h100 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s32365 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z910,Z5270,Z910,Z910⟩,⟨Z1895,Z5839,Z1895,Z1895⟩,⟨Z2697,Z6909,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z306 7),Z3878,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1124 u94 94),(R Z5383 u26 26),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2123 121),Z6080,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2910,Z7292,Z2910,Z2910⟩⟩,⟨⟨Z523,(R (R Z4867 u63 63) u127 127),Z523,Z523⟩,⟨(R u28 Z1404 28),Z5501,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2276 100),Z6348,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7793,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z685,Z4976,Z685,Z685⟩,⟨(R Z1734 u36 36),Z5754,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2518 57),Z6712,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1000 84),Z5298,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5857,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2731,Z6990,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z392 1),Z4748,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1198,(R Z5406 u26 26),Z1198,Z1198⟩,⟨Z2187,Z6144,Z2187,Z2187⟩,⟨(R u57 Z2946 57),Z7485,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 Z556 28),Z4889,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1487,(R (R Z5558 u63 63) u127 127),Z1487,Z1487⟩,⟨(R Z2320 u46 46),Z6432,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7840,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5041 u63 63) u127 127),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1758,Z5776,Z1758,Z1758⟩,⟨Z2570,Z6761,Z2570,Z2570⟩,Z3519⟩⟩,⟨⟨⟨Z87,Z3800,Z87,Z87⟩,⟨Z1032,(R Z5316 u26 26),Z1032,Z1032⟩,⟨Z1973,Z5950,Z1973,Z1973⟩,⟨(R u126 Z2807 126),Z7158,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z458,(R Z4792 u26 26),Z458,Z458⟩,⟨(R u121 Z1268 121),Z5428,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,Z6212,Z2220,Z2220⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7625,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z597 u92 92),Z4929,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5578,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u126 Z2394 126),Z6512,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3337⟩,⟨⟨(R u96 Z800 96),(R Z5197 u26 26),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1847 100),Z5796,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2619,Z6825,Z2619,Z2619⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5338 u26 26),Z1077,Z1077⟩,⟨(R Z2052 u36 36),Z6028,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2852,Z7224,Z2852,Z2852⟩⟩,⟨⟨Z485,Z4820,Z485,Z485⟩,⟨(R u28 Z1347 28),Z5479,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2245,Z6280,Z2245,Z2245⟩,⟨(R u121 Z3048 121),Z7687,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z635,(R Z4950 u26 26),Z635,Z635⟩,⟨(R u65 Z1689 65),Z5735,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z6636,Z2472,Z2472⟩,Z3388⟩,⟨⟨Z864,Z5220,Z864,Z864⟩,⟨(R u100 Z1863 100),(R (R Z5816 u63 63) u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2661,Z6884,Z2661,Z2661⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),Z5277,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1905,Z5843,Z1905,Z1905⟩,⟨(R u84 Z2701 84),Z6915,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4309 u26 26) u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z5388 u26 26),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z6092,Z2136,Z2136⟩,⟨Z2925,Z7393,Z2925,Z2925⟩⟩,⟨⟨(R u79 Z531 79),Z4872,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32),(R (R Z5505 u63 63) u127 127),(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32),(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32)⟩,⟨(R u100 Z2282 100),Z6368,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u62 Z3183 62),Z7809,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z696,Z5010,Z696,Z696⟩,⟨(R u100 Z1740 100),Z5758,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2535 121),Z6725,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),(R (R Z5302 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1951,(R (R Z5861 u63 63) u127 127),Z1951,Z1951⟩,⟨(R Z2744 u54 54),Z7031,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u65 Z418 65),Z4770,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1206 u32 32),(R (R (R Z5411 u26 26) u63 63) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2196,Z6160,Z2196,Z2196⟩,⟨(R u121 Z2953 121),Z7510,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4894,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1498 u94 94),Z5564,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2345,Z6452,Z2345,Z2345⟩,⟨Z3317,Z7845,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5046 u63 63) u127 127),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),Z5780,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2585 u54 54),Z6778,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,(R Z5321 u26 26),Z1047,Z1047⟩,⟨(R u7 Z1981 7),Z5972,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2815 126),Z7167,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z470,(R Z4796 u26 26),Z470,Z470⟩,⟨(R u121 Z1276 121),Z5462,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,Z6228,Z2224,Z2224⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7630,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z606,Z4934,Z606,Z606⟩,⟨(R u96 Z1642 96),Z5584,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R (R Z2425 u15 15) u63 63),Z6532,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,Z3355⟩,⟨⟨(R u1 Z817 1),(R Z5202 u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1851 100),Z5803,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2634,Z6858,Z2634,Z2634⟩,Z3608⟩⟩,⟨⟨⟨Z269,Z3859,Z269,Z269⟩,⟨Z1082,(R Z5369 u26 26),Z1082,Z1082⟩,⟨(R u100 Z2068 100),Z6040,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z7262,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z489,Z4824,Z489,Z489⟩,⟨Z1379,Z5486,Z1379,Z1379⟩,⟨Z2252,Z6296,Z2252,Z2252⟩,⟨(R Z3069 u127 127),Z7724,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z650 u69 69),Z4957,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1698 65),Z5740,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,Z6656,Z2487,Z2487⟩,Z3425⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z5227,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u100 Z1867 100),Z5825,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2665,Z6888,Z2665,Z2665⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,Z5287,Z943,Z943⟩,⟨(R (R Z1921 u69 69) u103 103),Z5847,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u100 Z2706 100),Z6955,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z339 7),Z4711,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5394 u26 26),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2160,Z6108,Z2160,Z2160⟩,⟨Z2930,Z7421,Z2930,Z2930⟩⟩,⟨⟨Z546,Z4879,Z546,Z546⟩,⟨Z1455,Z5534,Z1455,Z1455⟩,⟨(R u100 Z2286 100),Z6396,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3197 126),Z7825,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z703 u94 94),Z5018,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1749 100),(R (R Z5767 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2544 121),Z6733,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5306 u63 63) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1957,(R (R Z5867 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2766,Z7035,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z427 65),Z4778,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),(R (R (R Z5416 u26 26) u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2206,Z6176,Z2206,Z2206⟩,⟨(R u121 Z2957 121),Z7562,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z568,Z4899,Z568,Z568⟩,⟨(R (R Z1521 u26 26) u32 32),Z5569,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u126 Z2380 126),Z6472,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3321,Z7850,Z3321,Z3321⟩⟩,⟨⟨(R Z780 u15 15),Z5051,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1791,Z5784,Z1791,Z1791⟩,⟨Z2602,Z6806,Z2602,Z2602⟩,Z3550⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3825,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1058,(R (R (R Z5326 u26 26) u63 63) u127 127),Z1058,Z1058⟩,⟨(R u7 Z1990 7),Z5988,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z7176,Z2825,Z2825⟩⟩,⟨⟨Z477,Z4803,Z477,Z477⟩,⟨Z1322,Z5467,Z1322,Z1322⟩,⟨Z2236,Z6244,Z2236,Z2236⟩,⟨(R u57 Z3020 57),Z7641,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4938 u26 26),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5714,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R u79 Z2431 79),Z6584,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3373⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5207 u26 26) u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1855 100),Z5808,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2646,Z6872,Z2646,Z2646⟩,Z3613⟩⟩,⟨⟨⟨Z292,Z3863,Z292,Z292⟩,⟨(R Z1098 u54 54),(R Z5373 u26 26),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u57 Z2086 57),Z6048,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2885,Z7274,Z2885,Z2885⟩⟩,⟨⟨Z493,(R (R Z4858 u63 63) u127 127),Z493,Z493⟩,⟨Z1386,Z5491,Z1386,Z1386⟩,⟨Z2261,Z6316,Z2261,Z2261⟩,⟨(R Z3092 u64 64),Z7729,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z655,Z4962,Z655,Z655⟩,⟨(R u65 Z1704 65),Z5744,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2502,Z6672,Z2502,Z2502⟩,Z3437⟩,⟨⟨Z897,Z5232,Z897,Z897⟩,⟨Z1871,Z5830,Z1871,Z1871⟩,⟨Z2671,Z6893,Z2671,Z2671⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R (R Z5291 u63 63) u127 127),Z958,Z958⟩,⟨Z1925,(R (R Z5852 u63 63) u127 127),Z1925,Z1925⟩,⟨(R u84 Z2710 84),Z6978,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z343 7),Z4737,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5401 u26 26),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,Z6124,Z2177,Z2177⟩,⟨(R u57 Z2940 57),Z7466,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 Z552 28),Z4884,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1469,Z5542,Z1469,Z1469⟩,⟨Z2308,Z6416,Z2308,Z2308⟩,⟨(R u126 Z3207 126),Z7832,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5031,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u100 Z1753 100),Z5772,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2551 121),Z6752,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5310,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1963,(R (R Z5872 u63 63) u127 127),Z1963,Z1963⟩,⟨Z2771,Z7051,Z2771,Z2771⟩⟩,⟨⟨Z436,(R (R Z4783 u63 63) u127 127),Z436,Z436⟩,⟨(R u57 Z1248 57),Z5423,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z6192,Z2212,Z2212⟩,⟨(R u121 Z2961 121),Z7584,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z585,(R (R Z4903 u63 63) u127 127),Z585,Z585⟩,⟨(R (R (R Z1577 u15 15) u32 32) u63 63),Z5574,(R (R (R Z1577 u15 15) u32 32) u63 63),(R (R (R Z1577 u15 15) u32 32) u63 63)⟩,⟨(R u126 Z2388 126),Z6488,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3325⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5055 u63 63) u127 127),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1805,(R (R Z5788 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2610,Z6815,Z2610,Z2610⟩,Z3583⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3829,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5333 u26 26),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1996 7),Z6012,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2832,Z7199,Z2832,Z2832⟩⟩,⟨⟨Z481,Z4811,Z481,Z481⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5472 u63 63) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2240,Z6264,Z2240,Z2240⟩,⟨(R u57 Z3033 57),Z7683,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u79 Z628 79),(R Z4945 u26 26),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u1 Z1663 1),Z5723,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,Z3382⟩,⟨⟨(R u65 Z853 65),Z5214,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1859 100),Z5812,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2656,Z6880,Z2656,Z2656⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3874,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1108,(R Z5378 u26 26),Z1108,Z1108⟩,⟨(R u121 Z2115 121),Z6068,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7288,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z517,Z4863,Z517,Z517⟩,⟨(R Z1390 u92 92),Z5497,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2271,Z6332,Z2271,Z2271⟩,⟨(R Z3123 u92 92),Z7778,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R Z675 u46 46),Z4969,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1720,Z5748,Z1720,Z1720⟩,⟨Z2506,Z6691,Z2506,Z2506⟩,Z3445⟩,⟨⟨(R u84 Z903 84),Z5265,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1885,Z5835,Z1885,Z1885⟩,⟨(R (R Z2691 u20 20) u36 36),Z6897,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,Z5271,Z915,Z915⟩,⟨Z1897,Z5840,Z1897,Z1897⟩,⟨(R u100 Z2698 100),Z6911,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u7 Z309 7),Z3879,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1126 u94 94),(R Z5384 u26 26),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2125 121),Z6083,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2911,Z7340,Z2911,Z2911⟩⟩,⟨⟨(R u79 Z525 79),Z4869,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R u28 (R (R Z1415 u20 20) u26 26) 28) u32 32),(R (R Z5502 u63 63) u127 127),(R (R u28 (R (R Z1415 u20 20) u26 26) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u26 26) 28) u32 32)⟩,⟨(R u100 Z2277 100),Z6352,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7794,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z689,Z4977,Z689,Z689⟩,⟨(R Z1735 u36 36),Z5755,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2522 57),Z6713,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3456⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3759,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1002 84),Z5299,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5858,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2735,Z7005,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z398 1),Z4749,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z5407 u26 26) u63 63) u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2188,Z6148,Z2188,Z2188⟩,⟨(R u57 Z2947 57),Z7486,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 Z558 28),Z4891,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1495 u94 94),Z5559,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2332,Z6440,Z2332,Z2332⟩,⟨(R u126 Z3304 126),Z7842,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5042,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1763,Z5777,Z1763,Z1763⟩,⟨Z2576,Z6762,Z2576,Z2576⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,(R Z5317 u26 26),Z1038,Z1038⟩,⟨Z1974,Z5956,Z1974,Z1974⟩,⟨(R u126 Z2809 126),Z7160,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4793 u26 26),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u121 Z1270 121),(R (R Z5430 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,Z6216,Z2221,Z2221⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7627,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z598 u92 92),Z4931,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R (R Z5580 u63 63) u127 127),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2401,Z6516,Z2401,Z2401⟩,Z3351⟩,⟨⟨(R u96 Z803 96),(R Z5198 u26 26),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1848 100),Z5799,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2620,Z6827,Z2620,Z2620⟩,Z3595⟩⟩,⟨⟨⟨Z247,Z3837,Z247,Z247⟩,⟨Z1078,(R (R (R Z5339 u26 26) u63 63) u127 127),Z1078,Z1078⟩,⟨(R Z2053 u36 36),Z6030,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2872 u103 103) u127 127),Z7225,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z486,Z4821,Z486,Z486⟩,⟨(R u28 Z1349 28),(R (R Z5480 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2246,Z6284,Z2246,Z2246⟩,⟨(R u121 Z3058 121),Z7701,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u79 Z638 79),(R (R (R Z4951 u26 26) u63 63) u127 127),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1692 65),Z5736,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6644,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3390⟩,⟨⟨Z871,(R (R Z5221 u63 63) u127 127),Z871,Z871⟩,⟨(R u100 Z1864 100),Z5819,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2662,Z6885,Z2662,Z2662⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3718,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),Z5278,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1914,Z5844,Z1914,Z1914⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6920,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4311 u26 26) u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5389 u26 26) u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,Z6095,Z2151,Z2151⟩,⟨Z2926,Z7395,Z2926,Z2926⟩⟩,⟨⟨Z535,Z4873,Z535,Z535⟩,⟨Z1447,Z5506,Z1447,Z1447⟩,⟨(R u100 Z2283 100),Z6376,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u62 Z3190 62),Z7812,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5011 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1741 100),Z5759,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2538 121),Z6726,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1009 84),Z5303,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1952,(R (R Z5862 u63 63) u127 127),Z1952,Z1952⟩,⟨Z2748,Z7032,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z421 65),Z4774,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5412 u26 26),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2198,Z6163,Z2198,Z2198⟩,⟨(R u121 Z2954 121),Z7518,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z564,Z4895,Z564,Z564⟩,⟨(R u62 Z1509 62),(R (R Z5565 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2346,Z6460,Z2346,Z2346⟩,⟨Z3318,Z7846,Z3318,Z3318⟩⟩,⟨⟨Z758,Z5048,Z758,Z758⟩,⟨(R Z1788 u36 36),Z5781,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2586 u54 54),Z6789,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨Z1049,(R Z5322 u26 26),Z1049,Z1049⟩,⟨(R u7 Z1984 7),Z5976,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2816 126),Z7168,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z472,(R Z4797 u26 26),Z472,Z472⟩,⟨(R u121 Z1277 121),(R (R Z5463 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2225,Z6232,Z2225,Z2225⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7631,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z609,Z4935,Z609,Z609⟩,⟨(R u96 Z1652 96),(R (R Z5585 u63 63) u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2426 u15 15) u63 63),Z6572,(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,Z3357⟩,⟨⟨(R u1 Z823 1),(R Z5203 u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1852 100),Z5804,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2635,Z6861,Z2635,Z2635⟩,Z3609⟩⟩,⟨⟨⟨Z270,Z3860,Z270,Z270⟩,⟨Z1087,(R Z5370 u26 26),Z1087,Z1087⟩,⟨(R u100 Z2073 100),Z6041,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z7264,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z490,(R (R Z4825 u63 63) u127 127),Z490,Z490⟩,⟨Z1381,(R (R Z5487 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2254,Z6300,Z2254,Z2254⟩,⟨Z3071,Z7725,Z3071,Z3071⟩⟩,⟨⟨Z652,Z4958,Z652,Z652⟩,⟨(R u65 Z1700 65),Z5741,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2491,Z6660,Z2491,Z2491⟩,Z3427⟩,⟨⟨(R u84 Z891 84),Z5229,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1868 100),Z5826,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2666,Z6889,Z2666,Z2666⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z945 84),Z5288,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1922 u69 69),(R (R Z5849 u63 63) u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u84 Z2707 84),Z6957,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z340 7),Z4734,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5396 u26 26) u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2161 u46 46),Z6112,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2933 57),Z7463,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z548,Z4881,Z548,Z548⟩,⟨Z1459,Z5538,Z1459,Z1459⟩,⟨(R u100 Z2288 100),Z6400,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 Z3198 126),Z7827,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z704 u94 94),Z5022,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1750 100),Z5768,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2547 121),Z6744,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5307,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1960,(R (R Z5868 u63 63) u127 127),Z1960,Z1960⟩,⟨Z2767,Z7036,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z428 65),Z4780,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1223 96),(R (R (R Z5417 u26 26) u63 63) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2207,Z6180,Z2207,Z2207⟩,⟨(R u121 Z2958 121),Z7563,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z573,(R (R Z4900 u63 63) u127 127),Z573,Z573⟩,⟨Z1553,(R (R Z5571 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u126 Z2382 126),Z6476,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3322,Z7851,Z3322,Z3322⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5052,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u100 Z1793 100),(R (R Z5785 u63 63) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2605,Z6811,Z2605,Z2605⟩,Z3551⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3826,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1067,(R Z5329 u26 26),Z1067,Z1067⟩,⟨(R u7 Z1992 7),Z5996,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,Z7189,Z2826,Z2826⟩⟩,⟨⟨Z478,Z4806,Z478,Z478⟩,⟨(R (R Z1336 u92 92) u94 94),Z5468,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2237,Z6248,Z2237,Z2237⟩,⟨(R u57 Z3021 57),Z7656,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z623 u15 15),(R Z4941 u26 26),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R (R Z5716 u63 63) u127 127),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u79 Z2434 79),Z6588,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3375⟩,⟨⟨(R u65 Z847 65),Z5208,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1856 100),Z5809,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2649,Z6877,Z2649,Z2649⟩,Z3620⟩⟩,⟨⟨⟨Z293,Z3866,Z293,Z293⟩,⟨(R Z1102 u54 54),(R Z5374 u26 26),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2089 57),Z6052,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2888,Z7278,Z2888,Z2888⟩⟩,⟨⟨Z503,Z4859,Z503,Z503⟩,⟨Z1387,(R (R Z5493 u63 63) u127 127),Z1387,Z1387⟩,⟨(R Z2267 u36 36),Z6320,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3118,Z7730,Z3118,Z3118⟩⟩,⟨⟨Z657,Z4963,Z657,Z657⟩,⟨Z1706,Z5745,Z1706,Z1706⟩,⟨Z2503,Z6680,Z2503,Z2503⟩,Z3439⟩,⟨⟨Z899,Z5233,Z899,Z899⟩,⟨Z1873,(R (R Z5831 u63 63) u127 127),Z1873,Z1873⟩,⟨Z2677,Z6894,Z2677,Z2677⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z5292,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1928,Z5854,Z1928,Z1928⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6980,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R u7 Z344 7),Z4741,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5402 u26 26) u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2183,Z6128,Z2183,Z2183⟩,⟨(R u57 Z2942 57),Z7481,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z553,Z4886,Z553,Z553⟩,⟨Z1470,Z5545,Z1470,Z1470⟩,⟨Z2310,Z6420,Z2310,Z2310⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7835,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5035 u63 63) u127 127),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u100 Z1754 100),(R (R Z5773 u63 63) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2556,Z6756,Z2556,Z2556⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5311 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1966,Z5890,Z1966,Z1966⟩,⟨(R u126 Z2800 126),Z7077,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z440,(R Z4785 u26 26),Z440,Z440⟩,⟨(R u57 Z1250 57),Z5425,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2213,Z6200,Z2213,Z2213⟩,⟨(R u121 Z2962 121),Z7601,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4921 u26 26),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R (R Z1578 u15 15) u32 32) u63 63),Z5575,(R (R (R Z1578 u15 15) u32 32) u63 63),(R (R (R Z1578 u15 15) u32 32) u63 63)⟩,⟨(R u126 Z2390 126),Z6492,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3326⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5056 u63 63) u127 127),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5792,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2611,Z6816,Z2611,Z2611⟩,Z3585⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1074 u69 69),(R Z5335 u26 26),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1997 7),Z6016,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2848,Z7200,Z2848,Z2848⟩⟩,⟨⟨Z482,(R (R Z4812 u63 63) u127 127),Z482,Z482⟩,⟨Z1341,Z5474,Z1341,Z1341⟩,⟨Z2241,Z6268,Z2241,Z2241⟩,⟨(R u57 Z3034 57),Z7684,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u79 Z629 79),(R Z4946 u26 26),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u1 Z1666 1),(R (R Z5724 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,Z6620,Z2459,Z2459⟩,Z3384⟩,⟨⟨(R u65 Z854 65),Z5216,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1860 100),(R (R Z5813 u63 63) u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2657,Z6881,Z2657,Z2657⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3875,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1114,(R Z5379 u26 26),Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z6071,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7289,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),Z4864,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1391 u92 92),(R (R Z5498 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2272,Z6336,Z2272,Z2272⟩,⟨Z3124,Z7779,Z3124,Z3124⟩⟩,⟨⟨(R Z678 u46 46),Z4973,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1729,(R (R Z5749 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2507,Z6692,Z2507,Z2507⟩,Z3446⟩,⟨⟨(R u84 Z904 84),Z5266,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1888,(R (R Z5836 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2693,Z6898,Z2693,Z2693⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z5275,Z917,Z917⟩,⟨Z1902,Z5841,Z1902,Z1902⟩,⟨(R u84 Z2699 84),Z6912,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z316 7),Z3881,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),(R Z5386 u26 26),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2126 121),Z6084,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2914,Z7375,Z2914,Z2914⟩⟩,⟨⟨(R u79 Z526 79),Z4870,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R u28 (R (R Z1416 u20 20) u26 26) 28) u32 32),Z5503,(R (R u28 (R (R Z1416 u20 20) u26 26) 28) u32 32),(R (R u28 (R (R Z1416 u20 20) u26 26) 28) u32 32)⟩,⟨(R u100 Z2279 100),Z6356,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7795,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z691,(R (R Z4978 u63 63) u127 127),Z691,Z691⟩,⟨(R Z1738 u36 36),Z5756,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2524 57),Z6714,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1003 84),Z5300,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5859 u63 63) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2740 u54 54),Z7014,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4768 u26 26),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5409 u26 26),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2189,Z6152,Z2189,Z2189⟩,⟨(R u57 Z2948 57),Z7488,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u28 Z560 28),Z4892,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1496 u94 94),Z5562,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2342,Z6444,Z2342,Z2342⟩,⟨(R u126 (R u96 Z3305 96) 126),Z7843,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5044,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1765,(R (R Z5778 u63 63) u127 127),Z1765,Z1765⟩,⟨(R Z2581 u54 54),Z6763,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z5318 u26 26),Z1044,Z1044⟩,⟨Z1975,Z5964,Z1975,Z1975⟩,⟨(R u126 Z2812 126),Z7163,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z467,(R Z4794 u26 26),Z467,Z467⟩,⟨(R u121 Z1271 121),Z5456,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z6220,Z2222,Z2222⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7628,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z599,Z4932,Z599,Z599⟩,⟨(R u96 Z1640 96),Z5581,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2402,Z6524,Z2402,Z2402⟩,Z3352⟩,⟨⟨Z811,(R Z5199 u26 26),Z811,Z811⟩,⟨(R u100 Z1849 100),Z5800,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2623,Z6852,Z2623,Z2623⟩,Z3602⟩⟩,⟨⟨⟨Z267,Z3854,Z267,Z267⟩,⟨Z1079,(R Z5364 u26 26),Z1079,Z1079⟩,⟨(R Z2055 u36 36),Z6032,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2874 u87 87) u103 103),Z7226,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩,⟨⟨Z487,Z4822,Z487,Z487⟩,⟨(R u28 Z1351 28),Z5483,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2248,Z6288,Z2248,Z2248⟩,⟨(R u121 Z3059 121),Z7714,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4952,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1694 65),(R (R Z5737 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6648,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3417⟩,⟨⟨Z883,Z5225,Z883,Z883⟩,⟨(R u100 Z1865 100),Z5821,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2663,Z6886,Z2663,Z2663⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z941 u20 20),Z5283,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5845,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u100 Z2704 100),Z6943,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u7 Z337 7),Z4681,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5390 u26 26),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2157 u46 46),Z6100,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2927,Z7396,Z2927,Z2927⟩⟩,⟨⟨(R u79 Z538 79),Z4874,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1450,(R (R Z5507 u63 63) u127 127),Z1450,Z1450⟩,⟨Z2284,Z6380,Z2284,Z2284⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7817,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),Z5012,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1743,(R (R Z5760 u63 63) u127 127),Z1743,Z1743⟩,⟨(R u121 Z2541 121),Z6730,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1012 84),Z5304,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1953,(R (R Z5865 u63 63) u127 127),Z1953,Z1953⟩,⟨Z2761,Z7033,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z422 65),Z4775,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R (R Z5414 u26 26) u63 63) u127 127),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2200,Z6168,Z2200,Z2200⟩,⟨(R u121 Z2955 121),Z7520,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z565 28),Z4896,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1510 62),Z5566,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2347,Z6464,Z2347,Z2347⟩,⟨Z3319,Z7848,Z3319,Z3319⟩⟩,⟨⟨Z771,Z5049,Z771,Z771⟩,⟨(R Z1789 u36 36),(R (R Z5782 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2593,Z6790,Z2593,Z2593⟩,Z3547⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3823,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1054,(R Z5323 u26 26),Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z5980,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2818 126),Z7169,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z473,(R (R (R Z4798 u26 26) u63 63) u127 127),Z473,Z473⟩,⟨(R u121 Z1279 121),Z5464,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,Z6236,Z2226,Z2226⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7632,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z618,(R (R Z4936 u63 63) u127 127),Z618,Z618⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R Z5586 u63 63) u127 127),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R (R Z2427 u15 15) u63 63),Z6576,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,Z3359⟩,⟨⟨(R u65 Z840 65),(R Z5205 u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1853 100),(R (R Z5806 u63 63) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2637,Z6868,Z2637,Z2637⟩,Z3610⟩⟩,⟨⟨⟨Z290,Z3861,Z290,Z290⟩,⟨Z1088,(R Z5371 u26 26),Z1088,Z1088⟩,⟨(R (R Z2080 u72 72) u103 103),Z6043,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2878,Z7266,Z2878,Z2878⟩⟩,⟨⟨Z491,Z4856,Z491,Z491⟩,⟨Z1384,Z5488,Z1384,Z1384⟩,⟨Z2255,Z6304,Z2255,Z2255⟩,⟨(R u28 Z3081 28),Z7727,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z653,Z4960,Z653,Z653⟩,⟨(R u65 Z1701 65),(R (R Z5742 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2493,Z6664,Z2493,Z2493⟩,Z3428⟩,⟨⟨(R u84 Z892 84),Z5230,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1869 100),(R (R Z5827 u63 63) u127 127),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2667,Z6890,Z2667,Z2667⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),Z5289,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5850,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6963,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4735 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R Z5399 u26 26),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2162 u46 46),Z6116,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2938 57),Z7464,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4882 u63 63) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1461,Z5540,Z1461,Z1461⟩,⟨Z2291,Z6404,Z2291,Z2291⟩,⟨(R u126 Z3201 126),Z7828,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5026,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u100 Z1751 100),Z5769,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2548 121),Z6749,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5308,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1961,(R (R Z5870 u63 63) u127 127),Z1961,Z1961⟩,⟨Z2769,Z7038,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z430 65),Z4781,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5420,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2208,Z6184,Z2208,Z2208⟩,⟨(R u121 Z2959 121),Z7565,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z576,Z4901,Z576,Z576⟩,⟨Z1564,Z5572,Z1564,Z1564⟩,⟨(R u126 Z2384 126),Z6480,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3323,Z7852,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z5053 u63 63) u127 127),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1794 100),Z5786,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2607,Z6812,Z2607,Z2607⟩,Z3581⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3827,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5330 u26 26),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1993 7),Z6004,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2828,Z7195,Z2828,Z2828⟩⟩,⟨⟨Z479,Z4807,Z479,Z479⟩,⟨(R (R Z1337 u92 92) u94 94),Z5470,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2238,Z6252,Z2238,Z2238⟩,⟨(R u57 Z3022 57),Z7680,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4942 u26 26),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5718,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u79 Z2440 79),Z6592,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3376⟩,⟨⟨(R u65 Z849 65),Z5212,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1857 100),(R (R Z5810 u63 63) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2651,Z6878,Z2651,Z2651⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3868,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1103,(R Z5375 u26 26),Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z6056,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2897,Z7285,Z2897,Z2897⟩⟩,⟨⟨(R Z514 u15 15),Z4861,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1388 u92 92),Z5494,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2269,Z6324,Z2269,Z2269⟩,⟨(R Z3119 u92 92),Z7731,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z663,(R (R Z4965 u63 63) u127 127),Z663,Z663⟩,⟨Z1712,(R (R Z5746 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2504,Z6684,Z2504,Z2504⟩,Z3441⟩,⟨⟨(R u84 Z901 84),(R (R Z5234 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1876,Z5833,Z1876,Z1876⟩,⟨(R (R Z2689 u20 20) u36 36),Z6895,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),Z5296,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,Z5855,Z1931,Z1931⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6987,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z387,Z4744,Z387,Z387⟩,⟨Z1182,(R Z5403 u26 26),Z1182,Z1182⟩,⟨Z2185,Z6136,Z2185,Z2185⟩,⟨(R u57 Z2943 57),Z7483,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u28 Z554 28),Z4887,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1471,Z5551,Z1471,Z1471⟩,⟨(R Z2316 u46 46),Z6424,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3301 126),Z7837,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5036,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1755,Z5774,Z1755,Z1755⟩,⟨Z2560,Z6759,Z2560,Z2560⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R (R Z5312 u63 63) u127 127),Z1025,Z1025⟩,⟨Z1971,Z5902,Z1971,Z1971⟩,⟨(R u126 Z2803 126),Z7078,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z447,(R Z4789 u26 26),Z447,Z447⟩,⟨(R u57 Z1251 57),Z5426,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2217,Z6204,Z2217,Z2217⟩,⟨(R u121 Z2963 121),Z7602,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z595 u92 92),Z4922,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1579 u15 15) u63 63),(R (R Z5576 u63 63) u127 127),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨(R u126 Z2391 126),Z6500,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3328⟩,⟨⟨(R u96 Z796 96),(R Z5193 u26 26),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1845 100),Z5793,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2612,Z6817,Z2612,Z2612⟩,Z3586⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3831,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5336 u26 26),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2030,Z6020,Z2030,Z2030⟩,⟨(R Z2850 u63 63),Z7212,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z483,Z4816,Z483,Z483⟩,⟨(R u28 Z1344 28),Z5476,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2242,Z6272,Z2242,Z2242⟩,⟨(R u121 Z3046 121),Z7685,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z631,(R Z4947 u26 26),Z631,Z631⟩,⟨(R u1 Z1669 1),Z5730,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2461,Z6628,Z2461,Z2461⟩,Z3385⟩,⟨⟨(R u65 Z856 65),Z5218,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1861 100),Z5814,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2658,Z6882,Z2658,Z2658⟩,Z3644⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3876,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1118,(R Z5380 u26 26),Z1118,Z1118⟩,⟨(R u121 Z2119 121),Z6072,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2903 u64 64),Z7290,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R Z519 u15 15),Z4865,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1392 u92 92),Z5499,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2273 100),Z6340,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7791,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z679,Z4974,Z679,Z679⟩,⟨Z1730,Z5750,Z1730,Z1730⟩,⟨(R u57 Z2509 57),Z6700,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3447⟩,⟨⟨(R u84 Z905 84),(R (R Z5267 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1893,(R (R Z5837 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u100 Z2695 100),Z6899,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3715,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,(R (R Z5276 u63 63) u127 127),Z935,Z935⟩,⟨Z1903,(R (R Z5842 u63 63) u127 127),Z1903,Z1903⟩,⟨(R u100 Z2700 100),Z6913,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4221,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1128 u94 94),(R Z5387 u26 26),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2128 121),Z6087,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2923,Z7392,Z2923,Z2923⟩⟩,⟨⟨Z529,Z4871,Z529,Z529⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5504,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2281,Z6360,Z2281,Z2281⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7796,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z693,Z5009,Z693,Z693⟩,⟨(R u100 Z1739 100),Z5757,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2525 57),Z6723,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1006 84),Z5301,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5860,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2741 u54 54),Z7029,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u65 Z415 65),Z4769,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),(R Z5410 u26 26),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2194,Z6155,Z2194,Z2194⟩,⟨(R u121 Z2950 121),Z7508,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4893 u63 63) u127 127),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1497 u94 94),Z5563,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2344,Z6448,Z2344,Z2344⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7844,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5045,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1779,Z5779,Z1779,Z1779⟩,⟨(R Z2582 u54 54),Z6767,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z5320 u26 26),Z1046,Z1046⟩,⟨Z1976,Z5968,Z1976,Z1976⟩,⟨(R u126 Z2813 126),Z7164,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z469,(R Z4795 u26 26),Z469,Z469⟩,⟨(R u121 Z1274 121),Z5459,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2223,Z6224,Z2223,Z2223⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7629,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z605,Z4933,Z605,Z605⟩,⟨(R u96 Z1641 96),(R (R Z5583 u63 63) u127 127),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R Z2423 u15 15),Z6528,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3353⟩,⟨⟨(R u1 Z814 1),(R Z5201 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1850 100),(R (R Z5801 u63 63) u127 127),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2632,Z6857,Z2632,Z2632⟩,Z3606⟩⟩,⟨⟨⟨Z268,Z3858,Z268,Z268⟩,⟨Z1081,(R Z5366 u26 26),Z1081,Z1081⟩,⟨(R u100 Z2067 100),Z6036,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z7261,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z488,Z4823,Z488,Z488⟩,⟨Z1358,Z5485,Z1358,Z1358⟩,⟨Z2249,Z6292,Z2249,Z2249⟩,⟨(R u121 Z3060 121),Z7723,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z644,Z4955,Z644,Z644⟩,⟨(R u65 Z1695 65),Z5738,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6652,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3422⟩,⟨⟨(R (R Z886 u20 20) u26 26),Z5226,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u100 Z1866 100),(R (R Z5822 u63 63) u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2664,Z6887,Z2664,Z2664⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),(R (R Z5284 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5846 u63 63) u127 127),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u84 Z2705 84),Z6944,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u7 Z338 7),Z4683,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5393 u26 26),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2159 u46 46),Z6104,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2929,Z7397,Z2929,Z2929⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z4875 u63 63) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1452,(R (R Z5508 u63 63) u127 127),Z1452,Z1452⟩,⟨(R u100 Z2285 100),Z6392,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3195 126),Z7823,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z702 u94 94),Z5014,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1746,Z5764,Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z6731,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1015 84),Z5305,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1954,Z5866,Z1954,Z1954⟩,⟨Z2764,Z7034,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z424 65),Z4777,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5415 u26 26),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2202,Z6172,Z2202,Z2202⟩,⟨(R u121 Z2956 121),Z7561,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4897 u63 63) u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 Z1520 62),Z5567,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2377 126),Z6468,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3320,Z7849,Z3320,Z3320⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5050 u63 63) u127 127),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1790 u36 36),Z5783,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2599,Z6791,Z2599,Z2599⟩,Z3548⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3824,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1056,(R Z5324 u26 26),Z1056,Z1056⟩,⟨(R u7 Z1987 7),Z5984,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2821,Z7172,Z2821,Z2821⟩⟩,⟨⟨Z476,Z4802,Z476,Z476⟩,⟨(R u121 Z1280 121),Z5466,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,Z6240,Z2232,Z2232⟩,⟨Z3018,Z7639,Z3018,Z3018⟩⟩,⟨⟨(R Z620 u15 15),(R Z4937 u26 26),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5710,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2428,Z6580,Z2428,Z2428⟩,Z3372⟩,⟨⟨(R u65 Z843 65),(R Z5206 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1854 100),Z5807,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2645,Z6869,Z2645,Z2645⟩,Z3611⟩⟩,⟨⟨⟨Z291,Z3862,Z291,Z291⟩,⟨Z1090,(R (R (R Z5372 u26 26) u63 63) u127 127),Z1090,Z1090⟩,⟨Z2083,Z6044,Z2083,Z2083⟩,⟨Z2884,Z7267,Z2884,Z2884⟩⟩,⟨⟨Z492,Z4857,Z492,Z492⟩,⟨Z1385,Z5489,Z1385,Z1385⟩,⟨Z2258,Z6308,Z2258,Z2258⟩,⟨(R u28 Z3091 28),Z7728,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z654,Z4961,Z654,Z654⟩,⟨(R u65 Z1703 65),Z5743,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2501,Z6668,Z2501,Z2501⟩,Z3430⟩,⟨⟨(R u84 Z894 84),Z5231,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1870 100),Z5828,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2668,Z6892,Z2668,Z2668⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z952 84),Z5290,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,(R (R Z5851 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u100 Z2709 100),Z6967,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u7 Z342 7),Z4736,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5400 u26 26),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2175,Z6120,Z2175,Z2175⟩,⟨(R u57 Z2939 57),Z7465,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z551,Z4883,Z551,Z551⟩,⟨Z1464,(R (R Z5541 u63 63) u127 127),Z1464,Z1464⟩,⟨Z2295,Z6408,Z2295,Z2295⟩,⟨(R u126 Z3202 126),Z7830,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5028 u63 63) u127 127),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u100 Z1752 100),Z5771,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2550 121),Z6751,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z5309 u63 63) u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1962,(R (R Z5871 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2770,Z7049,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z431 65),Z4782,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z5421,Z1235,Z1235⟩,⟨Z2210,Z6188,Z2210,Z2210⟩,⟨(R u121 Z2960 121),Z7566,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z583,(R (R Z4902 u63 63) u127 127),Z583,Z583⟩,⟨(R (R Z1574 u15 15) u32 32),Z5573,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u126 Z2386 126),Z6484,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3324⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5054,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u100 Z1799 100),(R (R Z5787 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2608,Z6814,Z2608,Z2608⟩,Z3582⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3828,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5331 u26 26),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1995 7),Z6008,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2829,Z7198,Z2829,Z2829⟩⟩,⟨⟨Z480,Z4808,Z480,Z480⟩,⟨(R Z1339 u94 94),Z5471,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2239,Z6260,Z2239,Z2239⟩,⟨(R u57 Z3032 57),Z7682,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u79 Z626 79),(R Z4943 u26 26),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1659,Z5722,Z1659,Z1659⟩,⟨(R (R Z2448 u103 103) u127 127),Z6596,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3378⟩,⟨⟨(R u65 Z851 65),Z5213,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1858 100),Z5811,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2652,Z6879,Z2652,Z2652⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3873,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1105,(R Z5376 u26 26),Z1105,Z1105⟩,⟨(R u121 Z2112 121),Z6060,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7287,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z4862,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1389 u92 92),Z5496,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u100 Z2270 100),Z6328,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z3120 u92 92),Z7732,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z664,Z4968,Z664,Z664⟩,⟨Z1717,Z5747,Z1717,Z1717⟩,⟨Z2505,Z6688,Z2505,Z2505⟩,Z3443⟩,⟨⟨(R u84 Z902 84),Z5263,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1879,(R (R Z5834 u63 63) u127 127),Z1879,Z1879⟩,⟨(R (R Z2690 u20 20) u36 36),Z6896,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),(R (R Z5297 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1937,(R (R Z5856 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2719,Z6988,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z389 1),Z4745,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1186,(R Z5405 u26 26),Z1186,Z1186⟩,⟨Z2186,Z6140,Z2186,Z2186⟩,⟨(R u57 Z2945 57),Z7484,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z555,(R (R Z4888 u63 63) u127 127),Z555,Z555⟩,⟨Z1484,Z5552,Z1484,Z1484⟩,⟨(R Z2318 u46 46),Z6428,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3302 126),Z7838,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5039,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1756,Z5775,Z1756,Z1756⟩,⟨Z2563,Z6760,Z2563,Z2563⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,(R Z5313 u26 26),Z1027,Z1027⟩,⟨Z1972,Z5906,Z1972,Z1972⟩,⟨(R u126 Z2806 126),Z7079,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z453,(R Z4790 u26 26),Z453,Z453⟩,⟨(R u121 Z1265 121),Z5427,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2219,Z6208,Z2219,Z2219⟩,⟨(R u121 Z2964 121),Z7623,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z596 u92 92),Z4927,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 Z1580 96),Z5577,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2393 126),Z6508,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3335⟩,⟨⟨Z797,(R Z5194 u26 26),Z797,Z797⟩,⟨(R u100 Z1846 100),(R (R Z5795 u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2613,Z6824,Z2613,Z2613⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z5337 u26 26),Z1076,Z1076⟩,⟨Z2044,Z6024,Z2044,Z2044⟩,⟨(R Z2851 u63 63),Z7223,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z484,Z4817,Z484,Z484⟩,⟨(R u28 Z1346 28),Z5478,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2243,Z6276,Z2243,Z2243⟩,⟨(R u121 Z3047 121),Z7686,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z632,(R Z4949 u26 26),Z632,Z632⟩,⟨(R u1 Z1672 1),(R (R Z5731 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z6632,Z2463,Z2463⟩,Z3386⟩,⟨⟨Z859,Z5219,Z859,Z859⟩,⟨(R u100 Z1862 100),(R (R Z5815 u63 63) u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2660,Z6883,Z2660,Z2660⟩,Z3645⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3877,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5381 u26 26) u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2121 121),Z6076,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7291,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z522,Z4866,Z522,Z522⟩,⟨Z1393,Z5500,Z1393,Z1393⟩,⟨Z2274,Z6344,Z2274,Z2274⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7792,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z683,Z4975,Z683,Z683⟩,⟨Z1732,(R (R Z5752 u63 63) u127 127),Z1732,Z1732⟩,⟨(R u57 Z2512 57),Z6708,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3452⟩,⟨⟨(R u84 Z906 84),Z5268,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1894,Z5838,Z1894,Z1894⟩,⟨(R u84 Z2696 84),Z6900,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32365 ok32365)
